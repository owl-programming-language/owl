import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import type { LevelExpr } from "./universe.mts";
import type {
  SurfaceDecl,
  SurfaceExpr,
  SurfaceMatchCase,
  SurfaceParam,
} from "./ast.mts";
import { parseProgram } from "./parser.mts";

export interface LeanImportResult {
  readonly source: string;
  readonly canonicalId: string;
}

export interface GenerateLeanOptions {
  readonly moduleName?: string;
  readonly importResolver?: (specifier: string) => LeanImportResult;
}

export interface HooToLeanResult {
  readonly outPath: string;
  readonly leanCode: string;
}

export interface LeanVerifyResult {
  readonly ok: boolean;
  readonly status: number;
  readonly output: string;
  readonly leanBin: string | null;
}

let cachedLeanBin: string | null | undefined;

export function resolveLeanBin(): string | null {
  if (cachedLeanBin !== undefined) {
    return cachedLeanBin;
  }

  const elanCandidates = [
    "elan",
    path.join(
      os.homedir(),
      ".elan",
      "bin",
      process.platform === "win32" ? "elan.exe" : "elan",
    ),
  ];
  for (const elanCmd of elanCandidates) {
    if (elanCmd !== "elan" && !fs.existsSync(elanCmd)) continue;
    const resolved = spawnSync(elanCmd, ["which", "lean"], { encoding: "utf8" });
    const binPath = (resolved.stdout ?? "").trim();
    if (resolved.status === 0 && binPath && fs.existsSync(binPath)) {
      cachedLeanBin = binPath;
      return cachedLeanBin;
    }
  }

  const pathAttempt = spawnSync("lean", ["--version"], { encoding: "utf8" });
  if (pathAttempt.status === 0) {
    cachedLeanBin = "lean";
    return cachedLeanBin;
  }
  const elanBin = path.join(
    os.homedir(),
    ".elan",
    "bin",
    process.platform === "win32" ? "lean.exe" : "lean",
  );
  if (fs.existsSync(elanBin)) {
    const elanAttempt = spawnSync(elanBin, ["--version"], { encoding: "utf8" });
    if (elanAttempt.status === 0) {
      cachedLeanBin = elanBin;
      return cachedLeanBin;
    }
  }
  cachedLeanBin = null;
  return null;
}

export function verifyLeanCode(leanCode: string): LeanVerifyResult {
  const leanBin = resolveLeanBin();
  if (!leanBin) {
    return {
      ok: false,
      status: -1,
      output: "lean binary not found (checked PATH and ~/.elan/bin/lean)",
      leanBin: null,
    };
  }
  const res = spawnSync(leanBin, ["--stdin"], {
    input: leanCode,
    encoding: "utf8",
  });
  const output = ((res.stdout ?? "") + (res.stderr ?? "")).trim();
  return {
    ok: res.status === 0,
    status: res.status ?? 1,
    output,
    leanBin,
  };
}

const LEAN_RESERVED = new Set([
  "def",
  "theorem",
  "lemma",
  "structure",
  "inductive",
  "where",
  "let",
  "in",
  "if",
  "then",
  "else",
  "match",
  "with",
  "by",
  "mutual",
  "end",
  "Type",
  "Prop",
  "Sort",
  "fun",
  "forall",
  "abbrev",
  "namespace",
  "section",
  "import",
]);

function leanIdent(name: string): string {
  if (name === "_") return "_";
  return LEAN_RESERVED.has(name) ? `${name}_` : name;
}

function wrapAtom(s: string): string {
  return /[\s()]/.test(s) && !(s.startsWith("(") && s.endsWith(")")) ? `(${s})` : s;
}

function renderLevelExpr(lvl: LevelExpr): string {
  switch (lvl.tag) {
    case "Lit":
      return String(lvl.value);
    case "Param":
      return lvl.name;
    case "Add":
      return `${renderLevelExpr(lvl.inner)} + ${lvl.offset}`;
    case "Max":
      return `(max ${renderLevelExpr(lvl.left)} ${renderLevelExpr(lvl.right)})`;
    case "IMax":
      return `(imax ${renderLevelExpr(lvl.left)} ${renderLevelExpr(lvl.right)})`;
  }
}

function renderUnivParams(univParams?: ReadonlyArray<string>): string {
  return univParams && univParams.length > 0 ? `.{${univParams.join(", ")}}` : "";
}

function renderSort(level: number, levelExpr?: LevelExpr): string {
  if (levelExpr) {
    if (levelExpr.tag === "Lit") {
      return levelExpr.value === 0 ? "Prop" : levelExpr.value === 1 ? "Type" : `Type ${levelExpr.value - 1}`;
    }
    if (levelExpr.tag === "Add" && levelExpr.offset === 1) {
      return `Type (${renderLevelExpr(levelExpr.inner)})`;
    }
    return `Sort (${renderLevelExpr(levelExpr)})`;
  }
  return level === 0 ? "Prop" : level === 1 ? "Type" : `Type ${level - 1}`;
}

interface LeanLocalBinderInfo {
  readonly name: string;
  readonly ty: SurfaceExpr;
  readonly isProp: boolean;
}

interface LeanEmitCtx {
  readonly enumNames: Set<string>;
  readonly enumCtors: Set<string>;
  readonly variantFieldTypes: Map<string, ReadonlyArray<string>>;
  readonly localTypes: ReadonlyMap<string, string>;
  readonly defNames: string[];
  readonly boolFnNames: Set<string>;
  readonly recordTypeNames: ReadonlyMap<string, ReadonlyArray<string>>;
  readonly typeDecls: Map<string, Extract<SurfaceDecl, { tag: "TypeDecl" }>>;
  readonly enumDecls: Map<string, Extract<SurfaceDecl, { tag: "EnumDecl" }>>;
  readonly derivedBeqTypes: Set<string>;
  readonly localBinders: ReadonlyArray<LeanLocalBinderInfo>;
  readonly inMutual?: boolean;
  readonly currentInductive?: string;
}

function extractHeadTypeName(ty: SurfaceExpr): string {
  switch (ty.tag) {
    case "PrimType":
      return ty.kind;
    case "Var":
      return ty.name;
    case "App":
      return extractHeadTypeName(unwrapAppChain(ty).head);
    case "UnivInst":
      return extractHeadTypeName(ty.target);
    default:
      return "";
  }
}

function isBuiltinNatMatchCase(
  scrutinee: SurfaceExpr,
  c: SurfaceMatchCase,
  ctx: LeanEmitCtx,
): boolean {
  if (c.variant !== "Zero" && c.variant !== "Succ") return false;
  if (c.enumQualifier !== undefined) return c.enumQualifier === "Nat";
  if (scrutinee.tag === "Var") {
    const known = ctx.localTypes.get(scrutinee.name);
    if (known) return known === "Nat";
  }
  return !ctx.enumCtors.has(c.variant);
}

function extendCtxForMatchCase(
  scrutinee: SurfaceExpr,
  c: SurfaceMatchCase,
  ctx: LeanEmitCtx,
): LeanEmitCtx {
  const nextTypes = new Map(ctx.localTypes);
  if (isBuiltinNatMatchCase(scrutinee, c, ctx)) {
    if (c.variant === "Succ" && c.bindings[0]) {
      nextTypes.set(c.bindings[0], "Nat");
    }
  } else {
    const fieldTypes = ctx.variantFieldTypes.get(c.variant);
    if (fieldTypes) {
      for (let i = 0; i < c.bindings.length; i++) {
        const b = c.bindings[i]!;
        const ft = fieldTypes[i];
        if (ft) nextTypes.set(b, ft);
      }
    }
  }
  return { ...ctx, localTypes: nextTypes };
}

function renderParamBinder(p: SurfaceParam, ctx: LeanEmitCtx): string {
  const name = leanIdent(p.name);
  const tyStr = renderExpr(p.ty, ctx, "type");
  return p.implicit ? `{${name} : ${tyStr}}` : `(${name} : ${tyStr})`;
}

type ExprMode = "val" | "type" | "prop";

function unwrapAppChain(expr: SurfaceExpr): { head: SurfaceExpr; args: SurfaceExpr[] } {
  const args: SurfaceExpr[] = [];
  let cur: SurfaceExpr = expr;
  while (cur.tag === "App") {
    args.push(cur.arg);
    cur = cur.fn;
  }
  args.reverse();
  return { head: cur, args };
}

function isSimpleBoolPropBin(expr: SurfaceExpr): boolean {
  if (expr.tag !== "BinOp") return false;
  return (
    expr.op === "<=" ||
    expr.op === "<" ||
    expr.op === ">=" ||
    expr.op === ">" ||
    expr.op === "==" ||
    expr.op === "!=" ||
    expr.op === "&&" ||
    expr.op === "||"
  );
}

function isBoolPropExpr(expr: SurfaceExpr, ctx: LeanEmitCtx): boolean {
  if (isSimpleBoolPropBin(expr)) return true;
  if (expr.tag === "BoolLit") return true;
  if (expr.tag === "UnaryOp" && expr.op === "!") return true;
  if (expr.tag === "App") {
    const { head } = unwrapAppChain(expr);
    if (head.tag === "Var" && ctx.boolFnNames.has(head.name)) {
      return true;
    }
  }
  return false;
}

function renderExpr(expr: SurfaceExpr, ctx: LeanEmitCtx, mode: ExprMode = "val"): string {
  switch (expr.tag) {
    case "Sort":
      return renderSort(expr.level, expr.levelExpr);

    case "PrimType":
      return expr.kind;

    case "IntToken":
      return expr.value < 0n ? `(${expr.value.toString()})` : expr.value.toString();

    case "BoolLit":
      if (mode === "prop") {
        return expr.value ? "True" : "False";
      }
      return expr.value ? "true" : "false";

    case "StringLit":
      return JSON.stringify(expr.value);

    case "UnitLit":
      return "()";

    case "Var":
      return leanIdent(expr.name);

    case "UnivInst": {
      if (
        ctx.currentInductive !== undefined &&
        expr.target.tag === "Var" &&
        leanIdent(expr.target.name) === ctx.currentInductive
      ) {
        return renderExpr(expr.target, ctx, mode);
      }
      const inner = renderExpr(expr.target, ctx, mode);
      return `${inner}.{${expr.levels.map(renderLevelExpr).join(", ")}}`;
    }

    case "Pi":
      return expr.param && expr.param !== "_"
        ? `((${leanIdent(expr.param)} : ${renderExpr(expr.domain, ctx, "type")}) -> ${renderExpr(expr.codomain, ctx, mode)})`
        : `(${renderExpr(expr.domain, ctx, "type")} -> ${renderExpr(expr.codomain, ctx, mode)})`;

    case "Lam": {
      const paramStr = expr.paramType
        ? `(${leanIdent(expr.param)} : ${renderExpr(expr.paramType, ctx, "type")})`
        : leanIdent(expr.param);
      return `(fun ${paramStr} => ${renderExpr(expr.body, ctx, "val")})`;
    }

    case "Let": {
      const tyPart = expr.ty ? ` : ${renderExpr(expr.ty, ctx, "type")}` : "";
      let bodyCtx = ctx;
      if (expr.ty) {
        const headTy = extractHeadTypeName(expr.ty);
        if (headTy) {
          const nextTypes = new Map(ctx.localTypes);
          nextTypes.set(expr.name, headTy);
          bodyCtx = { ...ctx, localTypes: nextTypes };
        }
      }
      return `(let ${leanIdent(expr.name)}${tyPart} := ${renderExpr(expr.val, ctx, "val")}; ${renderExpr(expr.body, bodyCtx, mode)})`;
    }

    case "If": {
      const condIsProp =
        isSimpleBoolPropBin(expr.cond) ||
        (expr.cond.tag === "UnaryOp" && expr.cond.op === "!" && isSimpleBoolPropBin(expr.cond.expr));
      const condStr = condIsProp
        ? renderExpr(expr.cond, ctx, "prop")
        : `(${renderExpr(expr.cond, ctx, "val")} = true)`;
      return `(if ${condStr} then ${renderExpr(expr.thenBranch, ctx, mode)} else ${renderExpr(expr.elseBranch, ctx, mode)})`;
    }

    case "UnaryOp":
      if (expr.op === "!") {
        if (mode === "prop") {
          if (isSimpleBoolPropBin(expr.expr) || expr.expr.tag === "BoolLit") {
            return `(¬ ${renderExpr(expr.expr, ctx, "prop")})`;
          }
          return `((!${renderExpr(expr.expr, ctx, "val")}) = true)`;
        }
        return `(!${renderExpr(expr.expr, ctx, "val")})`;
      }
      return `(-${renderExpr(expr.expr, ctx, "val")})`;

    case "BinOp": {
      if (expr.op === "===") {
        if (expr.right.tag === "BoolLit" && expr.right.value === true && isSimpleBoolPropBin(expr.left)) {
          return renderExpr(expr.left, ctx, "prop");
        }
        return `(${renderExpr(expr.left, ctx, "val")} = ${renderExpr(expr.right, ctx, "val")})`;
      }
      if (mode === "prop") {
        const l = renderExpr(expr.left, ctx, isSimpleBoolPropBin(expr.left) ? "prop" : "val");
        const r = renderExpr(expr.right, ctx, isSimpleBoolPropBin(expr.right) ? "prop" : "val");
        switch (expr.op) {
          case "==":
            return `(${renderExpr(expr.left, ctx, "val")} = ${renderExpr(expr.right, ctx, "val")})`;
          case "!=":
            return `(${renderExpr(expr.left, ctx, "val")} ≠ ${renderExpr(expr.right, ctx, "val")})`;
          case "<=":
            return `(${l} ≤ ${r})`;
          case ">=":
            return `(${l} ≥ ${r})`;
          case "&&":
            return `(${l} ∧ ${r})`;
          case "||":
            return `(${l} ∨ ${r})`;
          default:
            return `(${l} ${expr.op} ${r})`;
        }
      }
      const l = renderExpr(expr.left, ctx, "val");
      const r = renderExpr(expr.right, ctx, "val");
      return `(${l} ${expr.op} ${r})`;
    }

    case "EqType": {
      if (expr.right.tag === "BoolLit" && expr.right.value === true && isSimpleBoolPropBin(expr.left)) {
        return renderExpr(expr.left, ctx, "prop");
      }
      return `(${renderExpr(expr.left, ctx, "val")} = ${renderExpr(expr.right, ctx, "val")})`;
    }

    case "App": {
      const { head, args } = unwrapAppChain(expr);
      const renderedHead = renderExpr(head, ctx, "val");
      let valAppStr: string;
      if (args.length === 1 && args[0]!.tag === "UnitLit") {
        valAppStr = renderedHead;
      } else {
        const argStrs = args.map((a) => wrapAtom(renderExpr(a, ctx, "val")));
        valAppStr = `(${renderedHead} ${argStrs.join(" ")})`;
      }
      if (mode === "prop" && head.tag === "Var" && ctx.boolFnNames.has(head.name)) {
        return `(${valAppStr} = true)`;
      }
      return valAppStr;
    }

    case "Field": {
      const { head, args } = unwrapAppChain(expr.target);
      if (head.tag === "Var" && ctx.enumNames.has(head.name) && args.length > 0) {
        const argStrs = args.map((a) => wrapAtom(renderExpr(a, ctx, "type")));
        return `(@${leanIdent(head.name)}.${leanIdent(expr.field)} ${argStrs.join(" ")})`;
      }
      const targetStr = renderExpr(expr.target, ctx, "val");
      return `${targetStr}.${leanIdent(expr.field)}`;
    }

    case "RecordType": {
      if (expr.fields.length === 0) return "Unit";
      const parts = expr.fields.map((f) => `(${leanIdent(f.name)} : ${renderExpr(f.ty, ctx, "type")})`);
      return `{ ${parts.join(", ")} }`;
    }

    case "RecordLit": {
      const fieldsStr = expr.fields
        .map((f) => `${leanIdent(f.name)} := ${renderExpr(f.val, ctx, "val")}`)
        .join(", ");
      if (expr.spread) {
        return `{ ${renderExpr(expr.spread, ctx, "val")} with ${fieldsStr} }`;
      }
      return `{ ${fieldsStr} }`;
    }

    case "Match":
      return renderMatchExpr(expr, ctx, mode);

    case "Refl":
      return "rfl";
    case "Linear":
      return renderLinearTactic(ctx);
    case "Decide":
      return `(by ${renderDecideTacticScript(ctx)})`;
    case "Sym":
      return `Eq.symm (${renderExpr(expr.proof, ctx, "val")})`;
    case "Trans":
      return `Eq.trans (${renderExpr(expr.left, ctx, "val")}) (${renderExpr(expr.right, ctx, "val")})`;
    case "Absurd":
      return `(nomatch ${renderExpr(expr.proof, ctx, "val")})`;
    case "Rewrite": {
      const eqStr = renderExpr(expr.eqProof, ctx, "val");
      const bodyStr = renderExpr(expr.body, ctx, "val");
      return `(by (first | rw [${eqStr}] | erw [${eqStr}]); all_goals exact ${bodyStr})`;
    }
    case "Injection": {
      const prfStr = renderExpr(expr.proof, ctx, "val");
      const dsimpPart =
        ctx.defNames.length > 0 ? `(try dsimp only [${ctx.defNames.join(", ")}] at _h); ` : "";
      return `(by have _h := ${prfStr}; ${dsimpPart}first | injection _h | (cases _h; rfl) | omega)`;
    }
  }
}

function renderMatchCasePattern(
  scrutinee: SurfaceExpr,
  c: SurfaceMatchCase,
  ctx: LeanEmitCtx,
): string {
  if (isBuiltinNatMatchCase(scrutinee, c, ctx)) {
    if (c.variant === "Zero") {
      return "0";
    }
    if (c.variant === "Succ") {
      const k = leanIdent(c.bindings[0] ?? "k");
      return `${k} + 1`;
    }
  }
  const qual = c.enumQualifier ? `${leanIdent(c.enumQualifier)}.` : ".";
  const patName = `${qual}${leanIdent(c.variant)}`;
  if (c.bindings.length === 0) {
    return patName;
  }
  return `${patName} ${c.bindings.map(leanIdent).join(" ")}`;
}

function renderMatchExpr(
  expr: Extract<SurfaceExpr, { tag: "Match" }>,
  ctx: LeanEmitCtx,
  mode: ExprMode,
): string {
  const scrutStr = renderExpr(expr.scrutinee, ctx, "val");
  if (expr.cases.length === 0) {
    return `nomatch ${scrutStr}`;
  }
  const lines = [`match ${scrutStr} with`];
  for (const c of expr.cases) {
    const caseCtx = extendCtxForMatchCase(expr.scrutinee, c, ctx);
    lines.push(`| ${renderMatchCasePattern(expr.scrutinee, c, ctx)} => ${renderExpr(c.body, caseCtx, mode)}`);
  }
  return `(${lines.join("\n")})`;
}

function renderLinearTactic(ctx: LeanEmitCtx): string {
  const simpList = ctx.defNames.length > 0 ? `try simp only [${ctx.defNames.join(", ")}] at *; ` : "";
  return `(by ${simpList}owl_linear)`;
}

function substituteTypeExpr(
  expr: SurfaceExpr,
  subst: ReadonlyMap<string, SurfaceExpr>,
): SurfaceExpr {
  if (expr.tag === "Var") {
    return subst.get(expr.name) ?? expr;
  }
  return expr;
}

function buildLeanRcasesPattern(
  rawExpr: SurfaceExpr,
  ctx: LeanEmitCtx,
  subst: ReadonlyMap<string, SurfaceExpr>,
  visiting: ReadonlySet<string>,
): string | null {
  const expr = substituteTypeExpr(rawExpr, subst);
  if (expr.tag === "PrimType") {
    if (expr.kind === "Unit") return "⟨⟩";
    if (expr.kind === "Bool") return "(_ | _)";
    return null;
  }
  if (expr.tag === "RecordType") {
    if (expr.fields.length === 0) return "⟨⟩";
    const fieldPats = expr.fields.map((f) => {
      if (isBoolPropExpr(f.ty, ctx) || f.ty.tag === "EqType") return "_";
      return buildLeanRcasesPattern(f.ty, ctx, subst, visiting) ?? "_";
    });
    return `⟨${fieldPats.join(", ")}⟩`;
  }
  const sp = unwrapAppChain(expr);
  const head = sp.head.tag === "UnivInst" ? sp.head.target : sp.head;
  if (head.tag !== "Var") {
    return null;
  }
  if (visiting.has(head.name)) {
    return null;
  }
  const td = ctx.typeDecls.get(head.name);
  if (td) {
    const nextSubst = new Map<string, SurfaceExpr>();
    for (let i = 0; i < td.params.length && i < sp.args.length; i++) {
      nextSubst.set(td.params[i]!.name, substituteTypeExpr(sp.args[i]!, subst));
    }
    const nextVis = new Set(visiting);
    nextVis.add(head.name);
    if (td.body.tag === "RecordLit" && td.body.spread === null) {
      if (td.body.fields.length === 0) return "⟨⟩";
      const fieldPats = td.body.fields.map(
        (f) => buildLeanRcasesPattern(f.val, ctx, nextSubst, nextVis) ?? "_",
      );
      return `⟨${fieldPats.join(", ")}⟩`;
    }
    return buildLeanRcasesPattern(td.body, ctx, nextSubst, nextVis);
  }
  const ed = ctx.enumDecls.get(head.name);
  if (ed) {
    if (
      (ed.targetSort && ed.targetSort.tag === "Sort" && ed.targetSort.level === 0) ||
      (ed.indices !== undefined && ed.indices.length > 0) ||
      ed.variants.some((v) => v.returnType !== undefined)
    ) {
      return null;
    }
    const nextSubst = new Map<string, SurfaceExpr>();
    for (let i = 0; i < ed.params.length && i < sp.args.length; i++) {
      nextSubst.set(ed.params[i]!.name, substituteTypeExpr(sp.args[i]!, subst));
    }
    const nextVis = new Set(visiting);
    nextVis.add(head.name);
    const branchPats = ed.variants.map((v) => {
      const allParams = [...(v.implicitParams ?? []), ...v.fields];
      if (allParams.length === 0) return "_";
      const fpats = allParams.map((fp) => {
        if (isBoolPropExpr(fp.ty, ctx) || fp.ty.tag === "EqType") return "_";
        return buildLeanRcasesPattern(fp.ty, ctx, nextSubst, nextVis) ?? "_";
      });
      return `⟨${fpats.join(", ")}⟩`;
    });
    if (branchPats.length === 0) return "_";
    if (branchPats.length === 1) return branchPats[0]!;
    return `(${branchPats.join(" | ")})`;
  }
  return null;
}

function renderDecideTacticScript(ctx: LeanEmitCtx): string {
  const destructSteps: string[] = [];
  for (const b of ctx.localBinders) {
    if (b.isProp) continue;
    const pat = buildLeanRcasesPattern(b.ty, ctx, new Map(), new Set());
    if (pat !== null) {
      destructSteps.push(`(try rcases ${leanIdent(b.name)} with ${pat})`);
    }
  }
  const closeStep =
    ctx.defNames.length > 0
      ? `((try simp only [${ctx.defNames.join(", ")}] at *); all_goals (first | rfl | decide | contradiction | owl_linear))`
      : `(first | rfl | decide | contradiction | owl_linear)`;
  if (destructSteps.length > 0) {
    return `${destructSteps.join(" <;> ")} <;> ${closeStep}`;
  }
  return closeStep;
}

function renderTacticProofBody(proof: SurfaceExpr, ctx: LeanEmitCtx, indent = "  "): string[] {
  switch (proof.tag) {
    case "Refl":
      if (ctx.defNames.length > 0) {
        return [
          `${indent}first | rfl | ((try simp only [${ctx.defNames.join(", ")}] at *); first | rfl | simp | omega | decide)`,
        ];
      }
      return [`${indent}first | rfl | simp | omega | decide`];
    case "Linear": {
      const lines: string[] = [];
      if (ctx.defNames.length > 0) {
        lines.push(`${indent}try simp only [${ctx.defNames.join(", ")}] at *`);
      }
      lines.push(`${indent}owl_linear`);
      return lines;
    }
    case "Decide":
      return [`${indent}${renderDecideTacticScript(ctx)}`];
    case "Sym":
      return [`${indent}exact Eq.symm (${renderExpr(proof.proof, ctx, "val")})`];
    case "Trans":
      return [`${indent}exact Eq.trans (${renderExpr(proof.left, ctx, "val")}) (${renderExpr(proof.right, ctx, "val")})`];
    case "Absurd":
      return [`${indent}nomatch (${renderExpr(proof.proof, ctx, "val")})`];
    case "Let": {
      const tyPart = proof.ty ? ` : ${renderExpr(proof.ty, ctx, "type")}` : "";
      let bodyCtx = ctx;
      if (proof.ty) {
        const headTy = extractHeadTypeName(proof.ty);
        if (headTy) {
          const nextTypes = new Map(ctx.localTypes);
          nextTypes.set(proof.name, headTy);
          bodyCtx = { ...ctx, localTypes: nextTypes };
        }
      }
      return [
        `${indent}let ${leanIdent(proof.name)}${tyPart} := ${renderExpr(proof.val, ctx, "val")}`,
        ...renderTacticProofBody(proof.body, bodyCtx, indent),
      ];
    }
    case "Rewrite": {
      const eqStr = renderExpr(proof.eqProof, ctx, "val");
      const simpFallback =
        ctx.defNames.length > 0
          ? ` | ((try simp only [${ctx.defNames.join(", ")}] at *); first | rw [${eqStr}] | erw [${eqStr}])`
          : "";
      const lines: string[] = [
        `${indent}first | rw [${eqStr}] | erw [${eqStr}]${simpFallback}`,
      ];
      const bodyLines = renderTacticProofBody(proof.body, ctx, `${indent}  `);
      lines.push(`${indent}all_goals (`);
      lines.push(...bodyLines);
      lines.push(`${indent})`);
      return lines;
    }
    case "Match": {
      const scrut = renderExpr(proof.scrutinee, ctx, "val");
      if (proof.cases.length === 0) {
        return [`${indent}nomatch ${scrut}`];
      }
      const lines = [`${indent}cases ${scrut} with`];
      for (const c of proof.cases) {
        let patHead: string;
        if (isBuiltinNatMatchCase(proof.scrutinee, c, ctx)) {
          if (c.variant === "Zero") {
            patHead = "zero";
          } else {
            const k = leanIdent(c.bindings[0] ?? "k");
            patHead = `succ ${k}`;
          }
        } else {
          const bindingsStr = c.bindings.map(leanIdent).join(" ");
          patHead = bindingsStr ? `${leanIdent(c.variant)} ${bindingsStr}` : leanIdent(c.variant);
        }
        const caseCtx = extendCtxForMatchCase(proof.scrutinee, c, ctx);
        lines.push(`${indent}| ${patHead} =>`);
        lines.push(...renderTacticProofBody(c.body, caseCtx, `${indent}  `));
      }
      return lines;
    }
    default:
      return [`${indent}exact ${renderExpr(proof, ctx, "val")}`];
  }
}

function isSimpleDataTypeExpr(
  expr: SurfaceExpr,
  ctx: LeanEmitCtx,
  paramNames: ReadonlySet<string>,
  selfName?: string,
  insideAppArg = false,
): boolean {
  if (expr.tag === "PrimType") {
    return true;
  }
  if (expr.tag === "Var") {
    if (selfName && expr.name === selfName) {
      return !insideAppArg;
    }
    return paramNames.has(expr.name) || ctx.derivedBeqTypes.has(expr.name);
  }
  if (expr.tag === "App") {
    const sp = unwrapAppChain(expr);
    if (sp.head.tag !== "Var") return false;
    const headOk =
      (selfName !== undefined && sp.head.name === selfName && !insideAppArg) ||
      ctx.derivedBeqTypes.has(sp.head.name);
    if (!headOk) return false;
    return sp.args.every((a) => isSimpleDataTypeExpr(a, ctx, paramNames, selfName, true));
  }
  return false;
}

function renderTypeDecl(decl: Extract<SurfaceDecl, { tag: "TypeDecl" }>, ctx: LeanEmitCtx): string {
  ctx.typeDecls.set(decl.name, decl);
  const name = leanIdent(decl.name);
  const uSuffix = renderUnivParams(decl.univParams);
  const paramStr = decl.params.map((p) => renderParamBinder(p, ctx)).join(" ");
  const headerPrefix = paramStr ? `${name}${uSuffix} ${paramStr}` : `${name}${uSuffix}`;
  const paramSet = new Set(decl.params.map((p) => p.name));
  const canDerive =
    !ctx.inMutual &&
    (decl.univParams?.length ?? 0) === 0 &&
    decl.params.every((p) => p.ty.tag === "Sort" && p.ty.level === 1);

  if (decl.body.tag === "RecordLit" && decl.body.spread === null) {
    const f = decl.body.fields;
    const lines = ["@[ext]", `structure ${headerPrefix} where`];
    for (const field of f) {
      lines.push(`  ${leanIdent(field.name)} : ${renderExpr(field.val, ctx, "type")}`);
    }
    if (canDerive && f.every((field) => isSimpleDataTypeExpr(field.val, ctx, paramSet, decl.name))) {
      lines.push("  deriving BEq, DecidableEq");
      ctx.derivedBeqTypes.add(decl.name);
    }
    return lines.join("\n");
  }

  if (decl.body.tag === "RecordType") {
    if (
      decl.body.fields.length === 2 &&
      decl.body.fields[0]!.name === "value" &&
      decl.body.fields[1]!.name === "prf"
    ) {
      const valField = decl.body.fields[0]!;
      const prfField = decl.body.fields[1]!;
      const prfMode: ExprMode = isBoolPropExpr(prfField.ty, ctx) ? "prop" : "type";
      return [
        "@[ext]",
        `structure ${headerPrefix} where`,
        `  value : ${renderExpr(valField.ty, ctx, "type")}`,
        `  prf : ${renderExpr(prfField.ty, ctx, prfMode)}`,
      ].join("\n");
    }
    const lines = ["@[ext]", `structure ${headerPrefix} where`];
    for (const field of decl.body.fields) {
      const fieldMode: ExprMode = isBoolPropExpr(field.ty, ctx) ? "prop" : "type";
      lines.push(`  ${leanIdent(field.name)} : ${renderExpr(field.ty, ctx, fieldMode)}`);
    }
    if (canDerive && decl.body.fields.every((field) => isSimpleDataTypeExpr(field.ty, ctx, paramSet, decl.name))) {
      lines.push("  deriving BEq, DecidableEq");
      ctx.derivedBeqTypes.add(decl.name);
    }
    return lines.join("\n");
  }

  if (canDerive && isSimpleDataTypeExpr(decl.body, ctx, paramSet, decl.name)) {
    ctx.derivedBeqTypes.add(decl.name);
  }
  return `abbrev ${headerPrefix} := ${renderExpr(decl.body, ctx, "type")}`;
}

function renderEnumDecl(decl: Extract<SurfaceDecl, { tag: "EnumDecl" }>, ctx: LeanEmitCtx): string {
  ctx.enumDecls.set(decl.name, decl);
  const name = leanIdent(decl.name);
  ctx.enumNames.add(decl.name);
  ctx.enumNames.add(name);
  const uSuffix = renderUnivParams(decl.univParams);

  let paramDecls: ReadonlyArray<SurfaceParam>;
  let indexDecls: ReadonlyArray<SurfaceParam>;
  if (decl.indices !== undefined) {
    paramDecls = decl.params;
    indexDecls = decl.indices;
  } else if (decl.variants.some((v) => v.returnType !== undefined)) {
    let uniformPrefix = 0;
    for (let pi = 0; pi < decl.params.length; pi++) {
      const p = decl.params[pi]!;
      const allVariantsUniform = decl.variants.every((v) => {
        if (!v.returnType) return false;
        const sp = unwrapAppChain(v.returnType);
        const peeledHead = sp.head.tag === "UnivInst" ? sp.head.target : sp.head;
        if (peeledHead.tag !== "Var" || peeledHead.name !== decl.name || sp.args.length !== decl.params.length) {
          return false;
        }
        const argAtI = sp.args[pi]!;
        if (argAtI.tag !== "Var" || argAtI.name !== p.name) {
          return false;
        }
        const shadowedInVariant =
          (v.implicitParams ?? []).some((f) => f.name === p.name) ||
          v.fields.some((f) => f.name === p.name);
        return !shadowedInVariant;
      });
      if (!allVariantsUniform) {
        break;
      }
      uniformPrefix += 1;
    }
    paramDecls = decl.params.slice(0, uniformPrefix);
    indexDecls = decl.params.slice(uniformPrefix);
  } else {
    paramDecls = decl.params;
    indexDecls = [];
  }

  const paramsStr = paramDecls.map((p) => renderParamBinder(p, ctx)).join(" ");
  const idxArrow =
    indexDecls.length > 0
      ? indexDecls.map((idx) => `(${leanIdent(idx.name)} : ${renderExpr(idx.ty, ctx, "type")}) -> `).join("")
      : "";
  const sortStr = decl.targetSort ? renderExpr(decl.targetSort, ctx, "type") : "Type";
  const header = `inductive ${name}${uSuffix}${paramsStr ? ` ${paramsStr}` : ""} : ${idxArrow}${sortStr} where`;
  const lines = [header];
  const enumCtx: LeanEmitCtx = { ...ctx, currentInductive: name };
  for (const v of decl.variants) {
    ctx.enumCtors.add(v.name);
    ctx.variantFieldTypes.set(
      v.name,
      v.fields.map((f) => extractHeadTypeName(f.ty)),
    );
    const implicitStr = (v.implicitParams ?? []).map((p) => renderParamBinder(p, enumCtx)).join(" ");
    const explicitStr = v.fields.map((f) => renderParamBinder({ ...f, implicit: false }, enumCtx)).join(" ");
    const allFields = [implicitStr, explicitStr].filter(Boolean).join(" ");
    const retStr = v.returnType ? ` : ${renderExpr(v.returnType, enumCtx, "type")}` : "";
    lines.push(`  | ${leanIdent(v.name)}${allFields ? ` ${allFields}` : ""}${retStr}`);
  }
  const isTypeSort = !decl.targetSort || (decl.targetSort.tag === "Sort" && decl.targetSort.level === 1);
  const enumParamSet = new Set(paramDecls.map((p) => p.name));
  const canDeriveEnum =
    !ctx.inMutual &&
    isTypeSort &&
    indexDecls.length === 0 &&
    (decl.univParams?.length ?? 0) === 0 &&
    paramDecls.every((p) => p.ty.tag === "Sort" && p.ty.level === 1) &&
    decl.variants.every((v) =>
      [...(v.implicitParams ?? []), ...v.fields].every((f) =>
        isSimpleDataTypeExpr(f.ty, ctx, enumParamSet, decl.name),
      ),
    );
  if (canDeriveEnum) {
    lines.push("  deriving BEq, DecidableEq");
    ctx.derivedBeqTypes.add(decl.name);
  }
  return lines.join("\n");
}

function renderFnDecl(decl: Extract<SurfaceDecl, { tag: "FnDecl" }>, ctx: LeanEmitCtx): string {
  const name = leanIdent(decl.name);
  if (decl.retType.tag === "PrimType" && decl.retType.kind === "Bool") {
    ctx.boolFnNames.add(decl.name);
    ctx.boolFnNames.add(name);
  }
  const uSuffix = renderUnivParams(decl.univParams);
  const fnLocalTypes = new Map(ctx.localTypes);
  const lawBinders: LeanLocalBinderInfo[] = [];
  const paramsStr = decl.params
    .map((p) => {
      const headTy = extractHeadTypeName(p.ty);
      if (headTy) fnLocalTypes.set(p.name, headTy);
      const isProp = isBoolPropExpr(p.ty, ctx) || p.ty.tag === "EqType" || (p.ty.tag === "BinOp" && p.ty.op === "===");
      lawBinders.push({ name: p.name, ty: p.ty, isProp });
      const pMode: ExprMode = isBoolPropExpr(p.ty, ctx) ? "prop" : "type";
      const pName = leanIdent(p.name);
      const pTy = renderExpr(p.ty, ctx, pMode);
      return p.implicit ? `{${pName} : ${pTy}}` : `(${pName} : ${pTy})`;
    })
    .join(" ");
  const bodyCtx: LeanEmitCtx = {
    ...ctx,
    localTypes: fnLocalTypes,
    localBinders: [...ctx.localBinders, ...lawBinders],
  };
  const retStr = renderExpr(decl.retType, ctx, "type");
  const bodyStr = renderExpr(decl.body, bodyCtx, "val");
  ctx.defNames.push(name);
  return `def ${name}${uSuffix}${paramsStr ? ` ${paramsStr}` : ""} : ${retStr} :=\n  ${bodyStr.replace(/\n/g, "\n  ")}`;
}

function renderLawDecl(decl: Extract<SurfaceDecl, { tag: "LawDecl" }>, ctx: LeanEmitCtx): string {
  const name = leanIdent(decl.name);
  const uSuffix = renderUnivParams(decl.univParams);
  const fnLocalTypes = new Map(ctx.localTypes);
  const lawBinders: LeanLocalBinderInfo[] = [];
  const paramsStr = decl.params
    .map((p) => {
      const headTy = extractHeadTypeName(p.ty);
      if (headTy) fnLocalTypes.set(p.name, headTy);
      const isProp = isBoolPropExpr(p.ty, ctx) || p.ty.tag === "EqType" || (p.ty.tag === "BinOp" && p.ty.op === "===");
      lawBinders.push({ name: p.name, ty: p.ty, isProp });
      const pMode: ExprMode = isBoolPropExpr(p.ty, ctx) ? "prop" : "type";
      const pName = leanIdent(p.name);
      const pTy = renderExpr(p.ty, ctx, pMode);
      return p.implicit ? `{${pName} : ${pTy}}` : `(${pName} : ${pTy})`;
    })
    .join(" ");
  const bodyCtx: LeanEmitCtx = {
    ...ctx,
    localTypes: fnLocalTypes,
    localBinders: [...ctx.localBinders, ...lawBinders],
  };
  const goalStr = renderExpr(decl.goal, bodyCtx, "prop");
  const proofLines = renderTacticProofBody(decl.proof, bodyCtx, "  ");
  return `theorem ${name}${uSuffix}${paramsStr ? ` ${paramsStr}` : ""} : ${goalStr} := by\n${proofLines.join("\n")}`;
}

function renderDeclList(
  decls: ReadonlyArray<SurfaceDecl>,
  ctx: LeanEmitCtx,
  importResolver?: (specifier: string) => LeanImportResult,
  visitedImports = new Set<string>(),
): string[] {
  const chunks: string[] = [];

  for (const decl of decls) {
    switch (decl.tag) {
      case "ImportDecl": {
        if (importResolver) {
          const imp = importResolver(decl.specifier);
          if (!visitedImports.has(imp.canonicalId)) {
            visitedImports.add(imp.canonicalId);
            const childDecls = parseProgram(imp.source);
            chunks.push(
              `-- Imported from ${decl.specifier}`,
              ...renderDeclList(childDecls, ctx, importResolver, visitedImports),
            );
          }
          for (const item of decl.items) {
            if (item.local !== item.imported) {
              chunks.push(`abbrev ${leanIdent(item.local)} := ${leanIdent(item.imported)}`);
            }
          }
        }
        break;
      }
      case "UseDecl":
        chunks.push(`-- Module dependency '${decl.moduleName}' items inlined in same namespace`);
        break;
      case "TypeDecl":
        chunks.push(renderTypeDecl(decl, ctx));
        break;
      case "EnumDecl":
        chunks.push(renderEnumDecl(decl, ctx));
        break;
      case "FnDecl":
        chunks.push(renderFnDecl(decl, ctx));
        break;
      case "LawDecl":
        chunks.push(renderLawDecl(decl, ctx));
        break;
      case "MutualDecl": {
        const mutualCtx: LeanEmitCtx = { ...ctx, inMutual: true };
        const innerChunks = renderDeclList(decl.decls, mutualCtx, importResolver, visitedImports);
        chunks.push(["mutual", ...innerChunks, "end"].join("\n\n"));
        break;
      }
    }
  }

  return chunks;
}

function buildLeanHeader(moduleName?: string): string[] {
  return [
    "-- Auto-generated by Owl (.hoo -> Lean 4 cross-verifier). DO NOT EDIT.",
    ...(moduleName ? [`-- Source: ${moduleName}`] : []),
    "set_option linter.unusedVariables false",
    "set_option linter.unusedSimpArgs false",
    [
      'syntax "owl_linear" : tactic',
      "macro_rules",
      "  | `(tactic| owl_linear) =>",
      "    `(tactic| first | omega | rfl | decide | (ext <;> owl_linear) | (split <;> (try dsimp at *) <;> owl_linear))",
    ].join("\n"),
    "namespace OwlExport",
  ];
}

function createEmptyLeanCtx(): LeanEmitCtx {
  return {
    enumNames: new Set(),
    enumCtors: new Set(),
    variantFieldTypes: new Map(),
    localTypes: new Map(),
    defNames: [],
    boolFnNames: new Set(),
    recordTypeNames: new Map(),
    typeDecls: new Map(),
    enumDecls: new Map(),
    derivedBeqTypes: new Set(),
    localBinders: [],
  };
}

export function generateLeanFromHoo(
  source: string,
  options?: GenerateLeanOptions,
): string {
  const decls = parseProgram(source);
  const ctx = createEmptyLeanCtx();
  const chunks = renderDeclList(decls, ctx, options?.importResolver, new Set());
  return (
    [...buildLeanHeader(options?.moduleName), ...chunks, "end OwlExport"]
      .join("\n\n")
      .replace(/\n{3,}/g, "\n\n")
      .trimEnd() + "\n"
  );
}

export function compileHooFileToLean(hooFilePath: string): HooToLeanResult {
  const absPath = path.resolve(hooFilePath);
  const source = fs.readFileSync(absPath, "utf8");

  const makeResolver = (baseDir: string) => (specifier: string): LeanImportResult => {
    const childPath = path.resolve(baseDir, specifier);
    return {
      source: fs.readFileSync(childPath, "utf8"),
      canonicalId: childPath,
    };
  };

  const decls = parseProgram(source);
  const ctx = createEmptyLeanCtx();

  const visited = new Set<string>([absPath]);
  const collectRecursive = (list: ReadonlyArray<SurfaceDecl>, curDir: string): string[] => {
    const out: string[] = [];
    for (const decl of list) {
      if (decl.tag === "ImportDecl") {
        const childPath = path.resolve(curDir, decl.specifier);
        if (!visited.has(childPath)) {
          visited.add(childPath);
          const childSrc = fs.readFileSync(childPath, "utf8");
          const childDecls = parseProgram(childSrc);
          out.push(`-- Imported from ${decl.specifier}`);
          out.push(...collectRecursive(childDecls, path.dirname(childPath)));
        }
        for (const item of decl.items) {
          if (item.local !== item.imported) {
            out.push(`abbrev ${leanIdent(item.local)} := ${leanIdent(item.imported)}`);
          }
        }
      } else {
        out.push(...renderDeclList([decl], ctx, makeResolver(curDir), visited));
      }
    }
    return out;
  };

  const chunks = collectRecursive(decls, path.dirname(absPath));
  const leanCode =
    [...buildLeanHeader(path.basename(absPath)), ...chunks, "end OwlExport"]
      .join("\n\n")
      .replace(/\n{3,}/g, "\n\n")
      .trimEnd() + "\n";

  const outPath = path.join(path.dirname(absPath), `${path.basename(absPath, ".hoo")}.lean`);
  return { outPath, leanCode };
}
