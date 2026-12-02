import fs from "node:fs";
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
    return `Type (${renderLevelExpr(levelExpr)})`;
  }
  return level === 0 ? "Prop" : level === 1 ? "Type" : `Type ${level - 1}`;
}

interface LeanEmitCtx {
  readonly enumCtors: ReadonlySet<string>;
  readonly defNames: string[];
  readonly recordTypeNames: ReadonlyMap<string, ReadonlyArray<string>>;
  readonly currentInductive?: string;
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
      return `(let ${leanIdent(expr.name)}${tyPart} := ${renderExpr(expr.val, ctx, "val")}; ${renderExpr(expr.body, ctx, mode)})`;
    }

    case "If":
      return `(if ${renderExpr(expr.cond, ctx, "prop")} then ${renderExpr(expr.thenBranch, ctx, mode)} else ${renderExpr(expr.elseBranch, ctx, mode)})`;

    case "UnaryOp":
      if (expr.op === "!") {
        return mode === "prop"
          ? `(¬ ${renderExpr(expr.expr, ctx, "prop")})`
          : `(!${renderExpr(expr.expr, ctx, "val")})`;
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
      if (args.length === 1 && args[0]!.tag === "UnitLit") {
        return renderedHead;
      }
      const argStrs = args.map((a) => {
        const s = renderExpr(a, ctx, "val");
        return /[\s()]/.test(s) && !(s.startsWith("(") && s.endsWith(")")) ? `(${s})` : s;
      });
      return `(${renderedHead} ${argStrs.join(" ")})`;
    }

    case "Field": {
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
    case "Sym":
      return `Eq.symm (${renderExpr(expr.proof, ctx, "val")})`;
    case "Trans":
      return `Eq.trans (${renderExpr(expr.left, ctx, "val")}) (${renderExpr(expr.right, ctx, "val")})`;
    case "Absurd":
      return `(False.elim (by cases (${renderExpr(expr.proof, ctx, "val")})))`;
    case "Rewrite":
      return `(by rw [${renderExpr(expr.eqProof, ctx, "val")}]; exact ${renderExpr(expr.body, ctx, "val")})`;
    case "Injection":
      return `(by injections)`;
  }
}

function renderMatchCasePattern(c: SurfaceMatchCase): string {
  if (c.variant === "Zero") {
    return "0";
  }
  if (c.variant === "Succ") {
    const k = leanIdent(c.bindings[0] ?? "k");
    return `${k} + 1`;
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
    lines.push(`| ${renderMatchCasePattern(c)} => ${renderExpr(c.body, ctx, mode)}`);
  }
  return `(${lines.join("\n")})`;
}

function renderLinearTactic(ctx: LeanEmitCtx): string {
  const simpList = ctx.defNames.length > 0 ? `simp only [${ctx.defNames.join(", ")}] at *; ` : "";
  return `(by ${simpList}omega)`;
}

function renderTacticProofBody(proof: SurfaceExpr, ctx: LeanEmitCtx, indent = "  "): string[] {
  switch (proof.tag) {
    case "Refl":
      return [`${indent}rfl`];
    case "Linear": {
      const simpList = ctx.defNames.length > 0 ? `${indent}simp only [${ctx.defNames.join(", ")}] at *\n` : "";
      return [`${simpList}${indent}omega`];
    }
    case "Sym":
      return [`${indent}exact Eq.symm (${renderExpr(proof.proof, ctx, "val")})`];
    case "Trans":
      return [`${indent}exact Eq.trans (${renderExpr(proof.left, ctx, "val")}) (${renderExpr(proof.right, ctx, "val")})`];
    case "Absurd":
      return [`${indent}nomatch (${renderExpr(proof.proof, ctx, "val")})`];
    case "Rewrite": {
      const lines = [`${indent}rw [${renderExpr(proof.eqProof, ctx, "val")}]`];
      lines.push(...renderTacticProofBody(proof.body, ctx, indent));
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
        if (c.variant === "Zero") {
          patHead = "zero";
        } else if (c.variant === "Succ") {
          const k = leanIdent(c.bindings[0] ?? "k");
          patHead = `succ ${k}`;
        } else {
          const bindingsStr = c.bindings.map(leanIdent).join(" ");
          patHead = bindingsStr ? `${leanIdent(c.variant)} ${bindingsStr}` : leanIdent(c.variant);
        }
        lines.push(`${indent}| ${patHead} =>`);
        lines.push(...renderTacticProofBody(c.body, ctx, `${indent}  `));
      }
      return lines;
    }
    default:
      return [`${indent}exact ${renderExpr(proof, ctx, "val")}`];
  }
}

function renderTypeDecl(decl: Extract<SurfaceDecl, { tag: "TypeDecl" }>, ctx: LeanEmitCtx): string {
  const name = leanIdent(decl.name);
  const uSuffix = renderUnivParams(decl.univParams);
  const paramStr = decl.params.map((p) => renderParamBinder(p, ctx)).join(" ");
  const headerPrefix = paramStr ? `${name}${uSuffix} ${paramStr}` : `${name}${uSuffix}`;

  if (decl.body.tag === "RecordLit" && decl.body.spread === null) {
    const f = decl.body.fields;
    if (f.length === 1 && f[0]!.val.tag === "BinOp") {
      // Single-field ordinary record literal
    }
    const lines = [`structure ${headerPrefix} where`];
    for (const field of f) {
      lines.push(`  ${leanIdent(field.name)} : ${renderExpr(field.val, ctx, "type")}`);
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
      return [
        `structure ${headerPrefix} where`,
        `  value : ${renderExpr(valField.ty, ctx, "type")}`,
        `  prf : ${renderExpr(prfField.ty, ctx, "prop")}`,
      ].join("\n");
    }
    const lines = [`structure ${headerPrefix} where`];
    for (const field of decl.body.fields) {
      const fieldMode: ExprMode = isSimpleBoolPropBin(field.ty) ? "prop" : "type";
      lines.push(`  ${leanIdent(field.name)} : ${renderExpr(field.ty, ctx, fieldMode)}`);
    }
    return lines.join("\n");
  }

  return `abbrev ${headerPrefix} := ${renderExpr(decl.body, ctx, "type")}`;
}

function renderEnumDecl(decl: Extract<SurfaceDecl, { tag: "EnumDecl" }>, ctx: LeanEmitCtx): string {
  const name = leanIdent(decl.name);
  const uSuffix = renderUnivParams(decl.univParams);
  const paramsStr = decl.params.map((p) => renderParamBinder(p, ctx)).join(" ");
  const idxArrow =
    decl.indices && decl.indices.length > 0
      ? decl.indices.map((idx) => `(${leanIdent(idx.name)} : ${renderExpr(idx.ty, ctx, "type")}) -> `).join("")
      : "";
  const sortStr = decl.targetSort ? renderExpr(decl.targetSort, ctx, "type") : "Type";
  const header = `inductive ${name}${uSuffix}${paramsStr ? ` ${paramsStr}` : ""} : ${idxArrow}${sortStr} where`;
  const lines = [header];
  const enumCtx: LeanEmitCtx = { ...ctx, currentInductive: name };
  for (const v of decl.variants) {
    const implicitStr = (v.implicitParams ?? []).map((p) => renderParamBinder(p, enumCtx)).join(" ");
    const explicitStr = v.fields.map((f) => renderParamBinder({ ...f, implicit: false }, enumCtx)).join(" ");
    const allFields = [implicitStr, explicitStr].filter(Boolean).join(" ");
    const retStr = v.returnType ? ` : ${renderExpr(v.returnType, enumCtx, "type")}` : "";
    lines.push(`  | ${leanIdent(v.name)}${allFields ? ` ${allFields}` : ""}${retStr}`);
  }
  return lines.join("\n");
}

function renderFnDecl(decl: Extract<SurfaceDecl, { tag: "FnDecl" }>, ctx: LeanEmitCtx): string {
  const name = leanIdent(decl.name);
  const uSuffix = renderUnivParams(decl.univParams);
  const paramsStr = decl.params
    .map((p) => {
      const pMode: ExprMode = isSimpleBoolPropBin(p.ty) ? "prop" : "type";
      const pName = leanIdent(p.name);
      const pTy = renderExpr(p.ty, ctx, pMode);
      return p.implicit ? `{${pName} : ${pTy}}` : `(${pName} : ${pTy})`;
    })
    .join(" ");
  const retStr = renderExpr(decl.retType, ctx, "type");
  const bodyStr = renderExpr(decl.body, ctx, "val");
  ctx.defNames.push(name);
  return `def ${name}${uSuffix}${paramsStr ? ` ${paramsStr}` : ""} : ${retStr} :=\n  ${bodyStr.replace(/\n/g, "\n  ")}`;
}

function renderLawDecl(decl: Extract<SurfaceDecl, { tag: "LawDecl" }>, ctx: LeanEmitCtx): string {
  const name = leanIdent(decl.name);
  const uSuffix = renderUnivParams(decl.univParams);
  const paramsStr = decl.params
    .map((p) => {
      const pMode: ExprMode = isSimpleBoolPropBin(p.ty) ? "prop" : "type";
      const pName = leanIdent(p.name);
      const pTy = renderExpr(p.ty, ctx, pMode);
      return p.implicit ? `{${pName} : ${pTy}}` : `(${pName} : ${pTy})`;
    })
    .join(" ");
  const goalStr = renderExpr(decl.goal, ctx, "prop");
  const proofLines = renderTacticProofBody(decl.proof, ctx, "  ");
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
        const innerChunks = renderDeclList(decl.decls, ctx, importResolver, visitedImports);
        chunks.push(["mutual", ...innerChunks, "end"].join("\n\n"));
        break;
      }
    }
  }

  return chunks;
}

export function generateLeanFromHoo(
  source: string,
  options?: GenerateLeanOptions,
): string {
  const decls = parseProgram(source);
  const ctx: LeanEmitCtx = {
    enumCtors: new Set(),
    defNames: [],
    recordTypeNames: new Map(),
  };

  const chunks = renderDeclList(decls, ctx, options?.importResolver, new Set());
  const header = [
    "-- Auto-generated by Owl (.hoo -> Lean 4 cross-verifier). DO NOT EDIT.",
    ...(options?.moduleName ? [`-- Source: ${options.moduleName}`] : []),
    "",
  ];
  return [...header, ...chunks].join("\n\n").replace(/\n{3,}/g, "\n\n").trimEnd() + "\n";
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
  const ctx: LeanEmitCtx = {
    enumCtors: new Set(),
    defNames: [],
    recordTypeNames: new Map(),
  };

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
    [
      "-- Auto-generated by Owl (.hoo -> Lean 4 cross-verifier). DO NOT EDIT.",
      `-- Source: ${path.basename(absPath)}`,
      "",
      ...chunks,
    ]
      .join("\n\n")
      .replace(/\n{3,}/g, "\n\n")
      .trimEnd() + "\n";

  const outPath = path.join(path.dirname(absPath), `${path.basename(absPath, ".hoo")}.lean`);
  return { outPath, leanCode };
}
