import type {
  CoreBinOpKind,
  CoreMatchCase,
  CoreTerm,
  DomainKind,
  SurfaceDecl,
  SurfaceExpr,
  SurfaceParam,
} from "./ast.mts";
import { OwlError, type Span } from "./errors.mts";
import { proveLinear } from "./linear.mts";
import {
  applyClosure,
  conv,
  evalCore,
  makeNeutralVar,
  prettyValue,
  quote,
  type GlobalEnumDef,
  type GlobalEnumVariant,
  type GlobalEntry,
  type GlobalEnv,
  type GlobalFnDef,
  type Value,
  type VType,
} from "./nbe.mts";

export interface AnalysisDiagnostic {
  readonly phase: string;
  readonly message: string;
  readonly span: Span | undefined;
}

export interface HoverRecord {
  readonly span: Span;
  readonly markdown: string;
  readonly defSpan?: Span;
  readonly defUri?: string;
}

export interface CompletionTargetInfo {
  readonly targetType: VType;
  readonly depth: number;
  readonly names: ReadonlyArray<string>;
}

export interface ScopeSymbolInfo {
  readonly name: string;
  readonly detail: string;
  readonly kind: "var" | "fn" | "type" | "enum" | "law";
}

export interface ImportedModuleInfo {
  readonly checked: CheckedProgram;
  readonly uri?: string;
  readonly defSpans?: ReadonlyMap<string, Span>;
  readonly defUris?: ReadonlyMap<string, string>;
  readonly recordFieldSpans?: ReadonlyMap<string, ReadonlyMap<string, Span>>;
  readonly fieldDefUris?: ReadonlyMap<string, ReadonlyMap<string, string>>;
  readonly enumVariantSpans?: ReadonlyMap<string, ReadonlyMap<string, Span>>;
  readonly enumVariantDefUris?: ReadonlyMap<string, ReadonlyMap<string, string>>;
}

export interface CheckOptions {
  readonly modules?: ReadonlyMap<string, ImportedModuleInfo>;
  readonly importResolver?: (specifier: string, span: Span) => ImportedModuleInfo;
}

export interface ModuleCompletionTarget {
  readonly moduleName: string;
  readonly mod: ImportedModuleInfo;
}

export interface AnalysisCollector {
  readonly diagnostics: AnalysisDiagnostic[];
  readonly hovers: HoverRecord[];
  readonly defSpans: Map<string, Span>;
  readonly defUris: Map<string, string>;
  readonly recordFieldSpans: Map<string, Map<string, Span>>;
  readonly fieldDefUris: Map<string, Map<string, string>>;
  readonly enumVariantSpans: Map<string, Map<string, Span>>;
  readonly enumVariantDefUris: Map<string, Map<string, string>>;
  readonly completionToken: string;
  completionHit: CompletionTargetInfo | null;
  moduleCompletionHit: ModuleCompletionTarget | null;
  scopeAtCompletion: ScopeSymbolInfo[];
}

export interface LocalBinding {
  readonly name: string;
  readonly ty: VType;
  readonly tyCore: CoreTerm;
  readonly isProp: boolean;
  readonly level: number;
  readonly defSpan?: Span;
}

export interface CheckCtx {
  readonly globals: Map<string, GlobalEntry>;
  readonly enumDefs: Map<string, GlobalEnumDef>;
  readonly modules: ReadonlyMap<string, ImportedModuleInfo>;
  readonly locals: ReadonlyArray<LocalBinding>;
  readonly env: ReadonlyArray<Value>;
  readonly source: string;
  readonly collector?: AnalysisCollector;
}

export interface LawCheckResult {
  readonly name: string;
  readonly goal: CoreTerm;
}

export interface CheckedProgram {
  readonly globals: GlobalEnv;
  readonly enumDefs: ReadonlyMap<string, GlobalEnumDef>;
  readonly declOrder: ReadonlyArray<string>;
  readonly laws: ReadonlyArray<LawCheckResult>;
}

function emptyCtx(
  source: string,
  collector?: AnalysisCollector,
  modules: ReadonlyMap<string, ImportedModuleInfo> = new Map(),
): CheckCtx {
  return {
    globals: new Map(),
    enumDefs: new Map(),
    modules,
    locals: [],
    env: [],
    source,
    ...(collector !== undefined ? { collector } : {}),
  };
}

function pushLocal(
  ctx: CheckCtx,
  name: string,
  ty: VType,
  isProp: boolean,
  defSpan?: Span,
): CheckCtx {
  const level = ctx.env.length;
  const tyCore = quote(level, ty);
  const fresh = makeNeutralVar(level, name, ty);
  return {
    globals: ctx.globals,
    enumDefs: ctx.enumDefs,
    modules: ctx.modules,
    locals: [
      ...ctx.locals,
      { name, ty, tyCore, isProp, level, ...(defSpan !== undefined ? { defSpan } : {}) },
    ],
    env: [...ctx.env, fresh],
    source: ctx.source,
    ...(ctx.collector !== undefined ? { collector: ctx.collector } : {}),
  };
}

function localNames(ctx: CheckCtx): string[] {
  return ctx.locals.map((l) => l.name);
}

function recordHover(
  ctx: CheckCtx,
  span: Span | undefined,
  markdown: string,
  defSpan?: Span,
  defUri?: string,
): void {
  if (!ctx.collector || !span) {
    return;
  }
  ctx.collector.hovers.push({
    span,
    markdown,
    ...(defSpan !== undefined ? { defSpan } : {}),
    ...(defUri !== undefined ? { defUri } : {}),
  });
}

function formatTypeCode(ctx: CheckCtx, val: VType): string {
  // Unwrap Eq(Bool, expr, true) back to cleaner boolean proposition when displaying
  if (
    val.tag === "VEqType" &&
    val.ty.tag === "VPrimType" &&
    val.ty.kind === "Bool" &&
    val.right.tag === "VBool" &&
    val.right.value === true &&
    val.left.tag !== "VBool"
  ) {
    return prettyValue(ctx.env.length, val.left, localNames(ctx));
  }
  return prettyValue(ctx.env.length, val, localNames(ctx));
}

function recordProofState(
  ctx: CheckCtx,
  span: Span | undefined,
  tacticLabel: string,
  goal: VType,
): void {
  if (!ctx.collector || !span) {
    return;
  }
  const hyps = ctx.locals
    .filter((b) => b.isProp && !b.name.startsWith("_"))
    .map((b) => `- \`${b.name} : ${formatTypeCode(ctx, b.ty)}\``);
  const hypBlock = hyps.length > 0 ? hyps.join("\n") : "- *(none)*";
  const goalStr = formatTypeCode(ctx, goal);
  const md = [
    `**Proof State** (\`${tacticLabel}\`)`,
    "",
    "**Hypotheses:**",
    hypBlock,
    "",
    "**Goal:**",
    "```owl",
    goalStr,
    "```",
  ].join("\n");
  recordHover(ctx, span, md);
}

function captureScopeSymbols(ctx: CheckCtx): ScopeSymbolInfo[] {
  const out: ScopeSymbolInfo[] = [];
  const seen = new Set<string>();
  for (let i = ctx.locals.length - 1; i >= 0; i--) {
    const b = ctx.locals[i]!;
    if (!b.name.startsWith("_") && !seen.has(b.name)) {
      seen.add(b.name);
      out.push({ name: b.name, detail: formatTypeCode(ctx, b.ty), kind: "var" });
    }
  }
  for (const [name, g] of ctx.globals) {
    if (name.includes("::") || seen.has(name)) continue;
    seen.add(name);
    const evalGlobals =
      g.tag === "Fn" || g.tag === "Law" ? (g.moduleGlobals ?? ctx.globals) : ctx.globals;
    if (g.tag === "Fn") {
      const fnTy = evalCore([], evalGlobals, g.fullType);
      out.push({ name, detail: prettyValue(0, fnTy, []), kind: "fn" });
    } else if (g.tag === "TypeAlias") {
      out.push({ name, detail: prettyValue(0, g.value, []), kind: "type" });
    } else if (g.tag === "Enum") {
      out.push({
        name,
        detail: `enum ${name} { ${g.variants.map((v) => v.name).join(", ")} }`,
        kind: "enum",
      });
    } else if (g.tag === "Law") {
      const lawTy = evalCore([], evalGlobals, g.fullType);
      out.push({ name, detail: prettyValue(0, lawTy, []), kind: "law" });
    }
  }
  return out;
}

function recordSigKey(fieldNames: ReadonlyArray<string>): string {
  return fieldNames.join(",");
}

function isPropType(ctx: CheckCtx, ty: VType): boolean {
  const sort = typeOfType(ctx, ty);
  return sort === 0;
}

function typeOfType(ctx: CheckCtx, ty: VType): number {
  switch (ty.tag) {
    case "VSort":
      return ty.level + 1;
    case "VPrimType":
    case "VRecordType":
    case "VEnumType":
      return 1;
    case "VEqType":
      return 0;
    case "VPi": {
      const cod = applyClosure(ty.codomain, makeNeutralVar(ctx.env.length, ty.name, ty.domain));
      const nextCtx = pushLocal(ctx, ty.name, ty.domain, isPropType(ctx, ty.domain));
      const v = typeOfType(nextCtx, cod);
      if (v === 0) return 0;
      const u = typeOfType(ctx, ty.domain);
      return Math.max(u, v);
    }
    default:
      return 1;
  }
}

function unwrapRecordType(
  ctx: CheckCtx,
  val: VType,
  span?: Span,
): ReadonlyArray<{ readonly name: string; readonly ty: VType }> {
  if (val.tag === "VRecordType") {
    return val.fields;
  }
  throw new OwlError(
    "Type",
    `Expected a record type, got '${prettyValue(ctx.env.length, val, localNames(ctx))}'`,
    ctx.source,
    span,
  );
}

function checkIsType(
  ctx: CheckCtx,
  expr: SurfaceExpr,
): { readonly term: CoreTerm; readonly value: VType; readonly sortLevel: number } {
  if (expr.tag === "RecordLit" && expr.spread === null) {
    const fields: Array<{ readonly name: string; readonly ty: CoreTerm }> = [];
    const seen = new Set<string>();
    for (const f of expr.fields) {
      if (seen.has(f.name)) {
        throw new OwlError("Type", `Duplicate field '${f.name}' in record type`, ctx.source, f.span);
      }
      seen.add(f.name);
      const res = checkIsType(ctx, f.val);
      if (res.sortLevel === 0) {
        throw new OwlError(
          "Type",
          `Record field '${f.name}' cannot have Prop type in v0.1`,
          ctx.source,
          f.span,
        );
      }
      fields.push({ name: f.name, ty: res.term });
      if (f.span) {
        recordHover(
          ctx,
          f.span,
          `\`\`\`owl\n(field) ${f.name}: ${prettyValue(ctx.env.length, res.value, localNames(ctx))}\n\`\`\``,
          f.span,
        );
      }
    }
    const term: CoreTerm = { tag: "RecordType", fields };
    const value = evalCore(ctx.env, ctx.globals, term);
    return { term, value, sortLevel: 1 };
  }

  const res = infer(ctx, expr);
  if (res.ty.tag === "VSort") {
    const value = evalCore(ctx.env, ctx.globals, res.term);
    return { term: res.term, value, sortLevel: res.ty.level };
  }

  if (res.ty.tag === "VPrimType" && res.ty.kind === "Bool") {
    const lifted: CoreTerm = {
      tag: "EqType",
      ty: { tag: "PrimType", kind: "Bool" },
      left: res.term,
      right: { tag: "Lit", lit: { tag: "Bool", value: true } },
    };
    const value = evalCore(ctx.env, ctx.globals, lifted);
    return { term: lifted, value, sortLevel: 0 };
  }

  throw new OwlError(
    "Type",
    `Expected a Type or Prop, but '${prettyValue(ctx.env.length, res.ty, localNames(ctx))}' is not a type`,
    ctx.source,
    expr.span,
  );
}

function isDefinitelyContradictory(eqTy: Value): string | null {
  if (eqTy.tag !== "VEqType") {
    return null;
  }
  const { left, right } = eqTy;
  if (left.tag === "VBool" && right.tag === "VBool" && left.value !== right.value) {
    return `${left.value} === ${right.value}`;
  }
  if (left.tag === "VNat" && right.tag === "VNat" && left.value !== right.value) {
    return `${left.value}n === ${right.value}n`;
  }
  if (left.tag === "VInt" && right.tag === "VInt" && left.value !== right.value) {
    return `${left.value} === ${right.value}`;
  }
  if (left.tag === "VString" && right.tag === "VString" && left.value !== right.value) {
    return `${JSON.stringify(left.value)} === ${JSON.stringify(right.value)}`;
  }
  if (
    left.tag === "VEnumVal" &&
    right.tag === "VEnumVal" &&
    left.enumName === right.enumName &&
    left.variant !== right.variant
  ) {
    return `${left.enumName}.${left.variant} === ${right.enumName}.${right.variant}`;
  }
  return null;
}

function replaceQuotedTerm(target: CoreTerm, from: CoreTerm, to: CoreTerm): CoreTerm {
  const fromJson = JSON.stringify(from, (_k, v) => (typeof v === "bigint" ? `${v}n` : v));
  const targetJson = JSON.stringify(target, (_k, v) => (typeof v === "bigint" ? `${v}n` : v));
  if (targetJson === fromJson) {
    return to;
  }
  switch (target.tag) {
    case "Var":
    case "Global":
    case "Sort":
    case "PrimType":
    case "Lit":
    case "EnumType":
    case "Refl":
    case "Proof":
      return target;
    case "App":
      return {
        tag: "App",
        fn: replaceQuotedTerm(target.fn, from, to),
        arg: replaceQuotedTerm(target.arg, from, to),
      };
    case "Field":
      return {
        tag: "Field",
        target: replaceQuotedTerm(target.target, from, to),
        field: target.field,
      };
    case "Unary":
      return {
        tag: "Unary",
        op: target.op,
        expr: replaceQuotedTerm(target.expr, from, to),
      };
    case "Bin":
      return {
        tag: "Bin",
        op: target.op,
        domainKind: target.domainKind,
        left: replaceQuotedTerm(target.left, from, to),
        right: replaceQuotedTerm(target.right, from, to),
      };
    case "If":
      return {
        tag: "If",
        cond: replaceQuotedTerm(target.cond, from, to),
        thenBranch: replaceQuotedTerm(target.thenBranch, from, to),
        elseBranch: replaceQuotedTerm(target.elseBranch, from, to),
      };
    case "RecordLit":
      return {
        tag: "RecordLit",
        fields: target.fields.map((f) => ({
          name: f.name,
          val: replaceQuotedTerm(f.val, from, to),
        })),
      };
    case "EnumVal":
      return {
        tag: "EnumVal",
        enumName: target.enumName,
        variant: target.variant,
        fields: target.fields.map((f) => ({
          name: f.name,
          val: replaceQuotedTerm(f.val, from, to),
        })),
      };
    case "EqType":
      return {
        tag: "EqType",
        ty: replaceQuotedTerm(target.ty, from, to),
        left: replaceQuotedTerm(target.left, from, to),
        right: replaceQuotedTerm(target.right, from, to),
      };
    default:
      return target;
  }
}

function collectHypotheses(ctx: CheckCtx): Value[] {
  const hyps: Value[] = [];
  for (const b of ctx.locals) {
    if (b.isProp) {
      hyps.push(b.ty);
    }
  }
  return hyps;
}

function check(ctx: CheckCtx, expr: SurfaceExpr, expected: VType): CoreTerm {
  if (expr.tag === "Lam" && expr.paramType === null) {
    if (expected.tag !== "VPi") {
      throw new OwlError(
        "Type",
        `Cannot check unannotated lambda against non-function type '${prettyValue(ctx.env.length, expected, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
    const domIsProp = isPropType(ctx, expected.domain);
    const paramDefSpan = expr.paramSpan ?? expr.span;
    if (expr.paramSpan && expr.param !== "_") {
      recordHover(
        ctx,
        expr.paramSpan,
        `\`\`\`owl\n(param) ${expr.param}: ${formatTypeCode(ctx, expected.domain)}\n\`\`\``,
        paramDefSpan,
      );
    }
    const nextCtx = pushLocal(ctx, expr.param, expected.domain, domIsProp, paramDefSpan);
    const fresh = nextCtx.env[nextCtx.env.length - 1]!;
    const cod = applyClosure(expected.codomain, fresh);
    const bodyCore = check(nextCtx, expr.body, cod);
    return {
      tag: "Lam",
      name: expr.param,
      domain: quote(ctx.env.length, expected.domain),
      body: bodyCore,
    };
  }

  if (expr.tag === "IntToken" && !expr.explicitNat && expected.tag === "VPrimType" && expected.kind === "Int") {
    return { tag: "Lit", lit: { tag: "Int", value: expr.value } };
  }

  if (
    expr.tag === "UnaryOp" &&
    expr.op === "-" &&
    expr.expr.tag === "IntToken" &&
    !expr.expr.explicitNat &&
    expected.tag === "VPrimType" &&
    expected.kind === "Int"
  ) {
    return { tag: "Lit", lit: { tag: "Int", value: -expr.expr.value } };
  }

  if (expr.tag === "Let") {
    let valCore: CoreTerm;
    let valTy: VType;
    if (expr.ty !== null) {
      const tyInfo = checkIsType(ctx, expr.ty);
      valTy = tyInfo.value;
      valCore = check(ctx, expr.val, valTy);
    } else {
      const inf = infer(ctx, expr.val);
      valCore = inf.term;
      valTy = inf.ty;
    }
    const valVal = evalCore(ctx.env, ctx.globals, valCore);
    const isProp = isPropType(ctx, valTy);
    if (expr.nameSpan && expr.name !== "_") {
      recordHover(
        ctx,
        expr.nameSpan,
        `\`\`\`owl\n(let) ${expr.name}: ${formatTypeCode(ctx, valTy)}\n\`\`\``,
        expr.nameSpan,
      );
    }
    const nextCtx: CheckCtx = {
      globals: ctx.globals,
      enumDefs: ctx.enumDefs,
      modules: ctx.modules,
      locals: [
        ...ctx.locals,
        {
          name: expr.name,
          ty: valTy,
          tyCore: quote(ctx.env.length, valTy),
          isProp,
          level: ctx.env.length,
          ...(expr.nameSpan !== undefined ? { defSpan: expr.nameSpan } : {}),
        },
      ],
      env: [...ctx.env, valVal],
      source: ctx.source,
      ...(ctx.collector !== undefined ? { collector: ctx.collector } : {}),
    };
    const bodyCore = check(nextCtx, expr.body, expected);
    return {
      tag: "Let",
      name: expr.name,
      ty: quote(ctx.env.length, valTy),
      val: valCore,
      body: bodyCore,
    };
  }

  if (expr.tag === "If") {
    const condCore = check(ctx, expr.cond, { tag: "VPrimType", kind: "Bool" });
    const condVal = evalCore(ctx.env, ctx.globals, condCore);

    let thenCtx = ctx;
    let elseCtx = ctx;
    if (condCore.tag === "Var") {
      const targetLevel = ctx.env.length - 1 - condCore.index;
      thenCtx = refineCtxAtLevel(ctx, targetLevel, { tag: "VBool", value: true });
      elseCtx = refineCtxAtLevel(ctx, targetLevel, { tag: "VBool", value: false });
    }
    const thenProp: VType = {
      tag: "VEqType",
      ty: { tag: "VPrimType", kind: "Bool" },
      left: condVal,
      right: { tag: "VBool", value: true },
    };
    const elseProp: VType = {
      tag: "VEqType",
      ty: { tag: "VPrimType", kind: "Bool" },
      left: condVal,
      right: { tag: "VBool", value: false },
    };

    const expectedQuoted = quote(ctx.env.length, expected);
    const expectedThen = evalCore(thenCtx.env, ctx.globals, expectedQuoted);
    const expectedElse = evalCore(elseCtx.env, ctx.globals, expectedQuoted);

    const thenCtxNoShift: CheckCtx = {
      ...thenCtx,
      locals: [
        ...thenCtx.locals,
        { name: "_if_true", ty: thenProp, tyCore: quote(thenCtx.env.length, thenProp), isProp: true, level: -1 },
      ],
    };
    const elseCtxNoShift: CheckCtx = {
      ...elseCtx,
      locals: [
        ...elseCtx.locals,
        { name: "_if_false", ty: elseProp, tyCore: quote(elseCtx.env.length, elseProp), isProp: true, level: -1 },
      ],
    };
    return {
      tag: "If",
      cond: condCore,
      thenBranch: check(thenCtxNoShift, expr.thenBranch, expectedThen),
      elseBranch: check(elseCtxNoShift, expr.elseBranch, expectedElse),
    };
  }

  if (expr.tag === "Match") {
    return checkMatch(ctx, expr, expected).term;
  }

  if (expr.tag === "Refl") {
    recordProofState(ctx, expr.span, "refl", expected);
    if (expected.tag !== "VEqType") {
      throw new OwlError(
        "Proof",
        `'refl' requires an equality goal, but expected '${prettyValue(ctx.env.length, expected, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
    if (!conv(ctx.env.length, expected.left, expected.right)) {
      throw new OwlError(
        "Proof",
        `refl failed: left-hand side and right-hand side are not definitionally equal.\n  LHS: ${prettyValue(ctx.env.length, expected.left, localNames(ctx))}\n  RHS: ${prettyValue(ctx.env.length, expected.right, localNames(ctx))}`,
        ctx.source,
        expr.span,
      );
    }
    return {
      tag: "Refl",
      ty: quote(ctx.env.length, expected.ty),
      val: quote(ctx.env.length, expected.left),
    };
  }

  if (expr.tag === "Linear") {
    recordProofState(ctx, expr.span, "by linear", expected);
    if (expected.tag !== "VEqType" && !(expected.tag === "VPrimType" && expected.kind === "Bool")) {
      throw new OwlError(
        "Proof",
        `'linear' requires a Prop / arithmetic goal, got '${prettyValue(ctx.env.length, expected, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
    proveLinear(ctx.env.length, localNames(ctx), collectHypotheses(ctx), expected, ctx.source, expr.span);
    return { tag: "Proof", kind: "Linear" };
  }

  if (expr.tag === "Sym") {
    recordProofState(ctx, expr.span, "sym", expected);
    if (expected.tag !== "VEqType") {
      throw new OwlError("Proof", "'sym' requires an equality goal", ctx.source, expr.span);
    }
    const flipped: Value = {
      tag: "VEqType",
      ty: expected.ty,
      left: expected.right,
      right: expected.left,
    };
    check(ctx, expr.proof, flipped);
    return { tag: "Proof", kind: "Sym" };
  }

  if (expr.tag === "Trans") {
    recordProofState(ctx, expr.span, "trans", expected);
    if (expected.tag !== "VEqType") {
      throw new OwlError("Proof", "'trans' requires an equality goal", ctx.source, expr.span);
    }
    const p1 = infer(ctx, expr.left);
    if (p1.ty.tag !== "VEqType") {
      throw new OwlError("Proof", "First argument of 'trans' must be an equality proof", ctx.source, expr.left.span);
    }
    if (!conv(ctx.env.length, p1.ty.ty, expected.ty) || !conv(ctx.env.length, p1.ty.left, expected.left)) {
      throw new OwlError(
        "Proof",
        `First argument of 'trans' has type '${prettyValue(ctx.env.length, p1.ty, localNames(ctx))}', expected left side '${prettyValue(ctx.env.length, expected.left, localNames(ctx))}'`,
        ctx.source,
        expr.left.span,
      );
    }
    const restGoal: Value = {
      tag: "VEqType",
      ty: expected.ty,
      left: p1.ty.right,
      right: expected.right,
    };
    check(ctx, expr.right, restGoal);
    return { tag: "Proof", kind: "Trans" };
  }

  if (expr.tag === "Absurd") {
    recordProofState(ctx, expr.span, "absurd", expected);
    const p = infer(ctx, expr.proof);
    const contradiction = isDefinitelyContradictory(p.ty);
    if (contradiction === null) {
      throw new OwlError(
        "Proof",
        `'absurd' requires a contradictory proof (e.g. false === true or distinct variants), got '${prettyValue(ctx.env.length, p.ty, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
    return { tag: "Proof", kind: "Absurd" };
  }

  if (expr.tag === "Rewrite") {
    recordProofState(ctx, expr.span, "rewrite", expected);
    const eqRes = infer(ctx, expr.eqProof);
    if (eqRes.ty.tag !== "VEqType") {
      throw new OwlError("Proof", "'rewrite' requires an equality proof", ctx.source, expr.eqProof.span);
    }
    const depth = ctx.env.length;
    const goalQuoted = quote(depth, expected);
    const fromQuoted = quote(depth, eqRes.ty.left);
    const toQuoted = quote(depth, eqRes.ty.right);
    const rewrittenQuoted = replaceQuotedTerm(goalQuoted, fromQuoted, toQuoted);
    const rewrittenVal = evalCore(ctx.env, ctx.globals, rewrittenQuoted);
    check(ctx, expr.body, rewrittenVal);
    return { tag: "Proof", kind: "Rewrite" };
  }

  const inferred = infer(ctx, expr);
  if (!conv(ctx.env.length, inferred.ty, expected)) {
    throw new OwlError(
      "Type",
      `Type mismatch:\n  Expected: ${prettyValue(ctx.env.length, expected, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, inferred.ty, localNames(ctx))}`,
      ctx.source,
      expr.span,
    );
  }
  return inferred.term;
}

function refineCtxAtLevel(ctx: CheckCtx, level: number, refinedVal: Value): CheckCtx {
  if (level < 0 || level >= ctx.env.length) {
    return ctx;
  }
  const newEnv = [...ctx.env];
  newEnv[level] = refinedVal;

  const newLocals: LocalBinding[] = [];
  for (const b of ctx.locals) {
    if (b.level >= 0 && b.level > level) {
      const reEvaluatedTy = evalCore(newEnv.slice(0, b.level), ctx.globals, b.tyCore);
      newLocals.push({
        ...b,
        ty: reEvaluatedTy,
      });
      if (b.level < newEnv.length && newEnv[b.level]?.tag === "VNeutral") {
        newEnv[b.level] = makeNeutralVar(b.level, b.name, reEvaluatedTy);
      }
    } else {
      newLocals.push(b);
    }
  }
  return {
    globals: ctx.globals,
    enumDefs: ctx.enumDefs,
    modules: ctx.modules,
    locals: newLocals,
    env: newEnv,
    source: ctx.source,
    ...(ctx.collector !== undefined ? { collector: ctx.collector } : {}),
  };
}

function checkMatch(
  ctx: CheckCtx,
  expr: Extract<SurfaceExpr, { tag: "Match" }>,
  expected: VType | null,
): { readonly term: CoreTerm; readonly ty: VType } {
  const scrut = infer(ctx, expr.scrutinee);
  if (scrut.ty.tag !== "VEnumType") {
    throw new OwlError(
      "Type",
      `'match' scrutinee must be an enum type, got '${prettyValue(ctx.env.length, scrut.ty, localNames(ctx))}'`,
      ctx.source,
      expr.scrutinee.span,
    );
  }

  const enumName = scrut.ty.enumName;
  const gEnum = ctx.globals.get(enumName);
  const enumDef = gEnum?.tag === "Enum" ? gEnum : ctx.enumDefs.get(enumName);
  if (!enumDef) {
    throw new OwlError("Type", `Unknown enum '${enumName}'`, ctx.source, expr.scrutinee.span);
  }

  const scrutineeLevel =
    scrut.term.tag === "Var" ? ctx.env.length - 1 - scrut.term.index : -1;

  const covered = new Set<string>();
  const coreCases: CoreMatchCase[] = [];
  let inferredBranchTy: VType | null = expected;

  for (const c of expr.cases) {
    if (c.enumQualifier !== undefined && c.enumQualifier !== enumName) {
      throw new OwlError(
        "Type",
        `Variant qualifier '${c.enumQualifier}' does not match enum '${enumName}'`,
        ctx.source,
        c.span,
      );
    }
    const vDef = enumDef.variants.find((v) => v.name === c.variant);
    if (!vDef) {
      throw new OwlError(
        "Type",
        `Enum '${enumName}' has no variant '${c.variant}'`,
        ctx.source,
        c.span,
      );
    }
    if (covered.has(c.variant)) {
      throw new OwlError(
        "Type",
        `Duplicate match case '${enumName}.${c.variant}'`,
        ctx.source,
        c.span,
      );
    }
    covered.add(c.variant);

    if (c.bindings.length !== vDef.fields.length) {
      throw new OwlError(
        "Type",
        `Variant '${enumName}.${c.variant}' expects ${vDef.fields.length} binding(s), got ${c.bindings.length}`,
        ctx.source,
        c.span,
      );
    }

    const variantDefSpan = ctx.collector?.enumVariantSpans.get(enumName)?.get(vDef.name);
    const variantDefUri = ctx.collector?.enumVariantDefUris.get(enumName)?.get(vDef.name);
    if (c.qualifierSpan) {
      recordHover(
        ctx,
        c.qualifierSpan,
        `\`\`\`owl\nenum ${enumName} { ${enumDef.variants.map((v) => v.name).join(", ")} }\n\`\`\``,
        ctx.collector?.defSpans.get(enumName),
        ctx.collector?.defUris.get(enumName),
      );
    }
    if (c.variantSpan) {
      const fieldsSig = vDef.fields.map((f) => `${f.name}: ${prettyValue(0, evalCore([], ctx.globals, f.ty), [])}`).join(", ");
      const sig = vDef.fields.length === 0 ? `${enumName}.${vDef.name}` : `${enumName}.${vDef.name}(${fieldsSig})`;
      recordHover(ctx, c.variantSpan, `\`\`\`owl\n(variant) ${sig}\n\`\`\``, variantDefSpan, variantDefUri);
    }

    let branchCtx = ctx;
    const fieldVars: Array<{ readonly name: string; readonly val: Value }> = [];
    for (let i = 0; i < vDef.fields.length; i++) {
      const fDef = vDef.fields[i]!;
      const bName = c.bindings[i]!;
      const bSpan = c.bindingSpans?.[i];
      const fTy = evalCore([], ctx.globals, fDef.ty);
      if (bSpan) {
        recordHover(
          branchCtx,
          bSpan,
          `\`\`\`owl\n(pattern) ${bName}: ${prettyValue(branchCtx.env.length, fTy, localNames(branchCtx))}\n\`\`\``,
          bSpan,
        );
      }
      branchCtx = pushLocal(branchCtx, bName, fTy, isPropType(branchCtx, fTy), bSpan);
      fieldVars.push({ name: fDef.name, val: branchCtx.env[branchCtx.env.length - 1]! });
    }

    if (scrutineeLevel >= 0) {
      const refinedEnumVal: Value = {
        tag: "VEnumVal",
        enumName,
        variant: vDef.name,
        fields: fieldVars,
      };
      branchCtx = refineCtxAtLevel(branchCtx, scrutineeLevel, refinedEnumVal);
    }

    let bodyCore: CoreTerm;
    if (inferredBranchTy !== null) {
      const expectedAtParent = quote(ctx.env.length, inferredBranchTy);
      const refinedExpected = evalCore(branchCtx.env.slice(0, ctx.env.length), ctx.globals, expectedAtParent);
      bodyCore = check(branchCtx, c.body, refinedExpected);
    } else {
      const inf = infer(branchCtx, c.body);
      bodyCore = inf.term;
      inferredBranchTy = inf.ty;
    }

    coreCases.push({
      variant: c.variant,
      bindings: c.bindings,
      body: bodyCore,
    });
  }

  const missing = enumDef.variants.filter((v) => !covered.has(v.name)).map((v) => v.name);
  if (missing.length > 0) {
    throw new OwlError(
      "Type",
      `Non-exhaustive match on '${enumName}': missing case(s) ${missing.map((m) => `'${m}'`).join(", ")}`,
      ctx.source,
      expr.span,
    );
  }

  return {
    term: {
      tag: "Match",
      enumName,
      scrutinee: scrut.term,
      cases: coreCases,
    },
    ty: inferredBranchTy ?? { tag: "VPrimType", kind: "Unit" },
  };
}

function inferNumericBin(
  ctx: CheckCtx,
  leftExpr: SurfaceExpr,
  rightExpr: SurfaceExpr,
  span?: Span,
): {
  readonly left: CoreTerm;
  readonly right: CoreTerm;
  readonly domainKind: DomainKind;
  readonly domainTy: VType;
} {
  const leftIsPlainNum = leftExpr.tag === "IntToken" && !leftExpr.explicitNat;
  const rightIsPlainNum = rightExpr.tag === "IntToken" && !rightExpr.explicitNat;

  if (leftIsPlainNum && !rightIsPlainNum) {
    const r = infer(ctx, rightExpr);
    if (r.ty.tag === "VPrimType" && r.ty.kind === "Int") {
      const l = check(ctx, leftExpr, r.ty);
      return { left: l, right: r.term, domainKind: "Int", domainTy: r.ty };
    }
  }
  if (rightIsPlainNum && !leftIsPlainNum) {
    const l = infer(ctx, leftExpr);
    if (l.ty.tag === "VPrimType" && l.ty.kind === "Int") {
      const r = check(ctx, rightExpr, l.ty);
      return { left: l.term, right: r, domainKind: "Int", domainTy: l.ty };
    }
  }

  const l = infer(ctx, leftExpr);
  if (l.ty.tag !== "VPrimType" || (l.ty.kind !== "Nat" && l.ty.kind !== "Int")) {
    throw new OwlError(
      "Type",
      `Arithmetic operator expects Nat or Int, got '${prettyValue(ctx.env.length, l.ty, localNames(ctx))}'`,
      ctx.source,
      span,
    );
  }
  const rCore = check(ctx, rightExpr, l.ty);
  return { left: l.term, right: rCore, domainKind: l.ty.kind, domainTy: l.ty };
}

function infer(ctx: CheckCtx, expr: SurfaceExpr): { readonly term: CoreTerm; readonly ty: VType } {
  switch (expr.tag) {
    case "Sort":
      return {
        term: { tag: "Sort", level: expr.level },
        ty: { tag: "VSort", level: expr.level + 1 },
      };

    case "PrimType":
      return {
        term: { tag: "PrimType", kind: expr.kind },
        ty: { tag: "VSort", level: 1 },
      };

    case "IntToken":
      return {
        term: { tag: "Lit", lit: { tag: "Nat", value: expr.value } },
        ty: { tag: "VPrimType", kind: "Nat" },
      };

    case "BoolLit":
      return {
        term: { tag: "Lit", lit: { tag: "Bool", value: expr.value } },
        ty: { tag: "VPrimType", kind: "Bool" },
      };

    case "StringLit":
      return {
        term: { tag: "Lit", lit: { tag: "String", value: expr.value } },
        ty: { tag: "VPrimType", kind: "String" },
      };

    case "UnitLit":
      return {
        term: { tag: "Lit", lit: { tag: "Unit" } },
        ty: { tag: "VPrimType", kind: "Unit" },
      };

    case "Var": {
      if (ctx.collector && expr.name === ctx.collector.completionToken) {
        ctx.collector.scopeAtCompletion = captureScopeSymbols(ctx);
      }
      for (let i = ctx.locals.length - 1; i >= 0; i--) {
        const b = ctx.locals[i]!;
        if (b.name === expr.name && b.level >= 0) {
          recordHover(
            ctx,
            expr.span,
            `\`\`\`owl\n${b.name}: ${formatTypeCode(ctx, b.ty)}\n\`\`\``,
            b.defSpan,
          );
          return {
            term: { tag: "Var", index: ctx.env.length - 1 - b.level, debugName: b.name },
            ty: b.ty,
          };
        }
      }
      const g = ctx.globals.get(expr.name);
      if (g) {
        const defSpan = ctx.collector?.defSpans.get(expr.name);
        const defUri = ctx.collector?.defUris.get(expr.name);
        const evalGlobals =
          g.tag === "Fn" || g.tag === "Law" ? (g.moduleGlobals ?? ctx.globals) : ctx.globals;
        if (g.tag === "Fn") {
          const fnTy = evalCore([], evalGlobals, g.fullType);
          recordHover(
            ctx,
            expr.span,
            `\`\`\`owl\nfn ${expr.name}: ${prettyValue(0, fnTy, [])}\n\`\`\``,
            defSpan,
            defUri,
          );
          return {
            term: { tag: "Global", name: expr.name },
            ty: fnTy,
          };
        }
        if (g.tag === "TypeAlias") {
          recordHover(
            ctx,
            expr.span,
            `\`\`\`owl\ntype ${expr.name} = ${prettyValue(0, g.value, [])}\n\`\`\``,
            defSpan,
            defUri,
          );
          return {
            term: { tag: "Global", name: expr.name },
            ty: g.ty,
          };
        }
        if (g.tag === "Enum") {
          recordHover(
            ctx,
            expr.span,
            `\`\`\`owl\nenum ${expr.name} { ${g.variants.map((v) => v.name).join(", ")} }\n\`\`\``,
            defSpan,
            defUri,
          );
          return {
            term: { tag: "EnumType", enumName: expr.name },
            ty: { tag: "VSort", level: 1 },
          };
        }
        if (g.tag === "Law") {
          const lawTy = evalCore([], evalGlobals, g.fullType);
          recordHover(
            ctx,
            expr.span,
            `\`\`\`owl\nlaw ${expr.name}: ${prettyValue(0, lawTy, [])}\n\`\`\``,
            defSpan,
            defUri,
          );
          return {
            term: { tag: "Global", name: expr.name },
            ty: lawTy,
          };
        }
      }
      throw new OwlError("Type", `Undefined identifier '${expr.name}'`, ctx.source, expr.span);
    }

    case "Pi": {
      const dom = checkIsType(ctx, expr.domain);
      const domIsProp = dom.sortLevel === 0;
      const paramDefSpan = expr.paramSpan ?? expr.span;
      if (expr.paramSpan && expr.param !== "_") {
        recordHover(
          ctx,
          expr.paramSpan,
          `\`\`\`owl\n(param) ${expr.param}: ${formatTypeCode(ctx, dom.value)}\n\`\`\``,
          paramDefSpan,
        );
      }
      const nextCtx = pushLocal(ctx, expr.param, dom.value, domIsProp, paramDefSpan);
      const cod = checkIsType(nextCtx, expr.codomain);
      const piLevel = cod.sortLevel === 0 ? 0 : Math.max(dom.sortLevel, cod.sortLevel);
      return {
        term: { tag: "Pi", name: expr.param, domain: dom.term, codomain: cod.term },
        ty: { tag: "VSort", level: piLevel },
      };
    }

    case "Lam": {
      if (expr.paramType === null) {
        throw new OwlError(
          "Type",
          `Cannot infer type of unannotated lambda parameter '${expr.param}'; add a type annotation`,
          ctx.source,
          expr.span,
        );
      }
      const dom = checkIsType(ctx, expr.paramType);
      const domIsProp = dom.sortLevel === 0;
      const paramDefSpan = expr.paramSpan ?? expr.span;
      if (expr.paramSpan && expr.param !== "_") {
        recordHover(
          ctx,
          expr.paramSpan,
          `\`\`\`owl\n(param) ${expr.param}: ${formatTypeCode(ctx, dom.value)}\n\`\`\``,
          paramDefSpan,
        );
      }
      const nextCtx = pushLocal(ctx, expr.param, dom.value, domIsProp, paramDefSpan);
      const body = infer(nextCtx, expr.body);
      const codCore = quote(nextCtx.env.length, body.ty);
      return {
        term: { tag: "Lam", name: expr.param, domain: dom.term, body: body.term },
        ty: {
          tag: "VPi",
          name: expr.param,
          domain: dom.value,
          codomain: { env: ctx.env, globals: ctx.globals, body: codCore },
        },
      };
    }

    case "App": {
      const fnRes = infer(ctx, expr.fn);
      if (fnRes.ty.tag !== "VPi") {
        throw new OwlError(
          "Type",
          `Cannot call non-function of type '${prettyValue(ctx.env.length, fnRes.ty, localNames(ctx))}'`,
          ctx.source,
          expr.fn.span,
        );
      }
      const argCore = check(ctx, expr.arg, fnRes.ty.domain);
      const argVal = evalCore(ctx.env, ctx.globals, argCore);
      const retTy = applyClosure(fnRes.ty.codomain, argVal);
      return {
        term: { tag: "App", fn: fnRes.term, arg: argCore },
        ty: retTy,
      };
    }

    case "Let": {
      let valCore: CoreTerm;
      let valTy: VType;
      if (expr.ty !== null) {
        const tyInfo = checkIsType(ctx, expr.ty);
        valTy = tyInfo.value;
        valCore = check(ctx, expr.val, valTy);
      } else {
        const inf = infer(ctx, expr.val);
        valCore = inf.term;
        valTy = inf.ty;
      }
      const valVal = evalCore(ctx.env, ctx.globals, valCore);
      const isProp = isPropType(ctx, valTy);
      if (expr.nameSpan && expr.name !== "_") {
        recordHover(
          ctx,
          expr.nameSpan,
          `\`\`\`owl\n(let) ${expr.name}: ${formatTypeCode(ctx, valTy)}\n\`\`\``,
          expr.nameSpan,
        );
      }
      const nextCtx: CheckCtx = {
        globals: ctx.globals,
        enumDefs: ctx.enumDefs,
        modules: ctx.modules,
        locals: [
          ...ctx.locals,
          {
            name: expr.name,
            ty: valTy,
            tyCore: quote(ctx.env.length, valTy),
            isProp,
            level: ctx.env.length,
            ...(expr.nameSpan !== undefined ? { defSpan: expr.nameSpan } : {}),
          },
        ],
        env: [...ctx.env, valVal],
        source: ctx.source,
        ...(ctx.collector !== undefined ? { collector: ctx.collector } : {}),
      };
      const body = infer(nextCtx, expr.body);
      const bodyTyCore = quote(nextCtx.env.length, body.ty);
      const retTy = evalCore([...ctx.env, valVal], ctx.globals, bodyTyCore);
      return {
        term: {
          tag: "Let",
          name: expr.name,
          ty: quote(ctx.env.length, valTy),
          val: valCore,
          body: body.term,
        },
        ty: retTy,
      };
    }

    case "If": {
      const condCore = check(ctx, expr.cond, { tag: "VPrimType", kind: "Bool" });
      const thenRes = infer(ctx, expr.thenBranch);
      const elseCore = check(ctx, expr.elseBranch, thenRes.ty);
      return {
        term: { tag: "If", cond: condCore, thenBranch: thenRes.term, elseBranch: elseCore },
        ty: thenRes.ty,
      };
    }

    case "RecordType": {
      const fields = expr.fields.map((f) => {
        const tyRes = checkIsType(ctx, f.ty);
        if (f.span) {
          recordHover(
            ctx,
            f.span,
            `\`\`\`owl\n(field) ${f.name}: ${prettyValue(ctx.env.length, tyRes.value, localNames(ctx))}\n\`\`\``,
            f.span,
          );
        }
        return {
          name: f.name,
          ty: tyRes.term,
        };
      });
      return {
        term: { tag: "RecordType", fields },
        ty: { tag: "VSort", level: 1 },
      };
    }

    case "RecordLit": {
      if (expr.spread !== null) {
        const base = infer(ctx, expr.spread);
        const baseFields = unwrapRecordType(ctx, base.ty, expr.spread.span);
        const sig = recordSigKey(baseFields.map((bf) => bf.name));
        const fieldDefMap = ctx.collector?.recordFieldSpans.get(sig);
        const fieldUriMap = ctx.collector?.fieldDefUris.get(sig);
        const overrides = new Map<string, { readonly val: SurfaceExpr; readonly span?: Span }>();
        for (const f of expr.fields) {
          const bf = baseFields.find((item) => item.name === f.name);
          if (!bf) {
            throw new OwlError(
              "Type",
              `Unknown field '${f.name}' in record spread`,
              ctx.source,
              f.span,
            );
          }
          if (f.span) {
            recordHover(
              ctx,
              f.span,
              `\`\`\`owl\n(field) ${f.name}: ${prettyValue(ctx.env.length, bf.ty, localNames(ctx))}\n\`\`\``,
              fieldDefMap?.get(f.name),
              fieldUriMap?.get(f.name),
            );
          }
          overrides.set(f.name, { val: f.val, span: f.span });
        }
        const finalFields: Array<{ readonly name: string; readonly val: CoreTerm }> = [];
        for (const bf of baseFields) {
          const ov = overrides.get(bf.name);
          if (ov) {
            finalFields.push({ name: bf.name, val: check(ctx, ov.val, bf.ty) });
          } else {
            finalFields.push({
              name: bf.name,
              val: { tag: "Field", target: base.term, field: bf.name },
            });
          }
        }
        return {
          term: { tag: "RecordLit", fields: finalFields },
          ty: base.ty,
        };
      }

      const inferredFields = expr.fields.map((f) => ({
        name: f.name,
        res: infer(ctx, f.val),
        span: f.span,
      }));

      if (
        inferredFields.length > 0 &&
        inferredFields.every((f) => f.res.ty.tag === "VSort" && f.res.ty.level > 0)
      ) {
        for (const f of inferredFields) {
          if (f.span) {
            const fv = evalCore(ctx.env, ctx.globals, f.res.term);
            recordHover(
              ctx,
              f.span,
              `\`\`\`owl\n(field) ${f.name}: ${prettyValue(ctx.env.length, fv, localNames(ctx))}\n\`\`\``,
              f.span,
            );
          }
        }
        return {
          term: {
            tag: "RecordType",
            fields: inferredFields.map((f) => ({ name: f.name, ty: f.res.term })),
          },
          ty: { tag: "VSort", level: 1 },
        };
      }

      const sig = recordSigKey(inferredFields.map((f) => f.name));
      const fieldDefMap = ctx.collector?.recordFieldSpans.get(sig);
      const fieldUriMap = ctx.collector?.fieldDefUris.get(sig);
      for (const f of inferredFields) {
        if (f.span) {
          recordHover(
            ctx,
            f.span,
            `\`\`\`owl\n(field) ${f.name}: ${prettyValue(ctx.env.length, f.res.ty, localNames(ctx))}\n\`\`\``,
            fieldDefMap?.get(f.name),
            fieldUriMap?.get(f.name),
          );
        }
      }

      return {
        term: {
          tag: "RecordLit",
          fields: inferredFields.map((f) => ({ name: f.name, val: f.res.term })),
        },
        ty: {
          tag: "VRecordType",
          fields: inferredFields.map((f) => ({ name: f.name, ty: f.res.ty })),
        },
      };
    }

    case "Field": {
      if (expr.target.tag === "Var") {
        const targetName = expr.target.name;
        const hasLocal = ctx.locals.some((b) => b.name === targetName && b.level >= 0);
        const g = !hasLocal ? ctx.globals.get(targetName) : undefined;
        if (g && g.tag === "Enum") {
          recordHover(
            ctx,
            expr.target.span,
            `\`\`\`owl\nenum ${g.name} { ${g.variants.map((v) => v.name).join(", ")} }\n\`\`\``,
            ctx.collector?.defSpans.get(g.name),
            ctx.collector?.defUris.get(g.name),
          );
          if (ctx.collector && expr.field === ctx.collector.completionToken) {
            ctx.collector.completionHit = {
              targetType: { tag: "VEnumType", enumName: g.name },
              depth: ctx.env.length,
              names: localNames(ctx),
            };
            ctx.collector.scopeAtCompletion = captureScopeSymbols(ctx);
            return {
              term: { tag: "EnumVal", enumName: g.name, variant: g.variants[0]?.name ?? "", fields: [] },
              ty: { tag: "VEnumType", enumName: g.name },
            };
          }
          const variant = g.variants.find((v) => v.name === expr.field);
          if (!variant) {
            throw new OwlError(
              "Type",
              `Enum '${g.name}' has no variant '${expr.field}'`,
              ctx.source,
              expr.span,
            );
          }
          const vDefSpan = ctx.collector?.enumVariantSpans.get(g.name)?.get(variant.name);
          const vDefUri = ctx.collector?.enumVariantDefUris.get(g.name)?.get(variant.name);
          if (variant.fields.length === 0) {
            recordHover(
              ctx,
              expr.span,
              `\`\`\`owl\n${g.name}.${variant.name}: ${g.name}\n\`\`\``,
              vDefSpan,
              vDefUri,
            );
            return {
              term: { tag: "EnumVal", enumName: g.name, variant: variant.name, fields: [] },
              ty: { tag: "VEnumType", enumName: g.name },
            };
          }
          const n = variant.fields.length;
          let ctorTerm: CoreTerm = {
            tag: "EnumVal",
            enumName: g.name,
            variant: variant.name,
            fields: variant.fields.map((f, idx) => ({
              name: f.name,
              val: { tag: "Var", index: n - 1 - idx, debugName: f.name },
            })),
          };
          let ctorTy: CoreTerm = { tag: "EnumType", enumName: g.name };
          for (let i = n - 1; i >= 0; i--) {
            const f = variant.fields[i]!;
            ctorTerm = { tag: "Lam", name: f.name, domain: f.ty, body: ctorTerm };
            ctorTy = { tag: "Pi", name: f.name, domain: f.ty, codomain: ctorTy };
          }
          const ctorTyVal = evalCore([], ctx.globals, ctorTy);
          recordHover(
            ctx,
            expr.span,
            `\`\`\`owl\n${g.name}.${variant.name}: ${prettyValue(0, ctorTyVal, [])}\n\`\`\``,
            vDefSpan,
            vDefUri,
          );
          return {
            term: ctorTerm,
            ty: ctorTyVal,
          };
        }

        const mod = !hasLocal && !g ? ctx.modules.get(expr.target.name) : undefined;
        if (mod) {
          recordHover(
            ctx,
            expr.target.span,
            `\`\`\`owl\nmodule ${expr.target.name}\n\`\`\``,
            mod.uri ? { line: 1, col: 1, offset: 0, length: 0 } : undefined,
            mod.uri,
          );
          if (ctx.collector && expr.field === ctx.collector.completionToken) {
            ctx.collector.moduleCompletionHit = { moduleName: expr.target.name, mod };
            ctx.collector.scopeAtCompletion = captureScopeSymbols(ctx);
            return {
              term: { tag: "Lit", lit: { tag: "Unit" } },
              ty: { tag: "VPrimType", kind: "Unit" },
            };
          }
          const entry = !expr.field.includes("::")
            ? mod.checked.globals.get(expr.field)
            : undefined;
          if (!entry || !mod.checked.declOrder.includes(expr.field)) {
            throw new OwlError(
              "Type",
              `Module '${expr.target.name}' has no exported declaration '${expr.field}'`,
              ctx.source,
              expr.span,
            );
          }
          const memberDefSpan = mod.defSpans?.get(expr.field);
          const memberDefUri = mod.defUris?.get(expr.field) ?? mod.uri;
          const qKey = `${expr.target.name}::${expr.field}`;
          if (entry.tag === "Enum") {
            recordHover(
              ctx,
              expr.span,
              `\`\`\`owl\nenum ${entry.name} { ${entry.variants.map((v) => v.name).join(", ")} }\n\`\`\``,
              memberDefSpan,
              memberDefUri,
            );
            return {
              term: { tag: "EnumType", enumName: entry.name },
              ty: { tag: "VSort", level: 1 },
            };
          }
          if (entry.tag === "TypeAlias") {
            recordHover(
              ctx,
              expr.span,
              `\`\`\`owl\ntype ${expr.field} = ${prettyValue(0, entry.value, [])}\n\`\`\``,
              memberDefSpan,
              memberDefUri,
            );
            return {
              term: { tag: "Global", name: qKey },
              ty: entry.ty,
            };
          }
          if (entry.tag === "Fn") {
            const fnTy = evalCore([], entry.moduleGlobals ?? mod.checked.globals, entry.fullType);
            recordHover(
              ctx,
              expr.span,
              `\`\`\`owl\nfn ${expr.field}: ${prettyValue(0, fnTy, [])}\n\`\`\``,
              memberDefSpan,
              memberDefUri,
            );
            return {
              term: { tag: "Global", name: qKey },
              ty: fnTy,
            };
          }
          const lawTy = evalCore([], entry.moduleGlobals ?? mod.checked.globals, entry.fullType);
          recordHover(
            ctx,
            expr.span,
            `\`\`\`owl\nlaw ${expr.field}: ${prettyValue(0, lawTy, [])}\n\`\`\``,
            memberDefSpan,
            memberDefUri,
          );
          return {
            term: { tag: "Global", name: qKey },
            ty: lawTy,
          };
        }
      }

      const targetRes = infer(ctx, expr.target);
      if (ctx.collector && expr.field === ctx.collector.completionToken) {
        ctx.collector.completionHit = {
          targetType: targetRes.ty,
          depth: ctx.env.length,
          names: localNames(ctx),
        };
        ctx.collector.scopeAtCompletion = captureScopeSymbols(ctx);
        return {
          term: { tag: "Lit", lit: { tag: "Unit" } },
          ty: { tag: "VPrimType", kind: "Unit" },
        };
      }
      const fields = unwrapRecordType(ctx, targetRes.ty, expr.target.span);
      const f = fields.find((item) => item.name === expr.field);
      if (!f) {
        throw new OwlError(
          "Type",
          `Record has no field '${expr.field}'`,
          ctx.source,
          expr.span,
        );
      }
      const fieldSig = recordSigKey(fields.map((item) => item.name));
      const fieldDefMap = ctx.collector?.recordFieldSpans.get(fieldSig);
      const fieldUriMap = ctx.collector?.fieldDefUris.get(fieldSig);
      recordHover(
        ctx,
        expr.span,
        `\`\`\`owl\n(field) ${expr.field}: ${prettyValue(ctx.env.length, f.ty, localNames(ctx))}\n\`\`\``,
        fieldDefMap?.get(expr.field),
        fieldUriMap?.get(expr.field),
      );
      return {
        term: { tag: "Field", target: targetRes.term, field: expr.field },
        ty: f.ty,
      };
    }

    case "Match":
      return checkMatch(ctx, expr, null);

    case "UnaryOp": {
      if (expr.op === "!") {
        const inner = check(ctx, expr.expr, { tag: "VPrimType", kind: "Bool" });
        return {
          term: { tag: "Unary", op: "!", expr: inner },
          ty: { tag: "VPrimType", kind: "Bool" },
        };
      }
      if (expr.expr.tag === "IntToken" && !expr.expr.explicitNat) {
        return {
          term: { tag: "Lit", lit: { tag: "Int", value: -expr.expr.value } },
          ty: { tag: "VPrimType", kind: "Int" },
        };
      }
      const inner = check(ctx, expr.expr, { tag: "VPrimType", kind: "Int" });
      return {
        term: { tag: "Unary", op: "-", expr: inner },
        ty: { tag: "VPrimType", kind: "Int" },
      };
    }

    case "BinOp": {
      const { op } = expr;
      if (op === "+" || op === "-" || op === "*") {
        if (op === "+") {
          const lInf = infer(ctx, expr.left);
          if (lInf.ty.tag === "VPrimType" && lInf.ty.kind === "String") {
            const rCore = check(ctx, expr.right, lInf.ty);
            return {
              term: { tag: "Bin", op: "+", domainKind: "String", left: lInf.term, right: rCore },
              ty: lInf.ty,
            };
          }
        }
        const num = inferNumericBin(ctx, expr.left, expr.right, expr.span);
        return {
          term: {
            tag: "Bin",
            op,
            domainKind: num.domainKind,
            left: num.left,
            right: num.right,
          },
          ty: num.domainTy,
        };
      }

      if (op === "<=" || op === "<" || op === ">=" || op === ">") {
        const num = inferNumericBin(ctx, expr.left, expr.right, expr.span);
        return {
          term: {
            tag: "Bin",
            op,
            domainKind: num.domainKind,
            left: num.left,
            right: num.right,
          },
          ty: { tag: "VPrimType", kind: "Bool" },
        };
      }

      if (op === "&&" || op === "||") {
        const boolTy: VType = { tag: "VPrimType", kind: "Bool" };
        const lCore = check(ctx, expr.left, boolTy);
        const rCore = check(ctx, expr.right, boolTy);
        return {
          term: { tag: "Bin", op, domainKind: "Bool", left: lCore, right: rCore },
          ty: boolTy,
        };
      }

      if (op === "==" || op === "!=") {
        const leftIsPlain = expr.left.tag === "IntToken" && !expr.left.explicitNat;
        const rightIsPlain = expr.right.tag === "IntToken" && !expr.right.explicitNat;
        let lCore: CoreTerm;
        let rCore: CoreTerm;
        let eqTy: VType;
        if (leftIsPlain && !rightIsPlain) {
          const rInf = infer(ctx, expr.right);
          eqTy = rInf.ty;
          rCore = rInf.term;
          lCore = check(ctx, expr.left, eqTy);
        } else {
          const lInf = infer(ctx, expr.left);
          eqTy = lInf.ty;
          lCore = lInf.term;
          rCore = check(ctx, expr.right, eqTy);
        }
        const dk: DomainKind = eqTy.tag === "VPrimType" ? eqTy.kind : "Gen";
        return {
          term: { tag: "Bin", op, domainKind: dk, left: lCore, right: rCore },
          ty: { tag: "VPrimType", kind: "Bool" },
        };
      }

      throw new OwlError("Type", `Unsupported operator '${op}'`, ctx.source, expr.span);
    }

    case "EqType": {
      let tyCore: CoreTerm;
      let tyVal: VType;
      let lCore: CoreTerm;
      let rCore: CoreTerm;
      if (expr.ty !== null) {
        const tyInfo = checkIsType(ctx, expr.ty);
        tyCore = tyInfo.term;
        tyVal = tyInfo.value;
        lCore = check(ctx, expr.left, tyVal);
        rCore = check(ctx, expr.right, tyVal);
      } else {
        const leftIsPlain = expr.left.tag === "IntToken" && !expr.left.explicitNat;
        const rightIsPlain = expr.right.tag === "IntToken" && !expr.right.explicitNat;
        if (leftIsPlain && !rightIsPlain) {
          const rInf = infer(ctx, expr.right);
          tyVal = rInf.ty;
          tyCore = quote(ctx.env.length, tyVal);
          rCore = rInf.term;
          lCore = check(ctx, expr.left, tyVal);
        } else {
          const lInf = infer(ctx, expr.left);
          tyVal = lInf.ty;
          tyCore = quote(ctx.env.length, tyVal);
          lCore = lInf.term;
          rCore = check(ctx, expr.right, tyVal);
        }
      }
      return {
        term: { tag: "EqType", ty: tyCore, left: lCore, right: rCore },
        ty: { tag: "VSort", level: 0 },
      };
    }

    case "Refl":
    case "Linear":
    case "Sym":
    case "Trans":
    case "Rewrite":
    case "Absurd":
      throw new OwlError(
        "Proof",
        `Cannot infer type of proof term '${expr.tag}' without an expected goal type`,
        ctx.source,
        expr.span,
      );
  }
}

function checkParamsHeader(
  ctx: CheckCtx,
  params: ReadonlyArray<SurfaceParam>,
  retTypeExpr: SurfaceExpr,
): {
  readonly innerCtx: CheckCtx;
  readonly paramDefs: ReadonlyArray<{ readonly name: string; readonly ty: CoreTerm; readonly isProp: boolean }>;
  readonly retTypeCore: CoreTerm;
  readonly retTypeVal: VType;
  readonly retSortLevel: number;
  readonly fullTypeCore: CoreTerm;
} {
  let curCtx = ctx;
  const paramDefs: Array<{ readonly name: string; readonly ty: CoreTerm; readonly isProp: boolean }> = [];
  for (const p of params) {
    const tyInfo = checkIsType(curCtx, p.ty);
    const isProp = tyInfo.sortLevel === 0;
    paramDefs.push({ name: p.name, ty: tyInfo.term, isProp });
    if (p.span) {
      recordHover(
        curCtx,
        p.span,
        `\`\`\`owl\n(param) ${p.name}: ${formatTypeCode(curCtx, tyInfo.value)}\n\`\`\``,
        p.span,
      );
    }
    curCtx = pushLocal(curCtx, p.name, tyInfo.value, isProp, p.span);
  }

  const retInfo = checkIsType(curCtx, retTypeExpr);
  let fullTypeCore = retInfo.term;
  for (let i = paramDefs.length - 1; i >= 0; i--) {
    const pd = paramDefs[i]!;
    fullTypeCore = { tag: "Pi", name: pd.name, domain: pd.ty, codomain: fullTypeCore };
  }

  return {
    innerCtx: curCtx,
    paramDefs,
    retTypeCore: retInfo.term,
    retTypeVal: retInfo.value,
    retSortLevel: retInfo.sortLevel,
    fullTypeCore,
  };
}

function wrapLambdas(
  paramDefs: ReadonlyArray<{ readonly name: string; readonly ty: CoreTerm; readonly isProp: boolean }>,
  bodyCore: CoreTerm,
): CoreTerm {
  let fullBodyCore = bodyCore;
  for (let i = paramDefs.length - 1; i >= 0; i--) {
    const pd = paramDefs[i]!;
    fullBodyCore = { tag: "Lam", name: pd.name, domain: pd.ty, body: fullBodyCore };
  }
  return fullBodyCore;
}

function bindImportedItems(
  ctx: CheckCtx,
  mod: ImportedModuleInfo,
  items: ReadonlyArray<{
    readonly imported: string;
    readonly importedSpan: Span;
    readonly local: string;
    readonly localSpan: Span;
  }>,
  moduleLabel: string,
): void {
  const { collector, source } = ctx;
  for (const item of items) {
    const entry = !item.imported.includes("::")
      ? mod.checked.globals.get(item.imported)
      : undefined;
    if (!entry || !mod.checked.declOrder.includes(item.imported)) {
      throw new OwlError(
        "Type",
        `Module '${moduleLabel}' has no exported declaration '${item.imported}'`,
        source,
        item.importedSpan,
      );
    }
    if (ctx.globals.has(item.local)) {
      throw new OwlError(
        "Type",
        `Duplicate top-level declaration '${item.local}'`,
        source,
        item.localSpan,
      );
    }

    ctx.globals.set(item.local, entry);
    if (entry.tag === "Enum") {
      ctx.enumDefs.set(entry.name, entry);
    }

    const remoteDefSpan = mod.defSpans?.get(item.imported);
    const remoteDefUri = mod.defUris?.get(item.imported) ?? mod.uri;
    const localDefSpan = remoteDefSpan ?? item.localSpan;

    if (collector) {
      if (remoteDefSpan) {
        collector.defSpans.set(item.local, remoteDefSpan);
      } else {
        collector.defSpans.set(item.local, item.localSpan);
      }
      if (remoteDefUri) {
        collector.defUris.set(item.local, remoteDefUri);
      }

      if (entry.tag === "TypeAlias" && entry.value.tag === "VRecordType") {
        const sig = recordSigKey(entry.value.fields.map((f) => f.name));
        const fieldSpans = mod.recordFieldSpans?.get(sig);
        if (fieldSpans && !collector.recordFieldSpans.has(sig)) {
          collector.recordFieldSpans.set(sig, new Map(fieldSpans));
        }
        const fieldUris = mod.fieldDefUris?.get(sig);
        if (fieldUris && !collector.fieldDefUris.has(sig)) {
          collector.fieldDefUris.set(sig, new Map(fieldUris));
        } else if (remoteDefUri && fieldSpans && !collector.fieldDefUris.has(sig)) {
          const uriMap = new Map<string, string>();
          for (const k of fieldSpans.keys()) {
            uriMap.set(k, remoteDefUri);
          }
          collector.fieldDefUris.set(sig, uriMap);
        }
      }

      if (entry.tag === "Enum") {
        const vSpans = mod.enumVariantSpans?.get(entry.name);
        if (vSpans && !collector.enumVariantSpans.has(entry.name)) {
          collector.enumVariantSpans.set(entry.name, new Map(vSpans));
        }
        const vUris = mod.enumVariantDefUris?.get(entry.name);
        if (vUris && !collector.enumVariantDefUris.has(entry.name)) {
          collector.enumVariantDefUris.set(entry.name, new Map(vUris));
        } else if (remoteDefUri && vSpans && !collector.enumVariantDefUris.has(entry.name)) {
          const uriMap = new Map<string, string>();
          for (const k of vSpans.keys()) {
            uriMap.set(k, remoteDefUri);
          }
          collector.enumVariantDefUris.set(entry.name, uriMap);
        }
      }
    }

    const evalGlobals =
      entry.tag === "Fn" || entry.tag === "Law"
        ? (entry.moduleGlobals ?? mod.checked.globals)
        : mod.checked.globals;
    let hoverMd = `\`\`\`owl\n${item.imported}\n\`\`\``;
    if (entry.tag === "TypeAlias") {
      hoverMd = `\`\`\`owl\ntype ${item.imported} = ${prettyValue(0, entry.value, [])}\n\`\`\``;
    } else if (entry.tag === "Enum") {
      hoverMd = `\`\`\`owl\nenum ${entry.name} { ${entry.variants.map((v) => v.name).join(", ")} }\n\`\`\``;
    } else if (entry.tag === "Fn") {
      hoverMd = `\`\`\`owl\nfn ${item.imported}: ${prettyValue(0, evalCore([], evalGlobals, entry.fullType), [])}\n\`\`\``;
    } else if (entry.tag === "Law") {
      hoverMd = `\`\`\`owl\nlaw ${item.imported}: ${prettyValue(0, evalCore([], evalGlobals, entry.fullType), [])}\n\`\`\``;
    }
    recordHover(ctx, item.importedSpan, hoverMd, localDefSpan, remoteDefUri);
    if (item.localSpan.offset !== item.importedSpan.offset) {
      recordHover(ctx, item.localSpan, hoverMd, localDefSpan, remoteDefUri);
    }
  }
}

export function checkProgram(
  decls: ReadonlyArray<SurfaceDecl>,
  source: string,
  collector?: AnalysisCollector,
  options?: CheckOptions,
): CheckedProgram {
  const modules = options?.modules ?? new Map<string, ImportedModuleInfo>();
  const ctx = emptyCtx(source, collector, modules);
  const declOrder: string[] = [];
  const laws: LawCheckResult[] = [];

  for (const [modName, mod] of modules) {
    for (const [eName, eVal] of mod.checked.enumDefs) {
      if (!ctx.enumDefs.has(eName)) {
        ctx.enumDefs.set(eName, eVal);
      }
    }
    if (collector && mod.recordFieldSpans) {
      for (const [sig, fieldMap] of mod.recordFieldSpans) {
        if (!collector.recordFieldSpans.has(sig)) {
          collector.recordFieldSpans.set(sig, new Map(fieldMap));
        }
        const uriMap = mod.fieldDefUris?.get(sig);
        if (uriMap && !collector.fieldDefUris.has(sig)) {
          collector.fieldDefUris.set(sig, new Map(uriMap));
        } else if (mod.uri && !collector.fieldDefUris.has(sig)) {
          const m = new Map<string, string>();
          for (const k of fieldMap.keys()) m.set(k, mod.uri);
          collector.fieldDefUris.set(sig, m);
        }
      }
    }
    if (collector && mod.enumVariantSpans) {
      for (const [eName, vMap] of mod.enumVariantSpans) {
        if (!collector.enumVariantSpans.has(eName)) {
          collector.enumVariantSpans.set(eName, new Map(vMap));
        }
        const uriMap = mod.enumVariantDefUris?.get(eName);
        if (uriMap && !collector.enumVariantDefUris.has(eName)) {
          collector.enumVariantDefUris.set(eName, new Map(uriMap));
        } else if (mod.uri && !collector.enumVariantDefUris.has(eName)) {
          const m = new Map<string, string>();
          for (const k of vMap.keys()) m.set(k, mod.uri);
          collector.enumVariantDefUris.set(eName, m);
        }
      }
    }
    for (const expName of mod.checked.declOrder) {
      const entry = mod.checked.globals.get(expName);
      if (!entry) continue;
      const qKey = `${modName}::${expName}`;
      ctx.globals.set(qKey, entry);
      if (collector) {
        const sp = mod.defSpans?.get(expName);
        if (sp) collector.defSpans.set(qKey, sp);
        const u = mod.defUris?.get(expName) ?? mod.uri;
        if (u) collector.defUris.set(qKey, u);
      }
    }
  }

  const registerDeclName = (name: string, span?: Span): void => {
    if (ctx.globals.has(name)) {
      throw new OwlError("Type", `Duplicate top-level declaration '${name}'`, source, span);
    }
    if (collector && span) {
      collector.defSpans.set(name, span);
    }
  };

  for (const decl of decls) {
    try {
      switch (decl.tag) {
        case "ImportDecl": {
          if (!options?.importResolver) {
            throw new OwlError(
              "Module",
              `'import ... from "${decl.specifier}"' requires a file-based .hoo module loader or 'use Mod.{ ... }' inside hoo(deps, ...)`,
              source,
              decl.specifierSpan,
            );
          }
          const mod = options.importResolver(decl.specifier, decl.specifierSpan);
          if (mod.uri) {
            recordHover(
              ctx,
              decl.specifierSpan,
              `\`\`\`owl\nmodule "${decl.specifier}"\n\`\`\``,
              { line: 1, col: 1, offset: 0, length: 0 },
              mod.uri,
            );
          }
          for (const [eName, eVal] of mod.checked.enumDefs) {
            if (!ctx.enumDefs.has(eName)) {
              ctx.enumDefs.set(eName, eVal);
            }
          }
          bindImportedItems(ctx, mod, decl.items, decl.specifier);
          break;
        }

        case "UseDecl": {
          const mod = modules.get(decl.moduleName);
          if (!mod) {
            throw new OwlError(
              "Module",
              `Unknown module dependency '${decl.moduleName}'. Pass it to hoo({ ${decl.moduleName} }, \`...\`)`,
              source,
              decl.moduleSpan,
            );
          }
          recordHover(
            ctx,
            decl.moduleSpan,
            `\`\`\`owl\nmodule ${decl.moduleName}\n\`\`\``,
            mod.uri ? { line: 1, col: 1, offset: 0, length: 0 } : undefined,
            mod.uri,
          );
          bindImportedItems(ctx, mod, decl.items, decl.moduleName);
          break;
        }

        case "TypeDecl": {
          registerDeclName(decl.name, decl.nameSpan ?? decl.span);
          let curCtx = ctx;
          const paramDefs: Array<{ readonly name: string; readonly ty: CoreTerm; readonly isProp: boolean }> = [];
          for (const p of decl.params) {
            const pInfo = checkIsType(curCtx, p.ty);
            const isProp = pInfo.sortLevel === 0;
            paramDefs.push({ name: p.name, ty: pInfo.term, isProp });
            curCtx = pushLocal(curCtx, p.name, pInfo.value, isProp, p.span);
          }
          const bodyInfo = checkIsType(curCtx, decl.body);
          if (collector && decl.body.tag === "RecordLit" && decl.body.spread === null) {
            const fieldMap = new Map<string, Span>();
            for (const f of decl.body.fields) {
              if (f.span) fieldMap.set(f.name, f.span);
            }
            collector.recordFieldSpans.set(
              recordSigKey(decl.body.fields.map((f) => f.name)),
              fieldMap,
            );
          }
          let fullTerm = bodyInfo.term;
          let fullTyCore: CoreTerm = { tag: "Sort", level: bodyInfo.sortLevel };
          for (let i = paramDefs.length - 1; i >= 0; i--) {
            const pd = paramDefs[i]!;
            fullTerm = { tag: "Lam", name: pd.name, domain: pd.ty, body: fullTerm };
            fullTyCore = { tag: "Pi", name: pd.name, domain: pd.ty, codomain: fullTyCore };
          }
          const value = evalCore([], ctx.globals, fullTerm);
          const ty = evalCore([], ctx.globals, fullTyCore);
          ctx.globals.set(decl.name, { tag: "TypeAlias", name: decl.name, value, ty });
          declOrder.push(decl.name);
          recordHover(
            ctx,
            decl.nameSpan,
            `\`\`\`owl\ntype ${decl.name} = ${prettyValue(0, value, [])}\n\`\`\``,
            decl.nameSpan,
          );
          break;
        }

        case "EnumDecl": {
          registerDeclName(decl.name, decl.nameSpan ?? decl.span);
          const seenVariants = new Set<string>();
          const variants: GlobalEnumVariant[] = [];
          const variantSpanMap = new Map<string, Span>();
          for (const v of decl.variants) {
            if (seenVariants.has(v.name)) {
              throw new OwlError(
                "Type",
                `Duplicate variant '${v.name}' in enum '${decl.name}'`,
                source,
                v.span,
              );
            }
            seenVariants.add(v.name);
            if (v.nameSpan) {
              variantSpanMap.set(v.name, v.nameSpan);
            }
            const fields: Array<{ readonly name: string; readonly ty: CoreTerm }> = [];
            const seenFields = new Set<string>();
            for (const f of v.fields) {
              if (seenFields.has(f.name)) {
                throw new OwlError(
                  "Type",
                  `Duplicate field '${f.name}' in variant '${decl.name}.${v.name}'`,
                  source,
                  f.span,
                );
              }
              seenFields.add(f.name);
              const fTy = checkIsType(ctx, f.ty);
              fields.push({ name: f.name, ty: fTy.term });
            }
            variants.push({ name: v.name, fields });
            if (v.nameSpan) {
              const fieldsStr = fields
                .map((f) => `${f.name}: ${prettyValue(0, evalCore([], ctx.globals, f.ty), [])}`)
                .join(", ");
              const sig = fields.length === 0 ? v.name : `${v.name}(${fieldsStr})`;
              recordHover(
                ctx,
                v.nameSpan,
                `\`\`\`owl\n(variant) ${decl.name}.${sig}\n\`\`\``,
                v.nameSpan,
              );
            }
          }
          if (collector) {
            collector.enumVariantSpans.set(decl.name, variantSpanMap);
          }
          const enumDef: GlobalEnumDef = { tag: "Enum", name: decl.name, variants };
          ctx.globals.set(decl.name, enumDef);
          ctx.enumDefs.set(decl.name, enumDef);
          declOrder.push(decl.name);
          recordHover(
            ctx,
            decl.nameSpan,
            `\`\`\`owl\nenum ${decl.name} { ${variants.map((v) => v.name).join(", ")} }\n\`\`\``,
            decl.nameSpan,
          );
          break;
        }

        case "FnDecl": {
          registerDeclName(decl.name, decl.nameSpan ?? decl.span);
          const header = checkParamsHeader(ctx, decl.params, decl.retType);
          const fnTyVal = evalCore([], ctx.globals, header.fullTypeCore);
          recordHover(
            ctx,
            decl.nameSpan,
            `\`\`\`owl\nfn ${decl.name}: ${prettyValue(0, fnTyVal, [])}\n\`\`\``,
            decl.nameSpan,
          );

          const snapshotGlobals = new Map(ctx.globals);

          // Register signature placeholder first if collector is active so even a buggy body
          // doesn't break downstream law references during live editing!
          if (collector) {
            const placeholderBody = wrapLambdas(header.paramDefs, { tag: "Proof", kind: "Linear" });
            ctx.globals.set(decl.name, {
              tag: "Fn",
              name: decl.name,
              params: header.paramDefs,
              retType: header.retTypeCore,
              fullType: header.fullTypeCore,
              body: placeholderBody,
              value: evalCore([], snapshotGlobals, placeholderBody),
              moduleGlobals: snapshotGlobals,
            });
            declOrder.push(decl.name);
          }

          const bodyCore = check(header.innerCtx, decl.body, header.retTypeVal);
          const fullBodyCore = wrapLambdas(header.paramDefs, bodyCore);
          const value = evalCore([], snapshotGlobals, fullBodyCore);
          const fnDef: GlobalFnDef = {
            tag: "Fn",
            name: decl.name,
            params: header.paramDefs,
            retType: header.retTypeCore,
            fullType: header.fullTypeCore,
            body: fullBodyCore,
            value,
            moduleGlobals: snapshotGlobals,
          };
          ctx.globals.set(decl.name, fnDef);
          if (!collector) {
            declOrder.push(decl.name);
          }
          break;
        }

        case "LawDecl": {
          registerDeclName(decl.name, decl.nameSpan ?? decl.span);
          const header = checkParamsHeader(ctx, decl.params, decl.goal);
          if (header.retSortLevel !== 0) {
            throw new OwlError(
              "Proof",
              `Law '${decl.name}' goal must be a Prop (Sort 0), got Type(${header.retSortLevel - 1})`,
              source,
              decl.goal.span,
            );
          }
          const goalDisplay = formatTypeCode(header.innerCtx, header.retTypeVal);
          const lawGlobals = new Map(ctx.globals);
          const lawEntry: GlobalEntry = {
            tag: "Law",
            name: decl.name,
            params: header.paramDefs,
            goal: header.retTypeCore,
            fullType: header.fullTypeCore,
            moduleGlobals: lawGlobals,
          };
          try {
            check(header.innerCtx, decl.proof, header.retTypeVal);
            laws.push({ name: decl.name, goal: header.retTypeCore });
            ctx.globals.set(decl.name, lawEntry);
            declOrder.push(decl.name);
            recordHover(
              ctx,
              decl.nameSpan,
              `✅ **Verified Law** \`${decl.name}\`\n\`\`\`owl\n${goalDisplay}\n\`\`\``,
              decl.nameSpan,
            );
          } catch (proofErr) {
            if (collector && proofErr instanceof OwlError) {
              ctx.globals.set(decl.name, lawEntry);
              declOrder.push(decl.name);
              recordHover(
                ctx,
                decl.nameSpan,
                `❌ **Proof Failed** \`${decl.name}\`\n\`\`\`owl\n${goalDisplay}\n\`\`\``,
                decl.nameSpan,
              );
              collector.diagnostics.push({
                phase: proofErr.phase,
                message: proofErr.rawMessage,
                span: proofErr.span ?? decl.nameSpan ?? decl.span,
              });
            } else {
              throw proofErr;
            }
          }
          break;
        }
      }
    } catch (err) {
      if (collector && err instanceof OwlError) {
        collector.diagnostics.push({
          phase: err.phase,
          message: err.rawMessage,
          span: err.span ?? decl.span,
        });
      } else {
        throw err;
      }
    }
  }

  return { globals: ctx.globals, enumDefs: ctx.enumDefs, declOrder, laws };
}
