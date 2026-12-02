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
  areDefinitelyDisjoint,
  conv,
  dummyInstantiateRecordFields,
  evalBin,
  evalCore,
  extractNatPred,
  instantiateRecordFields,
  makeNeutralVar,
  prettyValue,
  quote,
  type GlobalEnumDef,
  type GlobalEnumVariant,
  type GlobalEntry,
  type GlobalEnv,
  type GlobalFnDef,
  type GlobalFnParam,
  type GlobalLawDef,
  type Neutral,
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
  readonly rootParamIndex?: number;
  readonly subtermOfParam?: number;
}

export interface RecCheckState {
  readonly declName: string;
  readonly totalParams: number;
  recParamIndex: number | undefined;
  sawRecursiveCall: boolean;
}

export interface CheckCtx {
  readonly globals: Map<string, GlobalEntry>;
  readonly enumDefs: Map<string, GlobalEnumDef>;
  readonly modules: ReadonlyMap<string, ImportedModuleInfo>;
  readonly locals: ReadonlyArray<LocalBinding>;
  readonly env: ReadonlyArray<Value>;
  readonly source: string;
  readonly collector?: AnalysisCollector;
  readonly recCheck?: RecCheckState;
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
  provenance?: { readonly rootParamIndex?: number; readonly subtermOfParam?: number },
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
      {
        name,
        ty,
        tyCore,
        isProp,
        level,
        ...(defSpan !== undefined ? { defSpan } : {}),
        ...(provenance?.rootParamIndex !== undefined ? { rootParamIndex: provenance.rootParamIndex } : {}),
        ...(provenance?.subtermOfParam !== undefined ? { subtermOfParam: provenance.subtermOfParam } : {}),
      },
    ],
    env: [...ctx.env, fresh],
    source: ctx.source,
    ...(ctx.collector !== undefined ? { collector: ctx.collector } : {}),
    ...(ctx.recCheck !== undefined ? { recCheck: ctx.recCheck } : {}),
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
      return 1;
    case "VEnumType": {
      const gEnum = ctx.globals.get(ty.enumName);
      const enumDef = gEnum?.tag === "Enum" ? gEnum : ctx.enumDefs.get(ty.enumName);
      return enumDef ? enumDef.sortLevel : 1;
    }
    case "VRecordType": {
      if (ty.fields.length === 0) return 1;
      const env = [...ty.env];
      let nextCtx = ctx;
      let maxSort = 0;
      let allProp = true;
      for (let i = 0; i < ty.fields.length; i++) {
        const f = ty.fields[i]!;
        const fVal = evalCore(env, ty.globals, f.ty);
        const fSort = typeOfType(nextCtx, fVal);
        if (fSort !== 0) {
          allProp = false;
        }
        if (fSort > maxSort) {
          maxSort = fSort;
        }
        const level = nextCtx.env.length;
        env.push(makeNeutralVar(level, f.name, fVal));
        nextCtx = pushLocal(nextCtx, f.name, fVal, fSort === 0);
      }
      return allProp ? 0 : maxSort;
    }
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
  targetVal?: Value,
  span?: Span,
): ReadonlyArray<{ readonly name: string; readonly ty: VType; readonly isProp: boolean }> {
  if (val.tag === "VRecordType") {
    return targetVal !== undefined
      ? instantiateRecordFields(val, targetVal)
      : dummyInstantiateRecordFields(val, ctx.env.length);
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
  if ((expr.tag === "RecordLit" && expr.spread === null) || expr.tag === "RecordType") {
    const rawFields =
      expr.tag === "RecordLit"
        ? expr.fields.map((f) => ({ name: f.name, tyExpr: f.val, span: f.span }))
        : expr.fields.map((f) => ({ name: f.name, tyExpr: f.ty, span: f.span }));
    const fields: Array<{ readonly name: string; readonly ty: CoreTerm; readonly isProp?: boolean }> = [];
    const seen = new Set<string>();
    let curCtx = ctx;
    let maxSort = 0;
    let allProp = rawFields.length > 0;
    for (const f of rawFields) {
      if (seen.has(f.name)) {
        throw new OwlError("Type", `Duplicate field '${f.name}' in record type`, ctx.source, f.span);
      }
      seen.add(f.name);
      const res = checkIsType(curCtx, f.tyExpr);
      const fieldIsProp = res.sortLevel === 0;
      if (!fieldIsProp) {
        allProp = false;
      }
      if (res.sortLevel > maxSort) {
        maxSort = res.sortLevel;
      }
      fields.push({ name: f.name, ty: res.term, ...(fieldIsProp ? { isProp: true } : {}) });
      if (f.span) {
        recordHover(
          curCtx,
          f.span,
          `\`\`\`owl\n(field) ${f.name}: ${prettyValue(curCtx.env.length, res.value, localNames(curCtx))}\n\`\`\``,
          f.span,
        );
      }
      curCtx = pushLocal(curCtx, f.name, res.value, fieldIsProp, f.span);
    }
    const term: CoreTerm = { tag: "RecordType", fields };
    const value = evalCore(ctx.env, ctx.globals, term);
    const sortLevel = rawFields.length === 0 ? 1 : allProp ? 0 : maxSort;
    return { term, value, sortLevel };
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
    (left.tag === "VNat" && left.value === 0n && extractNatPred(right) !== null) ||
    (right.tag === "VNat" && right.value === 0n && extractNatPred(left) !== null)
  ) {
    return "0n === Succ(...)";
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
      return target;
    case "EnumType":
      return target.typeArgs
        ? {
            tag: "EnumType",
            enumName: target.enumName,
            typeArgs: target.typeArgs.map((a) => replaceQuotedTerm(a, from, to)),
          }
        : target;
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
        ...(target.typeArgs
          ? { typeArgs: target.typeArgs.map((a) => replaceQuotedTerm(a, from, to)) }
          : {}),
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
    } else if (b.level >= 0 && b.ty.tag === "VRecordType" && b.level < ctx.env.length) {
      const targetVal = ctx.env[b.level]!;
      for (const f of instantiateRecordFields(b.ty, targetVal)) {
        if (f.isProp) {
          hyps.push(f.ty);
        }
      }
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
      ...(ctx.recCheck !== undefined ? { recCheck: ctx.recCheck } : {}),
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

  if (expr.tag === "RecordLit" && expected.tag === "VRecordType") {
    const prevVals: Value[] = [];
    const expectedFieldNames = new Set(expected.fields.map((f) => f.name));
    const overrideMap = new Map<string, { readonly val: SurfaceExpr; readonly span?: Span }>();
    for (const f of expr.fields) {
      if (!expectedFieldNames.has(f.name)) {
        throw new OwlError(
          "Type",
          expr.spread !== null
            ? `Unknown field '${f.name}' in record spread`
            : `Unexpected field '${f.name}' in record literal`,
          ctx.source,
          f.span,
        );
      }
      if (overrideMap.has(f.name)) {
        throw new OwlError("Type", `Duplicate field '${f.name}' in record literal`, ctx.source, f.span);
      }
      overrideMap.set(f.name, { val: f.val, span: f.span });
    }

    let baseTerm: CoreTerm | null = null;
    let baseFields: ReadonlyArray<{ readonly name: string; readonly ty: VType; readonly isProp: boolean }> = [];
    if (expr.spread !== null) {
      const base = infer(ctx, expr.spread);
      const baseVal = evalCore(ctx.env, ctx.globals, base.term);
      baseFields = unwrapRecordType(ctx, base.ty, baseVal, expr.spread.span);
      baseTerm = base.term;
    } else if (overrideMap.size !== expected.fields.length) {
      const missing = expected.fields.filter((f) => !overrideMap.has(f.name)).map((f) => `'${f.name}'`);
      throw new OwlError(
        "Type",
        `Missing field(s) ${missing.join(", ")} in record literal`,
        ctx.source,
        expr.span,
      );
    }

    const sig = recordSigKey(expected.fields.map((f) => f.name));
    const fieldDefMap = ctx.collector?.recordFieldSpans.get(sig);
    const fieldUriMap = ctx.collector?.fieldDefUris.get(sig);
    const outFields: Array<{ readonly name: string; readonly val: CoreTerm; readonly erased?: boolean }> = [];

    for (let i = 0; i < expected.fields.length; i++) {
      const ef = expected.fields[i]!;
      const expFieldTy = evalCore([...expected.env, ...prevVals], expected.globals, ef.ty);
      const ov = overrideMap.get(ef.name);
      let fieldCore: CoreTerm;
      if (ov) {
        if (ov.span) {
          recordHover(
            ctx,
            ov.span,
            `\`\`\`owl\n(field) ${ef.name}: ${prettyValue(ctx.env.length, expFieldTy, localNames(ctx))}\n\`\`\``,
            fieldDefMap?.get(ef.name),
            fieldUriMap?.get(ef.name),
          );
        }
        fieldCore = check(ctx, ov.val, expFieldTy);
      } else {
        const bf = baseFields.find((item) => item.name === ef.name);
        if (!bf || baseTerm === null) {
          throw new OwlError("Type", `Missing field '${ef.name}' in record spread`, ctx.source, expr.span);
        }
        if (!conv(ctx.env.length, bf.ty, expFieldTy)) {
          throw new OwlError(
            "Type",
            `Type mismatch on field '${ef.name}':\n  Expected: ${prettyValue(ctx.env.length, expFieldTy, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, bf.ty, localNames(ctx))}`,
            ctx.source,
            expr.span,
          );
        }
        fieldCore = { tag: "Field", target: baseTerm, field: ef.name };
      }
      const fieldVal = evalCore(ctx.env, ctx.globals, fieldCore);
      prevVals.push(fieldVal);
      const isErased = Boolean(ef.isProp) || isPropType(ctx, expFieldTy) || expFieldTy.tag === "VSort";
      outFields.push({
        name: ef.name,
        val: fieldCore,
        ...(isErased ? { erased: true } : {}),
      });
    }

    return { tag: "RecordLit", fields: outFields };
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

  const spineElab = tryElaborateSpine(ctx, expr, expected);
  if (spineElab) {
    if (!conv(ctx.env.length, spineElab.ty, expected)) {
      throw new OwlError(
        "Type",
        `Type mismatch:\n  Expected: ${prettyValue(ctx.env.length, expected, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, spineElab.ty, localNames(ctx))}`,
        ctx.source,
        expr.span,
      );
    }
    return spineElab.term;
  }

  const inferred = infer(ctx, expr);
  if (
    expected.tag === "VSort" &&
    expected.level === 0 &&
    inferred.ty.tag === "VPrimType" &&
    inferred.ty.kind === "Bool"
  ) {
    return {
      tag: "EqType",
      ty: { tag: "PrimType", kind: "Bool" },
      left: inferred.term,
      right: { tag: "Lit", lit: { tag: "Bool", value: true } },
    };
  }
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
  const nextCtx: CheckCtx = {
    globals: ctx.globals,
    enumDefs: ctx.enumDefs,
    modules: ctx.modules,
    locals: newLocals,
    env: newEnv,
    source: ctx.source,
    ...(ctx.collector !== undefined ? { collector: ctx.collector } : {}),
    ...(ctx.recCheck !== undefined ? { recCheck: ctx.recCheck } : {}),
  };
  return nextCtx;
}

function findLocalBinding(ctx: CheckCtx, name: string): LocalBinding | undefined {
  for (let i = ctx.locals.length - 1; i >= 0; i--) {
    const b = ctx.locals[i]!;
    if (b.name === name && b.level >= 0) {
      return b;
    }
  }
  return undefined;
}

function mentionsInductive(enumName: string, term: CoreTerm): boolean {
  switch (term.tag) {
    case "Var":
    case "Sort":
    case "PrimType":
    case "Lit":
    case "Refl":
    case "Proof":
      return false;
    case "Global":
      return term.name === enumName;
    case "EnumType":
      return term.enumName === enumName || (term.typeArgs?.some((a) => mentionsInductive(enumName, a)) ?? false);
    case "Pi":
      return mentionsInductive(enumName, term.domain) || mentionsInductive(enumName, term.codomain);
    case "Lam":
      return mentionsInductive(enumName, term.domain) || mentionsInductive(enumName, term.body);
    case "App":
      return mentionsInductive(enumName, term.fn) || mentionsInductive(enumName, term.arg);
    case "Let":
      return mentionsInductive(enumName, term.ty) || mentionsInductive(enumName, term.val) || mentionsInductive(enumName, term.body);
    case "If":
      return mentionsInductive(enumName, term.cond) || mentionsInductive(enumName, term.thenBranch) || mentionsInductive(enumName, term.elseBranch);
    case "RecordType":
      return term.fields.some((f) => mentionsInductive(enumName, f.ty));
    case "RecordLit":
      return term.fields.some((f) => mentionsInductive(enumName, f.val));
    case "Field":
      return mentionsInductive(enumName, term.target);
    case "EnumVal":
      return term.enumName === enumName || (term.typeArgs?.some((a) => mentionsInductive(enumName, a)) ?? false) || term.fields.some((f) => mentionsInductive(enumName, f.val));
    case "Match":
      return (
        term.enumName === enumName ||
        (term.typeArgs?.some((a) => mentionsInductive(enumName, a)) ?? false) ||
        mentionsInductive(enumName, term.scrutinee) ||
        term.cases.some((c) => mentionsInductive(enumName, c.body))
      );
    case "Unary":
      return mentionsInductive(enumName, term.expr);
    case "Bin":
      return mentionsInductive(enumName, term.left) || mentionsInductive(enumName, term.right);
    case "EqType":
      return mentionsInductive(enumName, term.ty) || mentionsInductive(enumName, term.left) || mentionsInductive(enumName, term.right);
  }
}

function checkStrictlyPositive(
  enumName: string,
  paramCount: number,
  indexCount: number,
  term: CoreTerm,
  binderDepth: number,
  source: string,
  span?: Span,
): void {
  switch (term.tag) {
    case "EnumType":
      if (term.enumName === enumName) {
        const args = term.typeArgs ?? [];
        const expectedArity = paramCount + indexCount;
        if (args.length !== expectedArity) {
          throw new OwlError(
            "Type",
            `Inductive type '${enumName}' expects ${expectedArity} type argument(s) in constructor field, got ${args.length}`,
            source,
            span,
          );
        }
        for (let i = 0; i < paramCount; i++) {
          const arg = args[i]!;
          const expectedIndex = binderDepth + (paramCount - 1 - i);
          if (arg.tag !== "Var" || arg.index !== expectedIndex) {
            throw new OwlError(
              "Type",
              `Non-uniform recursive occurrence of inductive parameter in '${enumName}' constructor field`,
              source,
              span,
            );
          }
        }
        for (let i = paramCount; i < expectedArity; i++) {
          if (mentionsInductive(enumName, args[i]!)) {
            throw new OwlError(
              "Type",
              `Inductive index argument in '${enumName}' cannot recursively reference '${enumName}'`,
              source,
              span,
            );
          }
        }
        return;
      }
      for (const a of term.typeArgs ?? []) {
        if (mentionsInductive(enumName, a)) {
          throw new OwlError(
            "Type",
            `Non-strictly-positive occurrence of '${enumName}' inside type argument of '${term.enumName}'`,
            source,
            span,
          );
        }
      }
      return;
    case "Global":
      if (term.name === enumName) {
        throw new OwlError(
          "Type",
          `Invalid unapplied occurrence of inductive type '${enumName}'`,
          source,
          span,
        );
      }
      return;
    case "Pi":
      if (mentionsInductive(enumName, term.domain)) {
        throw new OwlError(
          "Type",
          `Non-positive occurrence of inductive type '${enumName}' to the left of an arrow ('->')`,
          source,
          span,
        );
      }
      checkStrictlyPositive(enumName, paramCount, indexCount, term.codomain, binderDepth + 1, source, span);
      return;
    case "RecordType":
      for (let i = 0; i < term.fields.length; i++) {
        checkStrictlyPositive(enumName, paramCount, indexCount, term.fields[i]!.ty, binderDepth + i, source, span);
      }
      return;
    default:
      if (mentionsInductive(enumName, term)) {
        throw new OwlError(
          "Type",
          `Non-strictly-positive occurrence of inductive type '${enumName}' in constructor field`,
          source,
          span,
        );
      }
  }
}

function mentionsMetaVar(val: Value, metaLevels: ReadonlySet<number>): boolean {
  if (metaLevels.size === 0) return false;
  switch (val.tag) {
    case "VSort":
    case "VPrimType":
    case "VNat":
    case "VInt":
    case "VBool":
    case "VString":
    case "VUnit":
    case "VProof":
    case "VLam":
    case "VRecFn":
      return false;
    case "VPi": {
      if (mentionsMetaVar(val.domain, metaLevels)) return true;
      const dummy = makeNeutralVar(-1, "_", val.domain);
      return mentionsMetaVar(applyClosure(val.codomain, dummy), metaLevels);
    }
    case "VRecordType": {
      const inst = dummyInstantiateRecordFields(val, 0);
      return inst.some((f) => mentionsMetaVar(f.ty, metaLevels));
    }
    case "VRecord":
      return Array.from(val.fields.values()).some((v) => mentionsMetaVar(v, metaLevels));
    case "VEnumType":
      return val.typeArgs.some((a) => mentionsMetaVar(a, metaLevels));
    case "VEnumVal":
      return val.fields.some((f) => mentionsMetaVar(f.val, metaLevels));
    case "VEqType":
      return (
        mentionsMetaVar(val.ty, metaLevels) ||
        mentionsMetaVar(val.left, metaLevels) ||
        mentionsMetaVar(val.right, metaLevels)
      );
    case "VNeutral":
      return mentionsMetaNeutral(val.neu, metaLevels);
  }
}

function mentionsMetaNeutral(neu: Neutral, metaLevels: ReadonlySet<number>): boolean {
  switch (neu.tag) {
    case "NVar":
      return metaLevels.has(neu.level);
    case "NGlobal":
      return false;
    case "NApp":
      return mentionsMetaNeutral(neu.fn, metaLevels) || mentionsMetaVar(neu.arg, metaLevels);
    case "NField":
      return mentionsMetaNeutral(neu.target, metaLevels);
    case "NIf":
      return mentionsMetaNeutral(neu.cond, metaLevels);
    case "NMatch":
      return mentionsMetaNeutral(neu.scrutinee, metaLevels) || neu.typeArgs.some((a) => mentionsMetaVar(a, metaLevels));
    case "NUnary":
      return mentionsMetaNeutral(neu.expr, metaLevels);
    case "NBin":
      return mentionsMetaVar(neu.left, metaLevels) || mentionsMetaVar(neu.right, metaLevels);
  }
}

function mentionsLevelAtOrAbove(val: Value, minLevel: number): boolean {
  switch (val.tag) {
    case "VNeutral":
      return mentionsLevelNeutral(val.neu, minLevel);
    case "VEnumType":
      return val.typeArgs.some((a) => mentionsLevelAtOrAbove(a, minLevel));
    case "VRecordType": {
      const inst = dummyInstantiateRecordFields(val, -1000);
      return inst.some((f) => mentionsLevelAtOrAbove(f.ty, minLevel));
    }
    case "VPi": {
      if (mentionsLevelAtOrAbove(val.domain, minLevel)) return true;
      const dummy = makeNeutralVar(-1, "_", val.domain);
      return mentionsLevelAtOrAbove(applyClosure(val.codomain, dummy), minLevel);
    }
    case "VEqType":
      return (
        mentionsLevelAtOrAbove(val.ty, minLevel) ||
        mentionsLevelAtOrAbove(val.left, minLevel) ||
        mentionsLevelAtOrAbove(val.right, minLevel)
      );
    default:
      return false;
  }
}

function mentionsLevelNeutral(neu: Neutral, minLevel: number): boolean {
  switch (neu.tag) {
    case "NVar":
      return neu.level >= minLevel;
    case "NApp":
      return mentionsLevelNeutral(neu.fn, minLevel) || mentionsLevelAtOrAbove(neu.arg, minLevel);
    case "NField":
      return mentionsLevelNeutral(neu.target, minLevel);
    case "NBin":
      return mentionsLevelAtOrAbove(neu.left, minLevel) || mentionsLevelAtOrAbove(neu.right, minLevel);
    default:
      return false;
  }
}

function unifyPattern(
  metaLevels: ReadonlySet<number>,
  solved: Map<number, Value>,
  pattern: Value,
  actual: Value,
  depth: number,
  minForbiddenLevel: number,
): void {
  if (pattern.tag === "VNeutral" && pattern.neu.tag === "NVar" && metaLevels.has(pattern.neu.level)) {
    const lvl = pattern.neu.level;
    const existing = solved.get(lvl);
    if (existing !== undefined) {
      unifyPattern(metaLevels, solved, existing, actual, depth, minForbiddenLevel);
      return;
    }
    if (!mentionsMetaVar(actual, metaLevels) && !mentionsLevelAtOrAbove(actual, minForbiddenLevel)) {
      solved.set(lvl, actual);
    }
    return;
  }

  if (pattern.tag === "VEnumType" && actual.tag === "VEnumType" && pattern.enumName === actual.enumName) {
    const n = Math.min(pattern.typeArgs.length, actual.typeArgs.length);
    for (let i = 0; i < n; i++) {
      unifyPattern(metaLevels, solved, pattern.typeArgs[i]!, actual.typeArgs[i]!, depth, minForbiddenLevel);
    }
    return;
  }

  if (pattern.tag === "VRecordType" && actual.tag === "VRecordType") {
    const pEnv = [...pattern.env];
    const aEnv = [...actual.env];
    const n = Math.min(pattern.fields.length, actual.fields.length);
    for (let i = 0; i < n; i++) {
      const pf = pattern.fields[i]!;
      const af = actual.fields[i]!;
      if (pf.name !== af.name) break;
      const pTy = evalCore(pEnv, pattern.globals, pf.ty);
      const aTy = evalCore(aEnv, actual.globals, af.ty);
      unifyPattern(metaLevels, solved, pTy, aTy, depth + i, minForbiddenLevel);
      const fresh = makeNeutralVar(depth + i, pf.name, aTy);
      pEnv.push(fresh);
      aEnv.push(fresh);
    }
    return;
  }

  if (pattern.tag === "VPi" && actual.tag === "VPi") {
    unifyPattern(metaLevels, solved, pattern.domain, actual.domain, depth, minForbiddenLevel);
    const fresh = makeNeutralVar(depth, pattern.name, actual.domain);
    const pCod = applyClosure(pattern.codomain, fresh);
    const aCod = applyClosure(actual.codomain, fresh);
    unifyPattern(metaLevels, solved, pCod, aCod, depth + 1, minForbiddenLevel);
    return;
  }

  if (pattern.tag === "VEqType" && actual.tag === "VEqType") {
    unifyPattern(metaLevels, solved, pattern.ty, actual.ty, depth, minForbiddenLevel);
    unifyPattern(metaLevels, solved, pattern.left, actual.left, depth, minForbiddenLevel);
    unifyPattern(metaLevels, solved, pattern.right, actual.right, depth, minForbiddenLevel);
    return;
  }

  const pPred = extractNatPred(pattern);
  const aPred = extractNatPred(actual);
  if (pPred !== null && aPred !== null) {
    unifyPattern(metaLevels, solved, pPred, aPred, depth, minForbiddenLevel);
  }
}

function unwrapAppSpine(expr: SurfaceExpr): { readonly head: SurfaceExpr; readonly args: SurfaceExpr[] } {
  const args: SurfaceExpr[] = [];
  let cur: SurfaceExpr = expr;
  while (cur.tag === "App") {
    args.push(cur.arg);
    cur = cur.fn;
  }
  args.reverse();
  return { head: cur, args };
}

function resolveImplicitEnumVariantCtor(
  ctx: CheckCtx,
  head: SurfaceExpr,
): { readonly enumDef: GlobalEnumDef; readonly variant: GlobalEnumVariant } | null {
  if (head.tag !== "Field" || head.target.tag !== "Var") {
    return null;
  }
  if (findLocalBinding(ctx, head.target.name)) {
    return null;
  }
  const g = ctx.globals.get(head.target.name);
  if (!g || g.tag !== "Enum") {
    return null;
  }
  const hasAnyExtraArgs =
    g.params.length > 0 ||
    g.indices.length > 0 ||
    g.variants.some((v) => v.fields.some((f) => f.implicit));
  if (!hasAnyExtraArgs) {
    return null;
  }
  const variant = g.variants.find((v) => v.name === head.field);
  if (!variant) {
    return null;
  }
  return { enumDef: g, variant };
}

function isUnappliedNullaryParamEnum(ctx: CheckCtx, expr: SurfaceExpr): boolean {
  const res = resolveImplicitEnumVariantCtor(ctx, expr);
  return res !== null && res.variant.fields.filter((f) => !f.implicit).length === 0;
}

function verifyRecursiveCallArgs(
  ctx: CheckCtx,
  declName: string,
  paramCount: number,
  explicitStartIdx: number,
  explicitArgs: ReadonlyArray<SurfaceExpr>,
  span?: Span,
): void {
  if (!ctx.recCheck || ctx.recCheck.declName !== declName) {
    return;
  }
  ctx.recCheck.sawRecursiveCall = true;
  if (explicitStartIdx + explicitArgs.length < paramCount) {
    throw new OwlError(
      "Type",
      `Recursive call to '${declName}' must supply all ${paramCount} arguments`,
      ctx.source,
      span,
    );
  }
  const decreasingIndices: number[] = [];
  for (let k = 0; k < explicitArgs.length; k++) {
    const paramIdx = explicitStartIdx + k;
    const argExpr = explicitArgs[k]!;
    const headExpr = unwrapAppSpine(argExpr).head;
    if (headExpr.tag === "Var") {
      const b = findLocalBinding(ctx, headExpr.name);
      if (b?.subtermOfParam === paramIdx) {
        decreasingIndices.push(paramIdx);
      }
    }
  }
  if (decreasingIndices.length === 0) {
    throw new OwlError(
      "Type",
      `Recursive call to '${declName}' is not structurally decreasing on any inductive parameter`,
      ctx.source,
      span,
    );
  }
  if (ctx.recCheck.recParamIndex === undefined) {
    ctx.recCheck.recParamIndex = decreasingIndices[0]!;
  } else if (!decreasingIndices.includes(ctx.recCheck.recParamIndex)) {
    throw new OwlError(
      "Type",
      `Recursive calls to '${declName}' must decrease consistently on parameter #${ctx.recCheck.recParamIndex + 1}`,
      ctx.source,
      span,
    );
  }
}

function buildEnumVariantFromArgs(
  ctx: CheckCtx,
  enumDef: GlobalEnumDef,
  variant: GlobalEnumVariant,
  paramArgs: ReadonlyArray<Value>,
): { readonly term: CoreTerm; readonly ty: VType } {
  const depth = ctx.env.length;
  const paramArgCores = paramArgs.map((a) => quote(depth, a));
  if (variant.fields.length === 0) {
    const retIdxVals = (variant.returnIndices ?? []).map((ic) => evalCore(paramArgs, ctx.globals, ic));
    const fullTypeArgs = [...paramArgs, ...retIdxVals];
    const fullTypeArgCores = fullTypeArgs.map((a) => quote(depth, a));
    return {
      term: {
        tag: "EnumVal",
        enumName: enumDef.name,
        ...(fullTypeArgCores.length > 0 ? { typeArgs: fullTypeArgCores } : {}),
        variant: variant.name,
        fields: [],
      },
      ty: {
        tag: "VEnumType",
        enumName: enumDef.name,
        typeArgs: fullTypeArgs,
        ...(enumDef.sortLevel === 0 ? { isProp: true } : {}),
      },
    };
  }

  const n = variant.fields.length;
  const fieldEnv: Value[] = [...paramArgs];
  const fieldTypeCores: CoreTerm[] = [];
  for (let i = 0; i < n; i++) {
    const f = variant.fields[i]!;
    const ft = evalCore(fieldEnv, ctx.globals, f.ty);
    fieldTypeCores.push(quote(depth + i, ft));
    fieldEnv.push(makeNeutralVar(depth + i, f.name, ft));
  }
  const retIdxCores = (variant.returnIndices ?? []).map((ic) =>
    quote(depth + n, evalCore(fieldEnv, ctx.globals, ic)),
  );
  const fullRetArgCores = [
    ...paramArgs.map((a) => quote(depth + n, a)),
    ...retIdxCores,
  ];
  let ctorTerm: CoreTerm = {
    tag: "EnumVal",
    enumName: enumDef.name,
    ...(fullRetArgCores.length > 0 ? { typeArgs: fullRetArgCores } : {}),
    variant: variant.name,
    fields: variant.fields.map((f, idx) => ({
      name: f.name,
      val: { tag: "Var", index: n - 1 - idx, debugName: f.name },
      ...(f.implicit || f.isProp ? { erased: true } : {}),
    })),
  };
  let ctorTyCore: CoreTerm =
    fullRetArgCores.length > 0
      ? { tag: "EnumType", enumName: enumDef.name, typeArgs: fullRetArgCores }
      : { tag: "EnumType", enumName: enumDef.name };

  for (let i = n - 1; i >= 0; i--) {
    const f = variant.fields[i]!;
    ctorTerm = { tag: "Lam", name: f.name, domain: fieldTypeCores[i]!, body: ctorTerm };
    ctorTyCore = { tag: "Pi", name: f.name, domain: fieldTypeCores[i]!, codomain: ctorTyCore };
  }
  void paramArgCores;
  return {
    term: ctorTerm,
    ty: evalCore(ctx.env, ctx.globals, ctorTyCore),
  };
}

function checkExprWithMetaTy(
  ctx: CheckCtx,
  argExpr: SurfaceExpr,
  paramTy: Value,
  metaLevels: ReadonlySet<number>,
  solved: Map<number, Value>,
  substituteValue: (v: Value) => Value,
  minForbiddenLevel: number,
): { readonly term: CoreTerm; readonly val: Value } {
  const curTy = substituteValue(paramTy);
  if (!mentionsMetaVar(curTy, metaLevels)) {
    const term = check(ctx, argExpr, curTy);
    return { term, val: evalCore(ctx.env, ctx.globals, term) };
  }

  if (
    argExpr.tag === "Lam" &&
    argExpr.paramType === null &&
    curTy.tag === "VPi" &&
    !mentionsMetaVar(curTy.domain, metaLevels)
  ) {
    const domIsProp = isPropType(ctx, curTy.domain);
    const paramDefSpan = argExpr.paramSpan ?? argExpr.span;
    if (argExpr.paramSpan && argExpr.param !== "_") {
      recordHover(
        ctx,
        argExpr.paramSpan,
        `\`\`\`owl\n(param) ${argExpr.param}: ${formatTypeCode(ctx, curTy.domain)}\n\`\`\``,
        paramDefSpan,
      );
    }
    const nextCtx = pushLocal(ctx, argExpr.param, curTy.domain, domIsProp, paramDefSpan);
    const bodyInf = infer(nextCtx, argExpr.body);
    const fresh = nextCtx.env[nextCtx.env.length - 1]!;
    const codPattern = applyClosure(curTy.codomain, fresh);
    unifyPattern(metaLevels, solved, codPattern, bodyInf.ty, nextCtx.env.length, ctx.env.length);
    const domCore = quote(ctx.env.length, curTy.domain);
    const lamTerm: CoreTerm = {
      tag: "Lam",
      name: argExpr.param,
      domain: domCore,
      body: bodyInf.term,
    };
    return { term: lamTerm, val: evalCore(ctx.env, ctx.globals, lamTerm) };
  }

  const inf = tryElaborateSpine(ctx, argExpr, curTy) ?? infer(ctx, argExpr);
  unifyPattern(metaLevels, solved, curTy, inf.ty, ctx.env.length, minForbiddenLevel);
  const refinedTy = substituteValue(curTy);
  if (!mentionsMetaVar(refinedTy, metaLevels)) {
    if (
      argExpr.tag === "IntToken" ||
      (argExpr.tag === "UnaryOp" && argExpr.op === "-" && argExpr.expr.tag === "IntToken")
    ) {
      const term = check(ctx, argExpr, refinedTy);
      return { term, val: evalCore(ctx.env, ctx.globals, term) };
    }
    if (!conv(ctx.env.length, inf.ty, refinedTy)) {
      throw new OwlError(
        "Type",
        `Type mismatch:\n  Expected: ${prettyValue(ctx.env.length, refinedTy, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, inf.ty, localNames(ctx))}`,
        ctx.source,
        argExpr.span,
      );
    }
  }
  return { term: inf.term, val: evalCore(ctx.env, ctx.globals, inf.term) };
}

function tryElaborateSpine(
  ctx: CheckCtx,
  expr: SurfaceExpr,
  expected: VType | null,
): { readonly term: CoreTerm; readonly ty: VType } | null {
  const spine = unwrapAppSpine(expr);

  // Case A: Parametric / Indexed Enum Constructor (`Option.None`, `Option.Some(x)`, `Vec.VCons(h, t)`, `Even.EvenZero`)
  const enumRes = resolveImplicitEnumVariantCtor(ctx, spine.head);
  if (enumRes) {
    const { enumDef, variant } = enumRes;
    const headField = spine.head as Extract<SurfaceExpr, { tag: "Field" }>;
    const headVar = headField.target as Extract<SurfaceExpr, { tag: "Var" }>;

    const vImplFields = variant.fields.filter((f) => f.implicit);
    const vExplFields = variant.fields.filter((f) => !f.implicit);

    if (spine.args.length === 0 && vExplFields.length > 0 && enumDef.params.length === 0) {
      return null;
    }

    const isZeroArgCall =
      vExplFields.length === 0 &&
      spine.args.length === 1 &&
      spine.args[0]!.tag === "UnitLit";
    const callExplicitArgs = isZeroArgCall ? [] : spine.args;

    if (callExplicitArgs.length !== vExplFields.length) {
      throw new OwlError(
        "Type",
        `Variant '${enumDef.name}.${variant.name}' expects ${vExplFields.length} argument(s), got ${callExplicitArgs.length}`,
        ctx.source,
        expr.span,
      );
    }

    const baseMetaLevel = ctx.env.length + 10000;
    const solved = new Map<number, Value>();
    const metaLevels = new Set<number>();
    const paramMetaVars: Value[] = [];
    for (let i = 0; i < enumDef.params.length; i++) {
      const lvl = baseMetaLevel + i;
      const p = enumDef.params[i]!;
      const pDom = evalCore(
        paramMetaVars.map((mv, idx) => solved.get(baseMetaLevel + idx) ?? mv),
        ctx.globals,
        p.ty,
      );
      const mv = makeNeutralVar(lvl, `?${p.name}`, pDom);
      metaLevels.add(lvl);
      paramMetaVars.push(mv);
    }
    const implMetaStart = baseMetaLevel + enumDef.params.length;
    const implMetaVars: Value[] = [];
    for (let i = 0; i < vImplFields.length; i++) {
      const lvl = implMetaStart + i;
      const vf = vImplFields[i]!;
      const curEnv = [
        ...paramMetaVars.map((mv, idx) => solved.get(baseMetaLevel + idx) ?? mv),
        ...implMetaVars.map((mv, idx) => solved.get(implMetaStart + idx) ?? mv),
      ];
      const vfDom = evalCore(curEnv, ctx.globals, vf.ty);
      const mv = makeNeutralVar(lvl, `?${vf.name}`, vfDom);
      metaLevels.add(lvl);
      implMetaVars.push(mv);
    }

    const getCurParamVals = (): Value[] => paramMetaVars.map((mv, i) => solved.get(baseMetaLevel + i) ?? mv);
    const getCurImplVals = (): Value[] => implMetaVars.map((mv, i) => solved.get(implMetaStart + i) ?? mv);

    if (expected?.tag === "VEnumType" && expected.enumName === enumDef.name) {
      for (let i = 0; i < enumDef.params.length && i < expected.typeArgs.length; i++) {
        unifyPattern(metaLevels, solved, paramMetaVars[i]!, expected.typeArgs[i]!, ctx.env.length, ctx.env.length);
      }
      if (variant.returnIndices && variant.returnIndices.length > 0 && expected.typeArgs.length >= enumDef.params.length + variant.returnIndices.length) {
        const preFieldVals: Value[] = [];
        let explCursor = 0;
        let implCursor = 0;
        const dummyExplicitStart = baseMetaLevel + 5000;
        for (const f of variant.fields) {
          if (f.implicit) {
            preFieldVals.push(getCurImplVals()[implCursor++]!);
          } else {
            const ft = evalCore([...getCurParamVals(), ...preFieldVals], ctx.globals, f.ty);
            preFieldVals.push(makeNeutralVar(dummyExplicitStart + explCursor, f.name, ft));
            explCursor += 1;
          }
        }
        const dummyRetEnv = [...getCurParamVals(), ...preFieldVals];
        for (let j = 0; j < variant.returnIndices.length; j++) {
          const retIdxPat = evalCore(dummyRetEnv, ctx.globals, variant.returnIndices[j]!);
          const expIdxVal = expected.typeArgs[enumDef.params.length + j]!;
          unifyPattern(metaLevels, solved, retIdxPat, expIdxVal, ctx.env.length, ctx.env.length);
        }
      }
    }

    const explicitValByFieldIdx = new Map<number, { readonly term: CoreTerm; readonly val: Value }>();
    let explArgIdx = 0;
    const implIdxList: number[] = [];
    const explIdxList: number[] = [];
    for (let k = 0; k < variant.fields.length; k++) {
      if (variant.fields[k]!.implicit) {
        implIdxList.push(k);
      } else {
        explIdxList.push(k);
      }
    }

    const buildFieldEnvUpTo = (fieldIdx: number): Value[] => {
      const out: Value[] = [...getCurParamVals()];
      let iPos = 0;
      for (let j = 0; j < fieldIdx; j++) {
        const vf = variant.fields[j]!;
        if (vf.implicit) {
          out.push(getCurImplVals()[iPos++]!);
        } else {
          out.push(explicitValByFieldIdx.get(j)!.val);
        }
      }
      return out;
    };

    for (const fieldIdx of explIdxList) {
      const f = variant.fields[fieldIdx]!;
      const fieldTy = evalCore(buildFieldEnvUpTo(fieldIdx), ctx.globals, f.ty);
      const res = checkExprWithMetaTy(
        ctx,
        callExplicitArgs[explArgIdx]!,
        fieldTy,
        metaLevels,
        solved,
        () => evalCore(buildFieldEnvUpTo(fieldIdx), ctx.globals, f.ty),
        ctx.env.length,
      );
      explicitValByFieldIdx.set(fieldIdx, res);
      explArgIdx += 1;
    }

    const finalParamArgs: Value[] = [];
    for (let i = 0; i < enumDef.params.length; i++) {
      const s = solved.get(baseMetaLevel + i);
      if (!s) {
        const pName = enumDef.params[i]!.name;
        throw new OwlError(
          "Type",
          `Cannot infer type argument '${pName}' for '${enumDef.name}.${variant.name}'; provide a type annotation or write ${enumDef.name}(T).${variant.name}`,
          ctx.source,
          expr.span,
        );
      }
      finalParamArgs.push(s);
    }

    const finalAllFieldVals: Value[] = [];
    const elabFields: Array<{ readonly name: string; readonly val: CoreTerm; readonly erased?: boolean }> = [];
    let finalImplIdx = 0;
    for (let k = 0; k < variant.fields.length; k++) {
      const f = variant.fields[k]!;
      if (f.implicit) {
        const s = solved.get(implMetaStart + finalImplIdx);
        if (!s) {
          throw new OwlError(
            "Type",
            `Cannot infer implicit field '${f.name}' for '${enumDef.name}.${variant.name}'`,
            ctx.source,
            expr.span,
          );
        }
        finalAllFieldVals.push(s);
        elabFields.push({
          name: f.name,
          val: quote(ctx.env.length, s),
          erased: true,
        });
        finalImplIdx += 1;
      } else {
        const ev = explicitValByFieldIdx.get(k)!;
        finalAllFieldVals.push(ev.val);
        elabFields.push({
          name: f.name,
          val: ev.term,
          ...(f.isProp ? { erased: true } : {}),
        });
      }
    }

    const retIdxVals = (variant.returnIndices ?? []).map((ic) =>
      evalCore([...finalParamArgs, ...finalAllFieldVals], ctx.globals, ic),
    );
    const finalTypeArgs = [...finalParamArgs, ...retIdxVals];

    recordHover(
      ctx,
      headVar.span,
      `\`\`\`owl\nenum ${enumDef.name}${enumDef.params.length > 0 ? `(${enumDef.params.map((p) => p.name).join(", ")})` : ""} { ${enumDef.variants.map((v) => v.name).join(", ")} }\n\`\`\``,
      ctx.collector?.defSpans.get(enumDef.name),
      ctx.collector?.defUris.get(enumDef.name),
    );
    const vDefSpan = ctx.collector?.enumVariantSpans.get(enumDef.name)?.get(variant.name);
    const vDefUri = ctx.collector?.enumVariantDefUris.get(enumDef.name)?.get(variant.name);
    const ctorInfo = buildEnumVariantFromArgs(ctx, enumDef, variant, finalParamArgs);
    recordHover(
      ctx,
      headField.span,
      `\`\`\`owl\n${enumDef.name}.${variant.name}: ${prettyValue(ctx.env.length, ctorInfo.ty, localNames(ctx))}\n\`\`\``,
      vDefSpan,
      vDefUri,
    );

    return {
      term: {
        tag: "EnumVal",
        enumName: enumDef.name,
        ...(finalTypeArgs.length > 0 ? { typeArgs: finalTypeArgs.map((a) => quote(ctx.env.length, a)) } : {}),
        variant: variant.name,
        fields: elabFields,
      },
      ty: {
        tag: "VEnumType",
        enumName: enumDef.name,
        typeArgs: finalTypeArgs,
        ...(enumDef.sortLevel === 0 ? { isProp: true } : {}),
      },
    };
  }

  // Case B: Function, Law, or Implicit-Param Enum Type Constructor call
  let targetDef: GlobalFnDef | GlobalLawDef | undefined;
  let targetEnumCtorDef: GlobalEnumDef | undefined;
  let targetDeclName = "";
  let globalTermName = "";
  let evalGlobals: GlobalEnv = ctx.globals;
  let defSpan: Span | undefined;
  let defUri: string | undefined;
  let headSpan: Span | undefined;
  let modHoverInfo: { readonly span?: Span; readonly modName: string; readonly uri?: string } | undefined;

  if (spine.head.tag === "Var" && !findLocalBinding(ctx, spine.head.name)) {
    const g = ctx.globals.get(spine.head.name);
    if (g && (g.tag === "Fn" || g.tag === "Law")) {
      targetDef = g;
      targetDeclName = spine.head.name;
      globalTermName = spine.head.name;
      evalGlobals = g.moduleGlobals ?? ctx.globals;
      defSpan = ctx.collector?.defSpans.get(spine.head.name);
      defUri = ctx.collector?.defUris.get(spine.head.name);
      headSpan = spine.head.span;
    } else if (g && g.tag === "Enum" && g.params.some((p) => p.implicit)) {
      targetEnumCtorDef = g;
      targetDeclName = spine.head.name;
      globalTermName = spine.head.name;
      defSpan = ctx.collector?.defSpans.get(spine.head.name);
      defUri = ctx.collector?.defUris.get(spine.head.name);
      headSpan = spine.head.span;
    }
  } else if (
    spine.head.tag === "Field" &&
    spine.head.target.tag === "Var" &&
    !findLocalBinding(ctx, spine.head.target.name) &&
    !ctx.globals.get(spine.head.target.name) &&
    ctx.modules.has(spine.head.target.name)
  ) {
    const mod = ctx.modules.get(spine.head.target.name)!;
    const entry = !spine.head.field.includes("::")
      ? mod.checked.globals.get(spine.head.field)
      : undefined;
    if (entry && (entry.tag === "Fn" || entry.tag === "Law") && mod.checked.declOrder.includes(spine.head.field)) {
      targetDef = entry;
      targetDeclName = spine.head.field;
      globalTermName = `${spine.head.target.name}::${spine.head.field}`;
      evalGlobals = entry.moduleGlobals ?? mod.checked.globals;
      defSpan = mod.defSpans?.get(spine.head.field);
      defUri = mod.defUris?.get(spine.head.field) ?? mod.uri;
      headSpan = spine.head.span;
      modHoverInfo = { span: spine.head.target.span, modName: spine.head.target.name, uri: mod.uri };
    } else if (entry && entry.tag === "Enum" && entry.params.some((p) => p.implicit) && mod.checked.declOrder.includes(spine.head.field)) {
      targetEnumCtorDef = entry;
      targetDeclName = spine.head.field;
      globalTermName = `${spine.head.target.name}::${spine.head.field}`;
      defSpan = mod.defSpans?.get(spine.head.field);
      defUri = mod.defUris?.get(spine.head.field) ?? mod.uri;
      headSpan = spine.head.span;
      modHoverInfo = { span: spine.head.target.span, modName: spine.head.target.name, uri: mod.uri };
    }
  }

  if (!targetDef && !targetEnumCtorDef) {
    return null;
  }

  const allTargetParams: ReadonlyArray<GlobalFnParam> = targetDef
    ? targetDef.params
    : [
        ...targetEnumCtorDef!.params.map((p) => ({ name: p.name, ty: p.ty, isProp: false, ...(p.implicit ? { implicit: true } : {}) })),
        ...targetEnumCtorDef!.indices.map((idx) => ({ name: idx.name, ty: idx.ty, isProp: false })),
      ];
  const hasImplicit = allTargetParams.some((p) => p.implicit);
  const isRecCall = ctx.recCheck?.declName === targetDeclName;
  if (!hasImplicit && !isRecCall) {
    return null;
  }
  if (spine.args.length === 0) {
    return null;
  }

  let implicitCount = 0;
  while (implicitCount < allTargetParams.length && allTargetParams[implicitCount]!.implicit) {
    implicitCount += 1;
  }
  const implicitParams = allTargetParams.slice(0, implicitCount);
  const explicitParams = allTargetParams.slice(implicitCount);

  const isZeroArgUnitCall =
    explicitParams.length === 0 &&
    spine.args.length === 1 &&
    spine.args[0]!.tag === "UnitLit";

  if (!isZeroArgUnitCall && spine.args.length < explicitParams.length) {
    throw new OwlError(
      "Type",
      `'${targetDeclName}' expects ${explicitParams.length} explicit argument(s), got ${spine.args.length}`,
      ctx.source,
      expr.span,
    );
  }

  const callArgs = isZeroArgUnitCall ? [] : spine.args.slice(0, explicitParams.length);
  const extraArgs = isZeroArgUnitCall ? [] : spine.args.slice(explicitParams.length);

  if (isRecCall && targetDef) {
    verifyRecursiveCallArgs(ctx, targetDeclName, allTargetParams.length, implicitCount, callArgs, expr.span);
  }

  const baseMetaLevel = ctx.env.length + 10000;
  const solved = new Map<number, Value>();
  const metaLevels = new Set<number>();
  const metaVars: Value[] = [];
  for (let i = 0; i < implicitParams.length; i++) {
    const lvl = baseMetaLevel + i;
    const p = implicitParams[i]!;
    const domVal = evalCore(
      metaVars.map((mv, idx) => solved.get(baseMetaLevel + idx) ?? mv),
      evalGlobals,
      p.ty,
    );
    const mv = makeNeutralVar(lvl, `?${p.name}`, domVal);
    metaLevels.add(lvl);
    metaVars.push(mv);
  }

  const currentMetaEnv = (): Value[] => metaVars.map((mv, i) => solved.get(baseMetaLevel + i) ?? mv);
  const targetRetCore: CoreTerm = targetDef
    ? (targetDef.tag === "Fn" ? targetDef.retType : targetDef.goal)
    : { tag: "Sort", level: targetEnumCtorDef!.sortLevel };

  if (expected !== null && extraArgs.length === 0 && implicitParams.length > 0 && targetDef) {
    const dummyExplicitEnv = [...currentMetaEnv()];
    for (let k = 0; k < explicitParams.length; k++) {
      const ep = explicitParams[k]!;
      const eTy = evalCore(dummyExplicitEnv, evalGlobals, ep.ty);
      dummyExplicitEnv.push(makeNeutralVar(baseMetaLevel + metaVars.length + k, ep.name, eTy));
    }
    const retWithMetas = evalCore(dummyExplicitEnv, evalGlobals, targetRetCore);
    unifyPattern(metaLevels, solved, retWithMetas, expected, ctx.env.length, ctx.env.length);
  }

  const explicitCoreArgs: CoreTerm[] = [];
  const explicitValArgs: Value[] = [];
  for (let k = 0; k < explicitParams.length; k++) {
    const ep = explicitParams[k]!;
    const paramEnv = [...currentMetaEnv(), ...explicitValArgs];
    const paramTy = evalCore(paramEnv, evalGlobals, ep.ty);
    const argRes = checkExprWithMetaTy(
      ctx,
      callArgs[k]!,
      paramTy,
      metaLevels,
      solved,
      () => evalCore([...currentMetaEnv(), ...explicitValArgs], evalGlobals, ep.ty),
      ctx.env.length,
    );
    explicitCoreArgs.push(argRes.term);
    explicitValArgs.push(argRes.val);
  }

  const finalImplicitCores: CoreTerm[] = [];
  const finalImplicitVals: Value[] = [];
  for (let i = 0; i < implicitParams.length; i++) {
    const val = solved.get(baseMetaLevel + i);
    if (!val) {
      throw new OwlError(
        "Type",
        `Cannot infer implicit parameter '${implicitParams[i]!.name}' in call to '${targetDeclName}'`,
        ctx.source,
        expr.span,
      );
    }
    finalImplicitVals.push(val);
    finalImplicitCores.push(quote(ctx.env.length, val));
  }

  if (modHoverInfo) {
    recordHover(
      ctx,
      modHoverInfo.span,
      `\`\`\`owl\nmodule ${modHoverInfo.modName}\n\`\`\``,
      modHoverInfo.uri ? { line: 1, col: 1, offset: 0, length: 0 } : undefined,
      modHoverInfo.uri,
    );
  }

  if (targetEnumCtorDef) {
    const enumFullTy = targetEnumCtorDef.typeCtorTy ?? { tag: "VSort", level: targetEnumCtorDef.sortLevel };
    recordHover(
      ctx,
      headSpan,
      `\`\`\`owl\nenum ${targetDeclName}: ${prettyValue(0, enumFullTy, [])}\n\`\`\``,
      defSpan,
      defUri,
    );
    const allArgCores = [...finalImplicitCores, ...explicitCoreArgs];
    const allArgVals = [...finalImplicitVals, ...explicitValArgs];
    return {
      term: {
        tag: "EnumType",
        enumName: targetEnumCtorDef.name,
        typeArgs: allArgCores,
      },
      ty: { tag: "VSort", level: targetEnumCtorDef.sortLevel },
    };
  }

  const resolvedDef = targetDef!;
  const fullTyVal = evalCore([], evalGlobals, resolvedDef.fullType);
  const kw = resolvedDef.tag === "Law" ? "law" : "fn";
  recordHover(
    ctx,
    headSpan,
    `\`\`\`owl\n${kw} ${targetDeclName}: ${prettyValue(0, fullTyVal, [])}\n\`\`\``,
    defSpan,
    defUri,
  );

  let term: CoreTerm = { tag: "Global", name: globalTermName };
  for (const ic of finalImplicitCores) {
    term = { tag: "App", fn: term, arg: ic };
  }
  for (const ec of explicitCoreArgs) {
    term = { tag: "App", fn: term, arg: ec };
  }

  let curTy = evalCore([...finalImplicitVals, ...explicitValArgs], evalGlobals, targetRetCore);
  for (const extra of extraArgs) {
    if (curTy.tag !== "VPi") {
      throw new OwlError(
        "Type",
        `Cannot call non-function of type '${prettyValue(ctx.env.length, curTy, localNames(ctx))}'`,
        ctx.source,
        extra.span,
      );
    }
    const extraCore = check(ctx, extra, curTy.domain);
    const extraVal = evalCore(ctx.env, ctx.globals, extraCore);
    curTy = applyClosure(curTy.codomain, extraVal);
    term = { tag: "App", fn: term, arg: extraCore };
  }

  return { term, ty: curTy };
}

function refineOneIndexPair(
  ctx: CheckCtx,
  sIdx: Value,
  cIdx: Value,
  scrutDepth: number,
): CheckCtx {
  if (sIdx.tag === "VNeutral" && sIdx.neu.tag === "NVar" && sIdx.neu.level < scrutDepth) {
    return refineCtxAtLevel(ctx, sIdx.neu.level, cIdx);
  }
  if (cIdx.tag === "VNeutral" && cIdx.neu.tag === "NVar" && cIdx.neu.level >= scrutDepth && cIdx.neu.level < ctx.env.length) {
    return refineCtxAtLevel(ctx, cIdx.neu.level, sIdx);
  }
  const sPred = extractNatPred(sIdx);
  const cPred = extractNatPred(cIdx);
  if (sPred !== null && cPred !== null) {
    return refineOneIndexPair(ctx, sPred, cPred, scrutDepth);
  }
  if (sIdx.tag === "VEnumType" && cIdx.tag === "VEnumType" && sIdx.enumName === cIdx.enumName) {
    let cur = ctx;
    for (let i = 0; i < sIdx.typeArgs.length && i < cIdx.typeArgs.length; i++) {
      cur = refineOneIndexPair(cur, sIdx.typeArgs[i]!, cIdx.typeArgs[i]!, scrutDepth);
    }
    return cur;
  }
  if (sIdx.tag === "VEnumVal" && cIdx.tag === "VEnumVal" && sIdx.enumName === cIdx.enumName && sIdx.variant === cIdx.variant) {
    let cur = ctx;
    for (let i = 0; i < sIdx.fields.length && i < cIdx.fields.length; i++) {
      cur = refineOneIndexPair(cur, sIdx.fields[i]!.val, cIdx.fields[i]!.val, scrutDepth);
    }
    return cur;
  }
  return ctx;
}

function canEliminateEnumIntoTarget(enumDef: GlobalEnumDef): boolean {
  if (enumDef.sortLevel > 0) {
    return true;
  }
  if (enumDef.variants.length === 0) {
    return true;
  }
  if (enumDef.variants.length === 1) {
    const v = enumDef.variants[0]!;
    const fixedByReturnIndices = new Set<number>();
    for (const ic of v.returnIndices ?? []) {
      if (ic.tag === "Var" && ic.index >= 0 && ic.index < v.fields.length) {
        fixedByReturnIndices.add(v.fields.length - 1 - ic.index);
      }
    }
    if (v.fields.every((f, idx) => Boolean(f.isProp) || (Boolean(f.implicit) && fixedByReturnIndices.has(idx)))) {
      return true;
    }
  }
  return false;
}

function checkMatch(
  ctx: CheckCtx,
  expr: Extract<SurfaceExpr, { tag: "Match" }>,
  expected: VType | null,
): { readonly term: CoreTerm; readonly ty: VType } {
  const scrut = infer(ctx, expr.scrutinee);
  const scrutBinding = expr.scrutinee.tag === "Var" ? findLocalBinding(ctx, expr.scrutinee.name) : undefined;
  const inheritedSubtermParam = scrutBinding
    ? (scrutBinding.subtermOfParam ?? scrutBinding.rootParamIndex)
    : undefined;
  const scrutineeLevel =
    scrut.term.tag === "Var" ? ctx.env.length - 1 - scrut.term.index : -1;

  // Nat induction / recursion match (`case 0n => ...` / `case Zero => ...`, `case Succ(k) => ...`)
  if (scrut.ty.tag === "VPrimType" && scrut.ty.kind === "Nat") {
    const coveredNat = new Set<string>();
    const coreCases: CoreMatchCase[] = [];
    let inferredBranchTy: VType | null = expected;

    for (const c of expr.cases) {
      if (c.enumQualifier !== undefined) {
        throw new OwlError(
          "Type",
          `Unexpected enum qualifier '${c.enumQualifier}' when matching on Nat`,
          ctx.source,
          c.span,
        );
      }
      if (c.variant !== "Zero" && c.variant !== "Succ") {
        throw new OwlError(
          "Type",
          `Nat match only supports '0n' ('Zero') and 'Succ(k)' cases, got '${c.variant}'`,
          ctx.source,
          c.span,
        );
      }
      if (coveredNat.has(c.variant)) {
        throw new OwlError("Type", `Duplicate match case '${c.variant}' on Nat`, ctx.source, c.span);
      }
      coveredNat.add(c.variant);

      let branchCtx = ctx;
      if (c.variant === "Zero") {
        if (c.bindings.length !== 0) {
          throw new OwlError("Type", `Nat 'Zero' case expects 0 bindings, got ${c.bindings.length}`, ctx.source, c.span);
        }
        if (c.variantSpan) {
          recordHover(ctx, c.variantSpan, "```owl\n0n : Nat\n```", c.variantSpan);
        }
        if (scrutineeLevel >= 0) {
          branchCtx = refineCtxAtLevel(branchCtx, scrutineeLevel, { tag: "VNat", value: 0n });
        }
      } else {
        if (c.bindings.length !== 1) {
          throw new OwlError("Type", `Nat 'Succ' case expects 1 binding (k), got ${c.bindings.length}`, ctx.source, c.span);
        }
        const kName = c.bindings[0]!;
        const kSpan = c.bindingSpans?.[0];
        if (c.variantSpan) {
          recordHover(ctx, c.variantSpan, "```owl\nSucc(k: Nat) : Nat\n```", c.variantSpan);
        }
        if (kSpan) {
          recordHover(branchCtx, kSpan, `\`\`\`owl\n(pattern) ${kName}: Nat\n\`\`\``, kSpan);
        }
        branchCtx = pushLocal(
          branchCtx,
          kName,
          { tag: "VPrimType", kind: "Nat" },
          false,
          kSpan,
          inheritedSubtermParam !== undefined ? { subtermOfParam: inheritedSubtermParam } : undefined,
        );
        const kVar = branchCtx.env[branchCtx.env.length - 1]!;
        if (scrutineeLevel >= 0) {
          const succVal = evalBin("+", "Nat", kVar, { tag: "VNat", value: 1n });
          branchCtx = refineCtxAtLevel(branchCtx, scrutineeLevel, succVal);
        }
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

    const missingNat: string[] = [];
    if (!coveredNat.has("Zero")) missingNat.push("'0n'");
    if (!coveredNat.has("Succ")) missingNat.push("'Succ(k)'");
    if (missingNat.length > 0) {
      throw new OwlError(
        "Type",
        `Non-exhaustive match on 'Nat': missing case(s) ${missingNat.join(", ")}`,
        ctx.source,
        expr.span,
      );
    }

    return {
      term: {
        tag: "Match",
        enumName: "Nat",
        scrutinee: scrut.term,
        cases: coreCases,
      },
      ty: inferredBranchTy ?? { tag: "VPrimType", kind: "Unit" },
    };
  }

  if (scrut.ty.tag !== "VEnumType") {
    throw new OwlError(
      "Type",
      `'match' scrutinee must be an enum or Nat type, got '${prettyValue(ctx.env.length, scrut.ty, localNames(ctx))}'`,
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

  const scrutVal = evalCore(ctx.env, ctx.globals, scrut.term);
  let motiveInfo: { readonly term: CoreTerm; readonly sortLevel: number } | null = null;
  if (expr.returnMotive !== undefined) {
    const asName = expr.asName ?? "_";
    if (expr.asSpan) {
      recordHover(
        ctx,
        expr.asSpan,
        `\`\`\`owl\n(match) ${asName}: ${formatTypeCode(ctx, scrut.ty)}\n\`\`\``,
        expr.asSpan,
      );
    }
    const motiveCtx = pushLocal(ctx, asName, scrut.ty, isPropType(ctx, scrut.ty), expr.asSpan);
    const mRes = checkIsType(motiveCtx, expr.returnMotive);
    motiveInfo = { term: mRes.term, sortLevel: mRes.sortLevel };
    expected = evalCore([...ctx.env, scrutVal], ctx.globals, mRes.term);
  }

  if (!canEliminateEnumIntoTarget(enumDef) && expected !== null && !isPropType(ctx, expected)) {
    throw new OwlError(
      "Type",
      `Cannot eliminate inductive Prop '${enumName}' into non-Prop type '${prettyValue(ctx.env.length, expected, localNames(ctx))}' (large elimination is restricted to empty or singleton all-Prop inductives)`,
      ctx.source,
      expr.span,
    );
  }

  const enumTypeArgs = scrut.ty.typeArgs;
  const paramSlice = enumTypeArgs.slice(0, enumDef.params.length);
  const scrutIdxSlice = enumTypeArgs.slice(enumDef.params.length);

  // Pre-scan impossible variants for indexed inductive families (GADTs)
  const impossibleVariants = new Set<string>();
  for (const vDef of enumDef.variants) {
    if (vDef.returnIndices && scrutIdxSlice.length === vDef.returnIndices.length) {
      const dummyFieldEnv: Value[] = [...paramSlice];
      const dummyLvlBase = ctx.env.length + 50000;
      for (let i = 0; i < vDef.fields.length; i++) {
        const vf = vDef.fields[i]!;
        const fTy = evalCore(dummyFieldEnv, ctx.globals, vf.ty);
        dummyFieldEnv.push(makeNeutralVar(dummyLvlBase + i, vf.name, fTy));
      }
      let incompatible = false;
      for (let j = 0; j < vDef.returnIndices.length; j++) {
        const cIdx = evalCore(dummyFieldEnv, ctx.globals, vDef.returnIndices[j]!);
        const sIdx = scrutIdxSlice[j]!;
        if (areDefinitelyDisjoint(sIdx, cIdx)) {
          incompatible = true;
          break;
        }
      }
      if (incompatible) {
        impossibleVariants.add(vDef.name);
      }
    }
  }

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

    const vImplFields = vDef.fields.filter((f) => f.implicit);
    const vExplFields = vDef.fields.filter((f) => !f.implicit);
    let fullBindings: ReadonlyArray<string>;
    let fullBindingSpans: ReadonlyArray<Span | undefined>;
    if (c.bindings.length === vDef.fields.length) {
      fullBindings = c.bindings;
      fullBindingSpans = vDef.fields.map((_, idx) => c.bindingSpans?.[idx]);
    } else if (c.bindings.length === vExplFields.length) {
      let eIdx = 0;
      const names: string[] = [];
      const spans: Array<Span | undefined> = [];
      for (const f of vDef.fields) {
        if (f.implicit) {
          names.push(f.name);
          spans.push(undefined);
        } else {
          names.push(c.bindings[eIdx]!);
          spans.push(c.bindingSpans?.[eIdx]);
          eIdx += 1;
        }
      }
      fullBindings = names;
      fullBindingSpans = spans;
    } else {
      throw new OwlError(
        "Type",
        `Variant '${enumName}.${c.variant}' expects ${vExplFields.length} binding(s), got ${c.bindings.length}`,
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
      const hoverEnv: Value[] = [...paramSlice];
      const hoverNames: string[] = enumDef.params.map((p) => p.name);
      const fieldsSigParts: string[] = [];
      for (let fi = 0; fi < vDef.fields.length; fi++) {
        const f = vDef.fields[fi]!;
        const fVal = evalCore(hoverEnv, ctx.globals, f.ty);
        if (!f.implicit) {
          fieldsSigParts.push(`${f.name}: ${prettyValue(paramSlice.length + fi, fVal, hoverNames)}`);
        }
        hoverEnv.push(makeNeutralVar(paramSlice.length + fi, f.name, fVal));
        hoverNames.push(f.name);
      }
      const sig = vExplFields.length === 0 ? `${enumName}.${vDef.name}` : `${enumName}.${vDef.name}(${fieldsSigParts.join(", ")})`;
      recordHover(ctx, c.variantSpan, `\`\`\`owl\n(variant) ${sig}\n\`\`\``, variantDefSpan, variantDefUri);
    }

    let branchCtx = ctx;
    const rawFieldVars: Value[] = [];
    for (let i = 0; i < vDef.fields.length; i++) {
      const fDef = vDef.fields[i]!;
      const bName = fullBindings[i]!;
      const bSpan = fullBindingSpans[i];
      const fTy = evalCore([...paramSlice, ...rawFieldVars], ctx.globals, fDef.ty);
      if (bSpan) {
        recordHover(
          branchCtx,
          bSpan,
          `\`\`\`owl\n(pattern) ${bName}: ${prettyValue(branchCtx.env.length, fTy, localNames(branchCtx))}\n\`\`\``,
          bSpan,
        );
      }
      branchCtx = pushLocal(
        branchCtx,
        bName,
        fTy,
        Boolean(fDef.isProp) || isPropType(branchCtx, fTy),
        bSpan,
        inheritedSubtermParam !== undefined ? { subtermOfParam: inheritedSubtermParam } : undefined,
      );
      rawFieldVars.push(branchCtx.env[branchCtx.env.length - 1]!);
    }

    if (vDef.returnIndices && scrutIdxSlice.length === vDef.returnIndices.length) {
      for (let j = 0; j < vDef.returnIndices.length; j++) {
        const curFieldVals = vDef.fields.map((_, idx) => branchCtx.env[ctx.env.length + idx]!);
        const cIdx = evalCore([...paramSlice, ...curFieldVals], ctx.globals, vDef.returnIndices[j]!);
        const sIdx = evalCore(
          branchCtx.env.slice(0, ctx.env.length),
          ctx.globals,
          quote(ctx.env.length, scrutIdxSlice[j]!),
        );
        branchCtx = refineOneIndexPair(branchCtx, sIdx, cIdx, ctx.env.length);
      }
      for (let j = 0; j < vDef.returnIndices.length; j++) {
        const curFieldVals = vDef.fields.map((_, idx) => branchCtx.env[ctx.env.length + idx]!);
        const cIdx = evalCore([...paramSlice, ...curFieldVals], ctx.globals, vDef.returnIndices[j]!);
        const sIdx = evalCore(
          branchCtx.env.slice(0, ctx.env.length),
          ctx.globals,
          quote(ctx.env.length, scrutIdxSlice[j]!),
        );
        if (!conv(branchCtx.env.length, sIdx, cIdx)) {
          const idxEqProp: VType = {
            tag: "VEqType",
            ty: evalCore(paramSlice, ctx.globals, enumDef.indices[j]!.ty),
            left: sIdx,
            right: cIdx,
          };
          branchCtx = {
            ...branchCtx,
            locals: [
              ...branchCtx.locals,
              {
                name: `_idx_eq_${j}`,
                ty: idxEqProp,
                tyCore: quote(branchCtx.env.length, idxEqProp),
                isProp: true,
                level: -1,
              },
            ],
          };
        }
      }
    }

    const refinedFieldVars = vDef.fields.map((fDef, idx) => ({
      name: fDef.name,
      val: branchCtx.env[ctx.env.length + idx]!,
    }));
    const refinedEnumVal: Value = {
      tag: "VEnumVal",
      enumName,
      variant: vDef.name,
      fields: refinedFieldVars,
      ...(enumDef.sortLevel === 0 ? { isProp: true } : {}),
    };

    if (scrutineeLevel >= 0) {
      branchCtx = refineCtxAtLevel(branchCtx, scrutineeLevel, refinedEnumVal);
    } else {
      const scrutEqProp: VType = {
        tag: "VEqType",
        ty: scrut.ty,
        left: scrutVal,
        right: refinedEnumVal,
      };
      branchCtx = {
        ...branchCtx,
        locals: [
          ...branchCtx.locals,
          {
            name: "_scrut_eq",
            ty: scrutEqProp,
            tyCore: quote(branchCtx.env.length, scrutEqProp),
            isProp: true,
            level: -1,
          },
        ],
      };
    }

    let bodyCore: CoreTerm;
    if (motiveInfo !== null) {
      const refinedExpected = evalCore(
        [...branchCtx.env.slice(0, ctx.env.length), refinedEnumVal],
        ctx.globals,
        motiveInfo.term,
      );
      bodyCore = check(branchCtx, c.body, refinedExpected);
    } else if (inferredBranchTy !== null) {
      const expectedAtParent = quote(ctx.env.length, inferredBranchTy);
      let refinedExpected = evalCore(branchCtx.env.slice(0, ctx.env.length), ctx.globals, expectedAtParent);
      if (scrutineeLevel < 0) {
        const quotedGoal = quote(branchCtx.env.length, refinedExpected);
        const quotedScrut = quote(branchCtx.env.length, evalCore(branchCtx.env.slice(0, ctx.env.length), ctx.globals, scrut.term));
        const quotedRefined = quote(branchCtx.env.length, refinedEnumVal);
        const replaced = replaceQuotedTerm(quotedGoal, quotedScrut, quotedRefined);
        refinedExpected = evalCore(branchCtx.env, ctx.globals, replaced);
      }
      bodyCore = check(branchCtx, c.body, refinedExpected);
    } else {
      const inf = infer(branchCtx, c.body);
      if (!canEliminateEnumIntoTarget(enumDef) && !isPropType(branchCtx, inf.ty)) {
        throw new OwlError(
          "Type",
          `Cannot eliminate inductive Prop '${enumName}' into non-Prop type '${prettyValue(branchCtx.env.length, inf.ty, localNames(branchCtx))}'`,
          ctx.source,
          c.body.span,
        );
      }
      bodyCore = inf.term;
      inferredBranchTy = inf.ty;
    }

    void vImplFields;
    coreCases.push({
      variant: c.variant,
      bindings: fullBindings,
      body: bodyCore,
    });
  }

  const missing = enumDef.variants
    .filter((v) => !covered.has(v.name) && !impossibleVariants.has(v.name))
    .map((v) => v.name);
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
      ...(enumTypeArgs.length > 0 ? { typeArgs: enumTypeArgs.map((a) => quote(ctx.env.length, a)) } : {}),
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
        if (ctx.recCheck && ctx.recCheck.declName === expr.name) {
          throw new OwlError(
            "Type",
            `Recursive reference to '${expr.name}' must be fully applied with structurally decreasing arguments`,
            ctx.source,
            expr.span,
          );
        }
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
            `\`\`\`owl\nenum ${expr.name}${(g.params.length + g.indices.length) > 0 ? `(${[...g.params, ...g.indices].map((p) => p.name).join(", ")})` : ""} { ${g.variants.map((v) => v.name).join(", ")} }\n\`\`\``,
            defSpan,
            defUri,
          );
          if ((g.params.length + g.indices.length) > 0 && g.typeCtorTy) {
            return {
              term: { tag: "Global", name: expr.name },
              ty: g.typeCtorTy,
            };
          }
          return {
            term: { tag: "EnumType", enumName: expr.name },
            ty: { tag: "VSort", level: g.sortLevel },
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
      const spineElab = tryElaborateSpine(ctx, expr, null);
      if (spineElab) {
        return spineElab;
      }
      const fnRes = infer(ctx, expr.fn);
      if (fnRes.ty.tag !== "VPi") {
        if (expr.arg.tag === "UnitLit" && fnRes.term.tag === "Global") {
          return fnRes;
        }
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
        ...(ctx.recCheck !== undefined ? { recCheck: ctx.recCheck } : {}),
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
      const info = checkIsType(ctx, expr);
      return {
        term: info.term,
        ty: { tag: "VSort", level: info.sortLevel },
      };
    }

    case "RecordLit": {
      if (expr.spread !== null) {
        const base = infer(ctx, expr.spread);
        const baseVal = evalCore(ctx.env, ctx.globals, base.term);
        const baseFields = unwrapRecordType(ctx, base.ty, baseVal, expr.spread.span);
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
        const finalFields: Array<{ readonly name: string; readonly val: CoreTerm; readonly erased?: boolean }> = [];
        for (const bf of baseFields) {
          const ov = overrides.get(bf.name);
          const erased = bf.isProp || bf.ty.tag === "VSort";
          if (ov) {
            finalFields.push({
              name: bf.name,
              val: check(ctx, ov.val, bf.ty),
              ...(erased ? { erased: true } : {}),
            });
          } else {
            finalFields.push({
              name: bf.name,
              val: { tag: "Field", target: base.term, field: bf.name },
              ...(erased ? { erased: true } : {}),
            });
          }
        }
        return {
          term: { tag: "RecordLit", fields: finalFields },
          ty: base.ty,
        };
      }

      if (expr.fields.length > 0) {
        const firstInf = infer(ctx, expr.fields[0]!.val);
        if (firstInf.ty.tag === "VSort" && firstInf.ty.level > 0) {
          const info = checkIsType(ctx, expr);
          return {
            term: info.term,
            ty: { tag: "VSort", level: info.sortLevel },
          };
        }
      }

      const inferredFields = expr.fields.map((f) => ({
        name: f.name,
        res: infer(ctx, f.val),
        span: f.span,
      }));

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
          fields: inferredFields.map((f) => {
            const erased = isPropType(ctx, f.res.ty) || f.res.ty.tag === "VSort";
            return {
              name: f.name,
              val: f.res.term,
              ...(erased ? { erased: true } : {}),
            };
          }),
        },
        ty: {
          tag: "VRecordType",
          env: ctx.env,
          globals: ctx.globals,
          fields: inferredFields.map((f, idx) => ({
            name: f.name,
            ty: quote(ctx.env.length + idx, f.res.ty),
            ...(isPropType(ctx, f.res.ty) ? { isProp: true } : {}),
          })),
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
            `\`\`\`owl\nenum ${g.name}${g.params.length > 0 ? `(${g.params.map((p) => p.name).join(", ")})` : ""} { ${g.variants.map((v) => v.name).join(", ")} }\n\`\`\``,
            ctx.collector?.defSpans.get(g.name),
            ctx.collector?.defUris.get(g.name),
          );
          if (ctx.collector && expr.field === ctx.collector.completionToken) {
            ctx.collector.completionHit = {
              targetType: { tag: "VEnumType", enumName: g.name, typeArgs: [] },
              depth: ctx.env.length,
              names: localNames(ctx),
            };
            ctx.collector.scopeAtCompletion = captureScopeSymbols(ctx);
            return {
              term: { tag: "EnumVal", enumName: g.name, variant: g.variants[0]?.name ?? "", fields: [] },
              ty: { tag: "VEnumType", enumName: g.name, typeArgs: [] },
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
          if (g.params.length > 0) {
            throw new OwlError(
              "Type",
              `Cannot infer type arguments for '${g.name}.${variant.name}'; provide a type annotation or write ${g.name}(...).${variant.name}`,
              ctx.source,
              expr.span,
            );
          }
          const vDefSpan = ctx.collector?.enumVariantSpans.get(g.name)?.get(variant.name);
          const vDefUri = ctx.collector?.enumVariantDefUris.get(g.name)?.get(variant.name);
          const built = buildEnumVariantFromArgs(ctx, g, variant, []);
          recordHover(
            ctx,
            expr.span,
            variant.fields.length === 0
              ? `\`\`\`owl\n${g.name}.${variant.name}: ${g.name}\n\`\`\``
              : `\`\`\`owl\n${g.name}.${variant.name}: ${prettyValue(0, built.ty, [])}\n\`\`\``,
            vDefSpan,
            vDefUri,
          );
          return built;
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
              `\`\`\`owl\nenum ${entry.name}${entry.params.length > 0 ? `(${entry.params.map((p) => p.name).join(", ")})` : ""} { ${entry.variants.map((v) => v.name).join(", ")} }\n\`\`\``,
              memberDefSpan,
              memberDefUri,
            );
            if ((entry.params.length + entry.indices.length) > 0 && entry.typeCtorTy) {
              return {
                term: { tag: "Global", name: qKey },
                ty: entry.typeCtorTy,
              };
            }
            return {
              term: { tag: "EnumType", enumName: entry.name },
              ty: { tag: "VSort", level: entry.sortLevel },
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
      if (targetRes.ty.tag === "VSort") {
        const typeVal = evalCore(ctx.env, ctx.globals, targetRes.term);
        if (typeVal.tag === "VEnumType") {
          const gEnum = ctx.globals.get(typeVal.enumName);
          const enumDef = gEnum?.tag === "Enum" ? gEnum : ctx.enumDefs.get(typeVal.enumName);
          if (!enumDef) {
            throw new OwlError("Type", `Unknown enum '${typeVal.enumName}'`, ctx.source, expr.target.span);
          }
          if (ctx.collector && expr.field === ctx.collector.completionToken) {
            ctx.collector.completionHit = {
              targetType: typeVal,
              depth: ctx.env.length,
              names: localNames(ctx),
            };
            ctx.collector.scopeAtCompletion = captureScopeSymbols(ctx);
            return {
              term: { tag: "EnumVal", enumName: enumDef.name, variant: enumDef.variants[0]?.name ?? "", fields: [] },
              ty: typeVal,
            };
          }
          const variant = enumDef.variants.find((v) => v.name === expr.field);
          if (!variant) {
            throw new OwlError(
              "Type",
              `Enum '${enumDef.name}' has no variant '${expr.field}'`,
              ctx.source,
              expr.span,
            );
          }
          const vDefSpan = ctx.collector?.enumVariantSpans.get(enumDef.name)?.get(variant.name);
          const vDefUri = ctx.collector?.enumVariantDefUris.get(enumDef.name)?.get(variant.name);
          const built = buildEnumVariantFromArgs(
            ctx,
            enumDef,
            variant,
            typeVal.typeArgs.slice(0, enumDef.params.length),
          );
          recordHover(
            ctx,
            expr.span,
            `\`\`\`owl\n${enumDef.name}.${variant.name}: ${prettyValue(ctx.env.length, built.ty, localNames(ctx))}\n\`\`\``,
            vDefSpan,
            vDefUri,
          );
          return built;
        }
      }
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
      const targetVal = evalCore(ctx.env, ctx.globals, targetRes.term);
      const fields = unwrapRecordType(ctx, targetRes.ty, targetVal, expr.target.span);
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
        const leftNeedsExpected =
          (expr.left.tag === "IntToken" && !expr.left.explicitNat) ||
          isUnappliedNullaryParamEnum(ctx, expr.left);
        const rightNeedsExpected =
          (expr.right.tag === "IntToken" && !expr.right.explicitNat) ||
          isUnappliedNullaryParamEnum(ctx, expr.right);
        let lCore: CoreTerm;
        let rCore: CoreTerm;
        let eqTy: VType;
        if (leftNeedsExpected && !rightNeedsExpected) {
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
        const leftNeedsExpected =
          (expr.left.tag === "IntToken" && !expr.left.explicitNat) ||
          isUnappliedNullaryParamEnum(ctx, expr.left);
        const rightNeedsExpected =
          (expr.right.tag === "IntToken" && !expr.right.explicitNat) ||
          isUnappliedNullaryParamEnum(ctx, expr.right);
        if (leftNeedsExpected && !rightNeedsExpected) {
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

    case "Injection": {
      const p = infer(ctx, expr.proof);
      if (p.ty.tag !== "VEqType") {
        throw new OwlError(
          "Proof",
          `'injection' requires an equality proof (a === b), got '${prettyValue(ctx.env.length, p.ty, localNames(ctx))}'`,
          ctx.source,
          expr.proof.span,
        );
      }
      if (p.ty.ty.tag === "VPrimType" && p.ty.ty.kind === "Nat") {
        const lPred = extractNatPred(p.ty.left);
        const rPred = extractNatPred(p.ty.right);
        if (lPred !== null && rPred !== null && expr.fieldIndex === 0) {
          return {
            term: { tag: "Proof", kind: "Injection" },
            ty: { tag: "VEqType", ty: p.ty.ty, left: lPred, right: rPred },
          };
        }
      }
      if (
        p.ty.left.tag === "VEnumVal" &&
        p.ty.right.tag === "VEnumVal" &&
        p.ty.left.enumName === p.ty.right.enumName &&
        p.ty.left.variant === p.ty.right.variant
      ) {
        const enumName = p.ty.left.enumName;
        const variantName = p.ty.left.variant;
        const gEnum = ctx.globals.get(enumName);
        const enumDef = gEnum?.tag === "Enum" ? gEnum : ctx.enumDefs.get(enumName);
        const vDef = enumDef?.variants.find((v) => v.name === variantName);
        const fieldDef = vDef?.fields[expr.fieldIndex];
        const lField = p.ty.left.fields[expr.fieldIndex];
        const rField = p.ty.right.fields[expr.fieldIndex];
        if (enumDef && fieldDef && lField && rField) {
          const typeArgs = p.ty.ty.tag === "VEnumType" ? p.ty.ty.typeArgs : [];
          const fieldEnv = [
            ...typeArgs.slice(0, enumDef.params.length),
            ...p.ty.left.fields.slice(0, expr.fieldIndex).map((f) => f.val),
          ];
          const fieldTy = evalCore(fieldEnv, ctx.globals, fieldDef.ty);
          return {
            term: { tag: "Proof", kind: "Injection" },
            ty: { tag: "VEqType", ty: fieldTy, left: lField.val, right: rField.val },
          };
        }
      }
      throw new OwlError(
        "Proof",
        `'injection' cannot extract field #${expr.fieldIndex} from equality '${prettyValue(ctx.env.length, p.ty, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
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
  markRootParams = false,
): {
  readonly innerCtx: CheckCtx;
  readonly paramDefs: ReadonlyArray<GlobalFnParam>;
  readonly retTypeCore: CoreTerm;
  readonly retTypeVal: VType;
  readonly retSortLevel: number;
  readonly fullTypeCore: CoreTerm;
} {
  let curCtx = ctx;
  const paramDefs: GlobalFnParam[] = [];
  for (let i = 0; i < params.length; i++) {
    const p = params[i]!;
    const tyInfo = checkIsType(curCtx, p.ty);
    const isProp = tyInfo.sortLevel === 0;
    paramDefs.push({
      name: p.name,
      ty: tyInfo.term,
      isProp,
      ...(p.implicit ? { implicit: true } : {}),
    });
    if (p.span) {
      recordHover(
        curCtx,
        p.span,
        `\`\`\`owl\n(param) ${p.name}: ${formatTypeCode(curCtx, tyInfo.value)}\n\`\`\``,
        p.span,
      );
    }
    curCtx = pushLocal(
      curCtx,
      p.name,
      tyInfo.value,
      isProp,
      p.span,
      markRootParams ? { rootParamIndex: i } : undefined,
    );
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
  paramDefs: ReadonlyArray<GlobalFnParam>,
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
          if (collector && ((decl.body.tag === "RecordLit" && decl.body.spread === null) || decl.body.tag === "RecordType")) {
            const rawFields = decl.body.tag === "RecordLit" ? decl.body.fields : decl.body.fields;
            const fieldMap = new Map<string, Span>();
            for (const f of rawFields) {
              if (f.span) fieldMap.set(f.name, f.span);
            }
            collector.recordFieldSpans.set(
              recordSigKey(rawFields.map((f) => f.name)),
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

          // Split uniform parameters vs indexed arguments (explicit `decl.indices` or inferred uniform prefix)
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
                const sp = unwrapAppSpine(v.returnType);
                if (sp.head.tag !== "Var" || sp.head.name !== decl.name || sp.args.length !== decl.params.length) {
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

          let enumParamCtx = ctx;
          const enumParams: Array<{ readonly name: string; readonly ty: CoreTerm; readonly implicit?: boolean }> = [];
          const neutralParamNames: string[] = [];
          for (const p of paramDecls) {
            const pInfo = checkIsType(enumParamCtx, p.ty);
            const isProp = pInfo.sortLevel === 0;
            enumParams.push({ name: p.name, ty: pInfo.term, ...(p.implicit ? { implicit: true } : {}) });
            neutralParamNames.push(p.name);
            if (p.span) {
              recordHover(
                enumParamCtx,
                p.span,
                `\`\`\`owl\n(param) ${p.name}: ${formatTypeCode(enumParamCtx, pInfo.value)}\n\`\`\``,
                p.span,
              );
            }
            enumParamCtx = pushLocal(enumParamCtx, p.name, pInfo.value, isProp, p.span);
          }

          let enumHeaderCtx = enumParamCtx;
          const enumIndices: Array<{ readonly name: string; readonly ty: CoreTerm }> = [];
          const neutralIndexNames: string[] = [];
          for (const idxP of indexDecls) {
            const iInfo = checkIsType(enumHeaderCtx, idxP.ty);
            const isProp = iInfo.sortLevel === 0;
            enumIndices.push({ name: idxP.name, ty: iInfo.term });
            neutralIndexNames.push(idxP.name);
            if (idxP.span) {
              recordHover(
                enumHeaderCtx,
                idxP.span,
                `\`\`\`owl\n(index) ${idxP.name}: ${formatTypeCode(enumHeaderCtx, iInfo.value)}\n\`\`\``,
                idxP.span,
              );
            }
            enumHeaderCtx = pushLocal(enumHeaderCtx, idxP.name, iInfo.value, isProp, idxP.span);
          }

          let targetSortLevel = 1;
          if (decl.targetSort !== undefined) {
            const sortInf = infer(enumHeaderCtx, decl.targetSort);
            const sortVal = evalCore(enumHeaderCtx.env, ctx.globals, sortInf.term);
            if (sortVal.tag !== "VSort") {
              throw new OwlError(
                "Type",
                `Inductive target sort must be Prop or Type(...), got '${prettyValue(enumHeaderCtx.env.length, sortVal, localNames(enumHeaderCtx))}'`,
                source,
                decl.targetSort.span,
              );
            }
            targetSortLevel = sortVal.level;
          }

          const allHeaderBinders = [...enumParams, ...enumIndices];
          let typeCtorVal: Value | undefined;
          let typeCtorTy: Value | undefined;
          if (allHeaderBinders.length > 0) {
            let ctorTerm: CoreTerm = {
              tag: "EnumType",
              enumName: decl.name,
              typeArgs: allHeaderBinders.map((_, idx) => ({
                tag: "Var",
                index: allHeaderBinders.length - 1 - idx,
                debugName: allHeaderBinders[idx]!.name,
              })),
            };
            let ctorTyCore: CoreTerm = { tag: "Sort", level: targetSortLevel };
            for (let i = allHeaderBinders.length - 1; i >= 0; i--) {
              const ep = allHeaderBinders[i]!;
              ctorTerm = { tag: "Lam", name: ep.name, domain: ep.ty, body: ctorTerm };
              ctorTyCore = { tag: "Pi", name: ep.name, domain: ep.ty, codomain: ctorTyCore };
            }
            typeCtorVal = evalCore([], ctx.globals, ctorTerm);
            typeCtorTy = evalCore([], ctx.globals, ctorTyCore);
          }

          // Pre-bind enum header so recursive variants (e.g. `tail: Vec(T, m)`, `AccIntro`) elaborate cleanly
          const prelimEnumDef: GlobalEnumDef = {
            tag: "Enum",
            name: decl.name,
            params: enumParams,
            indices: enumIndices,
            sortLevel: targetSortLevel,
            variants: [],
            ...(typeCtorVal !== undefined ? { typeCtorVal } : {}),
            ...(typeCtorTy !== undefined ? { typeCtorTy } : {}),
          };
          ctx.globals.set(decl.name, prelimEnumDef);
          ctx.enumDefs.set(decl.name, prelimEnumDef);

          const seenVariants = new Set<string>();
          const variants: GlobalEnumVariant[] = [];
          const variantSpanMap = new Map<string, Span>();
          try {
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
              const rawVariantFields = [...(v.implicitParams ?? []), ...v.fields];
              let variantCtx = enumParamCtx;
              const fields: Array<{
                readonly name: string;
                readonly ty: CoreTerm;
                readonly implicit?: boolean;
                readonly isProp?: boolean;
              }> = [];
              const seenFields = new Set<string>();
              for (const f of rawVariantFields) {
                if (seenFields.has(f.name)) {
                  throw new OwlError(
                    "Type",
                    `Duplicate field '${f.name}' in variant '${decl.name}.${v.name}'`,
                    source,
                    f.span,
                  );
                }
                seenFields.add(f.name);
                const fTy = checkIsType(variantCtx, f.ty);
                if (targetSortLevel > 0 && fTy.sortLevel > targetSortLevel) {
                  throw new OwlError(
                    "Type",
                    `Universe predicativity violation: variant '${decl.name}.${v.name}' field '${f.name}' lives in sort level ${fTy.sortLevel}, exceeding inductive sort level ${targetSortLevel}`,
                    source,
                    f.span ?? v.span,
                  );
                }
                const fTyNormalized = quote(variantCtx.env.length, fTy.value);
                checkStrictlyPositive(
                  decl.name,
                  enumParams.length,
                  enumIndices.length,
                  fTyNormalized,
                  fields.length,
                  source,
                  f.span ?? v.span,
                );
                const fIsProp = fTy.sortLevel === 0;
                fields.push({
                  name: f.name,
                  ty: fTy.term,
                  ...(f.implicit ? { implicit: true } : {}),
                  ...(fIsProp ? { isProp: true } : {}),
                });
                variantCtx = pushLocal(variantCtx, f.name, fTy.value, fIsProp, f.span);
              }

              let returnIndices: CoreTerm[] | undefined;
              if (enumIndices.length > 0 && v.returnType === undefined) {
                throw new OwlError(
                  "Type",
                  `Indexed inductive variant '${decl.name}.${v.name}' must specify return type ': ${decl.name}(...)'`,
                  source,
                  v.span,
                );
              }
              if (v.returnType !== undefined) {
                const retInfo = checkIsType(variantCtx, v.returnType);
                if (
                  retInfo.value.tag !== "VEnumType" ||
                  retInfo.value.enumName !== decl.name ||
                  retInfo.value.typeArgs.length !== enumParams.length + enumIndices.length
                ) {
                  throw new OwlError(
                    "Type",
                    `Variant '${decl.name}.${v.name}' return type must be an application of '${decl.name}'`,
                    source,
                    v.returnType.span,
                  );
                }
                for (let k = 0; k < enumParams.length; k++) {
                  if (!conv(variantCtx.env.length, retInfo.value.typeArgs[k]!, enumParamCtx.env[k]!)) {
                    throw new OwlError(
                      "Type",
                      `Variant '${decl.name}.${v.name}' return type parameter #${k + 1} must match '${enumParams[k]!.name}'`,
                      source,
                      v.returnType.span,
                    );
                  }
                }
                if (enumIndices.length > 0) {
                  returnIndices = retInfo.value.typeArgs
                    .slice(enumParams.length)
                    .map((a) => quote(variantCtx.env.length, a));
                }
              }

              variants.push({
                name: v.name,
                fields,
                ...(returnIndices !== undefined ? { returnIndices } : {}),
              });
              if (v.nameSpan) {
                const hoverEnv: Value[] = [...enumParamCtx.env];
                const fieldsParts: string[] = [];
                for (let fi = 0; fi < fields.length; fi++) {
                  const fd = fields[fi]!;
                  const fv = evalCore(hoverEnv, ctx.globals, fd.ty);
                  if (!fd.implicit) {
                    fieldsParts.push(`${fd.name}: ${prettyValue(enumParamCtx.env.length + fi, fv, localNames(variantCtx))}`);
                  }
                  hoverEnv.push(makeNeutralVar(enumParamCtx.env.length + fi, fd.name, fv));
                }
                const sig = fieldsParts.length === 0 ? v.name : `${v.name}(${fieldsParts.join(", ")})`;
                recordHover(
                  ctx,
                  v.nameSpan,
                  `\`\`\`owl\n(variant) ${decl.name}.${sig}\n\`\`\``,
                  v.nameSpan,
                );
              }
            }
          } catch (enumErr) {
            ctx.globals.delete(decl.name);
            ctx.enumDefs.delete(decl.name);
            throw enumErr;
          }

          if (collector) {
            collector.enumVariantSpans.set(decl.name, variantSpanMap);
          }
          const enumDef: GlobalEnumDef = {
            tag: "Enum",
            name: decl.name,
            params: enumParams,
            indices: enumIndices,
            sortLevel: targetSortLevel,
            variants,
            ...(typeCtorVal !== undefined ? { typeCtorVal } : {}),
            ...(typeCtorTy !== undefined ? { typeCtorTy } : {}),
          };
          ctx.globals.set(decl.name, enumDef);
          ctx.enumDefs.set(decl.name, enumDef);
          declOrder.push(decl.name);
          const allHeaderNames = [...neutralParamNames, ...neutralIndexNames];
          recordHover(
            ctx,
            decl.nameSpan,
            `\`\`\`owl\nenum ${decl.name}${allHeaderNames.length > 0 ? `(${allHeaderNames.join(", ")})` : ""} { ${variants.map((v) => v.name).join(", ")} }\n\`\`\``,
            decl.nameSpan,
          );
          break;
        }

        case "FnDecl": {
          registerDeclName(decl.name, decl.nameSpan ?? decl.span);
          const header = checkParamsHeader(ctx, decl.params, decl.retType, true);
          const fnTyVal = evalCore([], ctx.globals, header.fullTypeCore);
          recordHover(
            ctx,
            decl.nameSpan,
            `\`\`\`owl\nfn ${decl.name}: ${prettyValue(0, fnTyVal, [])}\n\`\`\``,
            decl.nameSpan,
          );

          const snapshotGlobals = new Map(ctx.globals);
          const placeholderBody = wrapLambdas(header.paramDefs, { tag: "Proof", kind: "Linear" });
          // Pre-register placeholder without innerBody so recursive bodies resolve type & stay neutral during check
          const prelimFn: GlobalFnDef = {
            tag: "Fn",
            name: decl.name,
            params: header.paramDefs,
            retType: header.retTypeCore,
            fullType: header.fullTypeCore,
            body: placeholderBody,
            value: evalCore([], snapshotGlobals, placeholderBody),
            ...(header.paramDefs.length > 0 ? { recParamIndex: 0 } : {}),
            moduleGlobals: snapshotGlobals,
          };
          ctx.globals.set(decl.name, prelimFn);
          snapshotGlobals.set(decl.name, prelimFn);

          const recState: RecCheckState = {
            declName: decl.name,
            totalParams: header.paramDefs.length,
            recParamIndex: undefined,
            sawRecursiveCall: false,
          };
          const bodyCtx: CheckCtx = { ...header.innerCtx, recCheck: recState };

          if (collector) {
            declOrder.push(decl.name);
          }

          let bodyCore: CoreTerm;
          try {
            bodyCore = check(bodyCtx, decl.body, header.retTypeVal);
          } catch (fnErr) {
            if (!collector) {
              ctx.globals.delete(decl.name);
            }
            throw fnErr;
          }

          const fullBodyCore = wrapLambdas(header.paramDefs, bodyCore);
          const finalSnapshot = new Map(ctx.globals);
          const finalFnDef: GlobalFnDef = {
            tag: "Fn",
            name: decl.name,
            params: header.paramDefs,
            retType: header.retTypeCore,
            fullType: header.fullTypeCore,
            body: fullBodyCore,
            value: evalCore([], finalSnapshot, fullBodyCore),
            ...(recState.sawRecursiveCall && recState.recParamIndex !== undefined
              ? { innerBody: bodyCore, recParamIndex: recState.recParamIndex }
              : {}),
            moduleGlobals: finalSnapshot,
          };
          finalSnapshot.set(decl.name, finalFnDef);
          ctx.globals.set(decl.name, finalFnDef);
          if (!collector) {
            declOrder.push(decl.name);
          }
          break;
        }

        case "LawDecl": {
          registerDeclName(decl.name, decl.nameSpan ?? decl.span);
          const header = checkParamsHeader(ctx, decl.params, decl.goal, true);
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
          lawGlobals.set(decl.name, lawEntry);
          ctx.globals.set(decl.name, lawEntry);

          const recState: RecCheckState = {
            declName: decl.name,
            totalParams: header.paramDefs.length,
            recParamIndex: undefined,
            sawRecursiveCall: false,
          };
          const proofCtx: CheckCtx = { ...header.innerCtx, recCheck: recState };

          try {
            check(proofCtx, decl.proof, header.retTypeVal);
            laws.push({ name: decl.name, goal: header.retTypeCore });
            declOrder.push(decl.name);
            recordHover(
              ctx,
              decl.nameSpan,
              `✅ **Verified Law** \`${decl.name}\`\n\`\`\`owl\n${goalDisplay}\n\`\`\``,
              decl.nameSpan,
            );
          } catch (proofErr) {
            if (collector && proofErr instanceof OwlError) {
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
              ctx.globals.delete(decl.name);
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
