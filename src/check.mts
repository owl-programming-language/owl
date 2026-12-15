import type {
  CoreBinOpKind,
  CoreMatchCase,
  CoreTerm,
  DomainKind,
  SurfaceDecl,
  SurfaceExpr,
  SurfaceParam,
} from "./ast.mts";
import { proveDecide } from "./decide.mts";
import { OwlError, type Span } from "./errors.mts";
import { proveLinear } from "./linear.mts";
import {
  applyClosure,
  areDefinitelyDisjoint,
  buildUnivSubst,
  conv,
  dummyInstantiateRecordFields,
  evalBin,
  evalCore,
  extractNatPred,
  instantiateRecordFields,
  makeNeutralVar,
  maxFreeLevelValue,
  prettyCore,
  prettyTypeMultiLine,
  prettyValue,
  prettyValueMultiLine,
  quote,
  substUnivInCore,
  type GlobalEnumDef,
  type GlobalEnumVariant,
  type GlobalEntry,
  type GlobalEnv,
  type GlobalFnDef,
  type GlobalFnParam,
  type GlobalLawDef,
  type GlobalTypeDef,
  type Neutral,
  type Value,
  type VType,
} from "./nbe.mts";
import {
  type LevelExpr,
  addOffset,
  extractLevelParams,
  levelEq,
  levelLeq,
  levelOfSort,
  makeSortCore,
  makeVSort,
  normalizeLevel,
  piSortLevel,
  substLevel,
  unifyLevelEq,
} from "./universe.mts";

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
  readonly moduleId?: string;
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

export type BindingKind = "parameter" | "let" | "pattern" | "field" | "index" | "match";

export interface LocalBinding {
  readonly name: string;
  readonly ty: VType;
  readonly tyCore: CoreTerm;
  readonly isProp: boolean;
  readonly level: number;
  readonly defSpan?: Span;
  readonly bindingKind?: BindingKind;
  readonly rootParamIndex?: number;
  readonly subtermOfParam?: number;
  readonly subtermAppArity?: number;
}

export interface MutualCallRecord {
  readonly caller: string;
  readonly callee: string;
  readonly pairs: ReadonlyArray<{ readonly callerParam: number; readonly calleeParam: number }>;
  readonly span?: Span;
}

export interface RecCheckState {
  readonly declName: string;
  readonly totalParams: number;
  recParamIndex: number | undefined;
  sawRecursiveCall: boolean;
  readonly mutualTargets?: ReadonlyMap<string, number>;
  readonly mutualCalls?: MutualCallRecord[];
}

export interface CheckCtx {
  readonly moduleId: string;
  readonly globals: Map<string, GlobalEntry>;
  readonly enumDefs: Map<string, GlobalEnumDef>;
  readonly modules: ReadonlyMap<string, ImportedModuleInfo>;
  readonly locals: ReadonlyArray<LocalBinding>;
  readonly env: ReadonlyArray<Value>;
  readonly source: string;
  readonly univParams?: ReadonlySet<string>;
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

let anonModuleCounter = 0;

function emptyCtx(
  source: string,
  collector?: AnalysisCollector,
  modules: ReadonlyMap<string, ImportedModuleInfo> = new Map(),
  moduleId?: string,
): CheckCtx {
  const resolvedId = moduleId ?? `anon#${++anonModuleCounter}`;
  return {
    moduleId: resolvedId,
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
  provenance?: {
    readonly rootParamIndex?: number;
    readonly subtermOfParam?: number;
    readonly subtermAppArity?: number;
    readonly kind?: BindingKind;
  },
): CheckCtx {
  const level = ctx.env.length;
  const tyCore = quote(level, ty);
  const fresh = makeNeutralVar(level, name, ty);
  return {
    moduleId: ctx.moduleId,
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
        ...(provenance?.kind !== undefined ? { bindingKind: provenance.kind } : {}),
        ...(provenance?.rootParamIndex !== undefined ? { rootParamIndex: provenance.rootParamIndex } : {}),
        ...(provenance?.subtermOfParam !== undefined ? { subtermOfParam: provenance.subtermOfParam } : {}),
        ...(provenance?.subtermAppArity !== undefined ? { subtermAppArity: provenance.subtermAppArity } : {}),
      },
    ],
    env: [...ctx.env, fresh],
    source: ctx.source,
    ...(ctx.univParams !== undefined ? { univParams: ctx.univParams } : {}),
    ...(ctx.collector !== undefined ? { collector: ctx.collector } : {}),
    ...(ctx.recCheck !== undefined ? { recCheck: ctx.recCheck } : {}),
  };
}

function withUnivParams(ctx: CheckCtx, univParams?: ReadonlySet<string>): CheckCtx {
  return {
    ...ctx,
    ...(univParams !== undefined ? { univParams } : {}),
  };
}

function validateUnivParams(
  params: ReadonlyArray<string> | undefined,
  source: string,
  span?: Span,
): ReadonlySet<string> | undefined {
  if (!params || params.length === 0) {
    return undefined;
  }
  const seen = new Set<string>();
  for (const p of params) {
    if (seen.has(p)) {
      throw new OwlError("Type", `Duplicate universe parameter '${p}'`, source, span);
    }
    seen.add(p);
  }
  return seen;
}

function checkLevelSafeIntegers(expr: LevelExpr, ctx: CheckCtx, span?: Span): void {
  switch (expr.tag) {
    case "Lit":
      if (!Number.isSafeInteger(expr.value) || expr.value < 0) {
        throw new OwlError("Type", `Universe level '${expr.value}' exceeds exact integer range`, ctx.source, span);
      }
      return;
    case "Add":
      if (!Number.isSafeInteger(expr.offset) || expr.offset < 0) {
        throw new OwlError("Type", `Universe level offset '${expr.offset}' exceeds exact integer range`, ctx.source, span);
      }
      checkLevelSafeIntegers(expr.inner, ctx, span);
      return;
    case "Max":
    case "IMax":
      checkLevelSafeIntegers(expr.left, ctx, span);
      checkLevelSafeIntegers(expr.right, ctx, span);
      return;
    case "Param":
      return;
  }
}

function validateLevelExpr(ctx: CheckCtx, expr: LevelExpr, span?: Span): LevelExpr {
  checkLevelSafeIntegers(expr, ctx, span);
  const used = new Set<string>();
  extractLevelParams(expr, used);
  for (const name of used) {
    if (!ctx.univParams?.has(name)) {
      throw new OwlError(
        "Type",
        `Unbound universe level parameter '${name}'`,
        ctx.source,
        span,
      );
    }
  }
  return normalizeLevel(expr);
}

function isZeroLevel(expr: LevelExpr): boolean {
  const n = normalizeLevel(expr);
  return n.tag === "Lit" && n.value === 0;
}

function localNames(ctx: CheckCtx): string[] {
  return ctx.locals.filter((l) => l.level >= 0).map((l) => l.name);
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

function hooBlock(code: string): string {
  return `\`\`\`hoo\n${code}\n\`\`\``;
}

function formatUnivSuffix(univParams?: ReadonlyArray<string>): string {
  return univParams && univParams.length > 0 ? `@{${univParams.join(", ")}}` : "";
}

function formatCallableParamsAndBinders(
  univParams: ReadonlyArray<string> | undefined,
  params: ReadonlyArray<GlobalFnParam>,
): { readonly head: string; readonly bodyNames: string[] } {
  const implParts: string[] = [];
  const explParts: string[] = [];
  const bodyNames: string[] = [];
  for (const p of params) {
    const tyStr = prettyCore(p.ty, bodyNames);
    if (p.implicit) {
      implParts.push(`${p.name}: ${tyStr}`);
    } else {
      explParts.push(`${p.name}: ${tyStr}`);
    }
    bodyNames.push(p.name);
  }
  const uSuffix = formatUnivSuffix(univParams);
  const implStr = implParts.length > 0 ? `{${implParts.join(", ")}}` : "";
  const explStr = `(${explParts.join(", ")})`;
  const multilineExpl =
    explParts.length >= 2 && `${uSuffix}${implStr}${explStr}`.length > 68
      ? `(\n  ${explParts.join(",\n  ")},\n)`
      : explStr;
  return { head: `${uSuffix}${implStr}${multilineExpl}`, bodyNames };
}

function formatTypeAliasHover(name: string, def: GlobalTypeDef): string {
  const uSuffix = formatUnivSuffix(def.univParams);
  if (def.fullTerm) {
    let cur = def.fullTerm;
    const paramParts: string[] = [];
    const names: string[] = [];
    while (cur.tag === "Lam") {
      paramParts.push(`${cur.name}: ${prettyCore(cur.domain, names)}`);
      names.push(cur.name);
      cur = cur.body;
    }
    const paramStr = paramParts.length > 0 ? `(${paramParts.join(", ")})` : "";
    const bodyStr = prettyTypeMultiLine(cur, names);
    return hooBlock(`type ${name}${uSuffix}${paramStr} = ${bodyStr}`);
  }
  return hooBlock(`type ${name}${uSuffix} = ${prettyValueMultiLine(0, def.value, [])}`);
}

function formatEnumHover(def: GlobalEnumDef): string {
  const isInductive =
    def.indices.length > 0 ||
    (def.univParams?.length ?? 0) > 0 ||
    def.variants.some((v) => v.fields.some((f) => mentionsAnyInductive(new Set([def.name]), f.ty)));
  const kw = isInductive ? "inductive" : "enum";
  const uSuffix = formatUnivSuffix(def.univParams);
  const headerNames: string[] = [];
  const headerParts: string[] = [];
  for (const p of def.params) {
    headerParts.push(`${p.name}: ${prettyCore(p.ty, headerNames)}`);
    headerNames.push(p.name);
  }
  for (const idx of def.indices) {
    headerParts.push(`${idx.name}: ${prettyCore(idx.ty, headerNames)}`);
    headerNames.push(idx.name);
  }
  const headerParams = headerParts.length > 0 ? `(${headerParts.join(", ")})` : "";
  const sortExpr = def.sortLevelExpr ?? { tag: "Lit" as const, value: def.sortLevel };
  const isDefaultSort = sortExpr.tag === "Lit" && sortExpr.value === 1;
  const sortSuffix = isDefaultSort ? "" : ` : ${prettyCore(makeSortCore(sortExpr), [])}`;

  const paramNamesOnly = def.params.map((p) => p.name);
  const maxShow = 10;
  const shown = def.variants.slice(0, maxShow).map((v) => {
    const fNames = [...paramNamesOnly];
    const implF: string[] = [];
    const explF: string[] = [];
    for (const f of v.fields) {
      const fTyStr = prettyCore(f.ty, fNames);
      if (f.implicit) {
        implF.push(`${f.name}: ${fTyStr}`);
      } else {
        explF.push(`${f.name}: ${fTyStr}`);
      }
      fNames.push(f.name);
    }
    const implStr = implF.length > 0 ? ` {${implF.join(", ")}}` : "";
    const explStr = explF.length > 0 ? `(${explF.join(", ")})` : "";
    const retStr =
      v.returnIndices && v.returnIndices.length > 0
        ? ` : ${def.name}(${[...paramNamesOnly, ...v.returnIndices.map((ri) => prettyCore(ri, fNames))].join(", ")})`
        : "";
    return `  ${v.name}${implStr}${explStr}${retStr},`;
  });
  if (def.variants.length > maxShow) {
    shown.push(`  // ... ${def.variants.length - maxShow} more`);
  }
  return hooBlock(`${kw} ${def.name}${uSuffix}${headerParams}${sortSuffix} {\n${shown.join("\n")}\n}`);
}

function formatFnHover(name: string, def: GlobalFnDef): string {
  const { head, bodyNames } = formatCallableParamsAndBinders(def.univParams, def.params);
  const retStr = prettyCore(def.retType, bodyNames);
  return hooBlock(`fn ${name}${head} -> ${retStr}`);
}

function formatLawHover(
  name: string,
  univParams: ReadonlyArray<string> | undefined,
  params: ReadonlyArray<GlobalFnParam>,
  goalCore: CoreTerm,
  badge?: "verified" | "failed",
): string {
  const { head, bodyNames } = formatCallableParamsAndBinders(univParams, params);
  const goalStr = prettyCore(goalCore, bodyNames);
  const sig = hooBlock(`law ${name}${head} : ${goalStr}`);
  if (badge === "verified") {
    return `${sig}\n\n✅ *Verified Law*`;
  }
  if (badge === "failed") {
    return `${sig}\n\n❌ *Proof Failed*`;
  }
  return sig;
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
    .map((b) => `//   ${b.name} : ${formatTypeCode(ctx, b.ty)}`);
  const goalStr = formatTypeCode(ctx, goal);
  const lines = [
    ...(hyps.length > 0 ? ["// Hypotheses:", ...hyps, ""] : ["// Hypotheses: (none)", ""]),
    "// ⊢ Goal:",
    goalStr,
  ];
  const md = [
    hooBlock(lines.join("\n")),
    "",
    `*Proof State* (\`${tacticLabel}\`)`,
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

function resolveEnumDef(
  ctx: CheckCtx,
  enumName: string,
  enumId?: string,
): GlobalEnumDef | undefined {
  if (enumId !== undefined) {
    const byId = ctx.enumDefs.get(enumId);
    if (byId) return byId;
  }
  const gEnum = ctx.globals.get(enumName);
  if (gEnum?.tag === "Enum") {
    return gEnum;
  }
  return ctx.enumDefs.get(enumName);
}

function isTypeValue(val: Value): boolean {
  switch (val.tag) {
    case "VSort":
    case "VPrimType":
    case "VEnumType":
    case "VRecordType":
    case "VEqType":
    case "VPi":
      return true;
    case "VNeutral":
      return val.ty === null || val.ty.tag === "VSort";
    default:
      return false;
  }
}

function inferNeutralValueType(ctx: CheckCtx, val: Value): VType | null {
  if (val.tag !== "VNeutral") return null;
  if (val.neu.tag === "NVar") {
    return ctx.locals[val.neu.level]?.ty ?? val.ty;
  }
  if (val.ty !== null) {
    return val.ty;
  }
  if (val.neu.tag === "NBin") {
    const op = val.neu.op;
    if (op === "+" || op === "-" || op === "*" || op === "/" || op === "%") {
      return {
        tag: "VPrimType",
        kind: val.neu.domainKind === "Nat" || val.neu.domainKind === "Int" || val.neu.domainKind === "String"
          ? val.neu.domainKind
          : "Nat",
      };
    }
    return { tag: "VPrimType", kind: "Bool" };
  }
  if (val.neu.tag === "NUnary") {
    return { tag: "VPrimType", kind: val.neu.op === "!" ? "Bool" : "Int" };
  }
  if (val.neu.tag === "NIf") {
    try {
      const thenVal = evalCore(val.neu.env, val.neu.globals, val.neu.thenBranch);
      const elseVal = evalCore(val.neu.env, val.neu.globals, val.neu.elseBranch);
      if (isTypeValue(thenVal) && isTypeValue(elseVal)) {
        const l1 = typeOfTypeLevel(ctx, thenVal);
        const l2 = typeOfTypeLevel(ctx, elseVal);
        return makeVSort(normalizeLevel({ tag: "Max", left: l1, right: l2 }));
      }
    } catch {
      return null;
    }
  }
  if (val.neu.tag === "NMatch") {
    const matchNeu = val.neu;
    try {
      let maxLevel: LevelExpr | null = null;
      for (const c of matchNeu.cases) {
        const branchVars = c.bindings.map((b, idx) => makeNeutralVar(c.env.length + idx, b, null));
        const bodyVal = evalCore([...c.env, ...branchVars], matchNeu.globals, c.body);
        if (!isTypeValue(bodyVal)) return null;
        const lvl = typeOfTypeLevel(ctx, bodyVal);
        maxLevel = maxLevel ? normalizeLevel({ tag: "Max", left: maxLevel, right: lvl }) : lvl;
      }
      if (maxLevel !== null) return makeVSort(maxLevel);
    } catch {
      return null;
    }
  }
  return null;
}

function verifySynthesizedImplicitArg(
  ctx: CheckCtx,
  paramName: string,
  expectedDom: VType,
  val: Value,
  span?: Span,
): void {
  if (expectedDom.tag === "VSort") {
    if (!isTypeValue(val)) {
      throw new OwlError(
        "Type",
        `Implicit type parameter '${paramName}' expects '${prettyValue(ctx.env.length, expectedDom, localNames(ctx))}', got non-type '${prettyValue(ctx.env.length, val, localNames(ctx))}'`,
        ctx.source,
        span,
      );
    }
    if (val.tag === "VNeutral") {
      const neuTy = inferNeutralValueType(ctx, val);
      if (neuTy && neuTy.tag !== "VSort") {
        throw new OwlError(
          "Type",
          `Implicit type parameter '${paramName}' expects '${prettyValue(ctx.env.length, expectedDom, localNames(ctx))}', got '${prettyValue(ctx.env.length, val, localNames(ctx))}' of type '${prettyValue(ctx.env.length, neuTy, localNames(ctx))}'`,
          ctx.source,
          span,
        );
      }
      if (neuTy?.tag === "VSort" && !isSubType(ctx.env.length, neuTy, expectedDom)) {
        throw new OwlError(
          "Type",
          `Universe mismatch for implicit parameter '${paramName}':\n  Expected: ${prettyValue(ctx.env.length, expectedDom, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, neuTy, localNames(ctx))}`,
          ctx.source,
          span,
        );
      }
      return;
    }
    const actualSort = makeVSort(typeOfTypeLevel(ctx, val));
    if (!isSubType(ctx.env.length, actualSort, expectedDom)) {
      throw new OwlError(
        "Type",
        `Universe mismatch for implicit parameter '${paramName}':\n  Expected: ${prettyValue(ctx.env.length, expectedDom, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, actualSort, localNames(ctx))}`,
        ctx.source,
        span,
      );
    }
    return;
  }

  let actualTy: VType | null = null;
  if (val.tag === "VNat") actualTy = { tag: "VPrimType", kind: "Nat" };
  else if (val.tag === "VInt") actualTy = { tag: "VPrimType", kind: "Int" };
  else if (val.tag === "VBool") actualTy = { tag: "VPrimType", kind: "Bool" };
  else if (val.tag === "VString") actualTy = { tag: "VPrimType", kind: "String" };
  else if (val.tag === "VUnit") actualTy = { tag: "VPrimType", kind: "Unit" };
  else if (val.tag === "VNeutral") actualTy = inferNeutralValueType(ctx, val);
  else if (val.tag === "VEnumVal") {
    if (
      expectedDom.tag === "VEnumType" &&
      (val.enumId ?? val.enumName) !== (expectedDom.enumId ?? expectedDom.enumName)
    ) {
      throw new OwlError(
        "Type",
        `Type mismatch for implicit parameter '${paramName}': expected enum '${expectedDom.enumName}', got '${val.enumName}'`,
        ctx.source,
        span,
      );
    }
  }
  if (actualTy && !isSubType(ctx.env.length, actualTy, expectedDom)) {
    throw new OwlError(
      "Type",
      `Type mismatch for implicit parameter '${paramName}':\n  Expected: ${prettyValue(ctx.env.length, expectedDom, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, actualTy, localNames(ctx))}`,
      ctx.source,
      span,
    );
  }
}

function isSortFamilyType(val: VType, depth: number): boolean {
  if (val.tag === "VSort") {
    return true;
  }
  if (val.tag === "VPi") {
    const fresh = makeNeutralVar(depth, val.name, val.domain);
    return isSortFamilyType(applyClosure(val.codomain, fresh), depth + 1);
  }
  return false;
}

function isPropType(ctx: CheckCtx, ty: VType): boolean {
  return isZeroLevel(typeOfTypeLevel(ctx, ty));
}

function decidableEqVisitedKey(ctx: CheckCtx, ed: GlobalEnumDef, ty: Extract<VType, { tag: "VEnumType" }>): string {
  const argKeys: string[] = [];
  for (const a of ty.typeArgs) {
    try {
      const core = quote(ctx.env.length, a);
      argKeys.push(JSON.stringify(core, (_k, v) => (typeof v === "bigint" ? `${v}n` : v)));
    } catch {
      argKeys.push(a.tag);
    }
  }
  const univKey = ty.univArgs
    ? JSON.stringify(ty.univArgs, (_k, v) => (typeof v === "bigint" ? `${v}n` : v))
    : "";
  return `${ed.enumId ?? ed.name}<${argKeys.join(",")}>${univKey}`;
}

function isDecidableEqDataType(
  ctx: CheckCtx,
  ty: VType,
  visited = new Set<string>(),
  depth = ctx.env.length,
): boolean {
  if (ty.tag === "VPrimType") {
    return true;
  }
  if (ty.tag === "VRecordType") {
    if (isPropType(ctx, ty)) {
      return false;
    }
    const evalEnv = [...ty.env];
    let curCtx = ctx;
    for (let i = 0; i < ty.fields.length; i++) {
      const f = ty.fields[i]!;
      const fVal = evalCore(evalEnv, ty.globals, f.ty);
      const propF = Boolean(f.isProp) || isPropType(curCtx, fVal);
      if (!propF) {
        if (
          f.ty.tag === "Sort" ||
          isSortFamilyType(fVal, depth + i) ||
          !isDecidableEqDataType(curCtx, fVal, visited, depth + i)
        ) {
          return false;
        }
      }
      evalEnv.push(makeNeutralVar(curCtx.env.length, f.name, fVal));
      curCtx = pushLocal(curCtx, f.name, fVal, propF);
    }
    return true;
  }
  if (ty.tag === "VEnumType") {
    if (ty.isProp || isPropType(ctx, ty)) {
      return false;
    }
    const ed = resolveEnumDef(ctx, ty.enumName, ty.enumId);
    if (!ed) {
      return false;
    }
    const key = decidableEqVisitedKey(ctx, ed, ty);
    if (visited.has(key)) {
      return true;
    }
    const nextVisited = new Set(visited);
    nextVisited.add(key);
    const enumGlobals = ed.moduleGlobals ?? ctx.globals;
    const uSubst = buildUnivSubst(ed.univParams, ty.univArgs);
    const substU = (core: CoreTerm): CoreTerm => (uSubst ? substUnivInCore(core, uSubst) : core);

    const paramEnv: Value[] = [];
    for (let i = 0; i < ed.params.length; i++) {
      const p = ed.params[i]!;
      const pDom = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(paramEnv, enumGlobals, substU(p.ty));
      if ((p.ty.tag === "Sort" || pDom.tag === "VSort") && i < ty.typeArgs.length) {
        if (!isDecidableEqDataType(ctx, ty.typeArgs[i]!, nextVisited, depth)) {
          return false;
        }
      }
      paramEnv.push(ty.typeArgs[i] ?? makeNeutralVar(depth + i, p.name, pDom));
    }

    for (const v of ed.variants) {
      const fEnv = [...paramEnv];
      let curCtx = ctx;
      for (let fi = 0; fi < v.fields.length; fi++) {
        const f = v.fields[fi]!;
        const fVal = evalCore(fEnv, enumGlobals, substU(f.ty));
        const propF = Boolean(f.isProp) || isPropType(curCtx, fVal);
        if (!propF) {
          if (
            f.ty.tag === "Sort" ||
            isSortFamilyType(fVal, curCtx.env.length) ||
            !isDecidableEqDataType(curCtx, fVal, nextVisited, curCtx.env.length)
          ) {
            return false;
          }
        }
        fEnv.push(makeNeutralVar(curCtx.env.length, f.name, fVal));
        curCtx = pushLocal(curCtx, f.name, fVal, propF);
      }
    }
    return true;
  }
  return false;
}

function typeOfTypeLevel(ctx: CheckCtx, ty: VType): LevelExpr {
  switch (ty.tag) {
    case "VSort":
      return addOffset(levelOfSort(ty), 1);
    case "VPrimType":
      return { tag: "Lit", value: 1 };
    case "VEnumType": {
      const enumDef = resolveEnumDef(ctx, ty.enumName, ty.enumId);
      if (!enumDef) return { tag: "Lit", value: 1 };
      const base = enumDef.sortLevelExpr ?? { tag: "Lit" as const, value: enumDef.sortLevel };
      const uSubst = buildUnivSubst(enumDef.univParams, ty.univArgs);
      return uSubst ? substLevel(base, uSubst) : normalizeLevel(base);
    }
    case "VRecordType": {
      if (ty.fields.length === 0) return { tag: "Lit", value: 1 };
      const env = [...ty.env];
      let nextCtx = ctx;
      let accSort: LevelExpr | null = null;
      let allProp = true;
      for (let i = 0; i < ty.fields.length; i++) {
        const f = ty.fields[i]!;
        const fVal = evalCore(env, ty.globals, f.ty);
        const fSort = typeOfTypeLevel(nextCtx, fVal);
        const fIsProp = isZeroLevel(fSort);
        if (!fIsProp) {
          allProp = false;
        }
        accSort = accSort === null ? fSort : normalizeLevel({ tag: "Max", left: accSort, right: fSort });
        const level = nextCtx.env.length;
        env.push(makeNeutralVar(level, f.name, fVal));
        nextCtx = pushLocal(nextCtx, f.name, fVal, fIsProp);
      }
      return allProp ? { tag: "Lit", value: 0 } : (accSort ?? { tag: "Lit", value: 1 });
    }
    case "VEqType":
      return { tag: "Lit", value: 0 };
    case "VPi": {
      const cod = applyClosure(ty.codomain, makeNeutralVar(ctx.env.length, ty.name, ty.domain));
      const domLevel = typeOfTypeLevel(ctx, ty.domain);
      const nextCtx = pushLocal(ctx, ty.name, ty.domain, isZeroLevel(domLevel));
      const codLevel = typeOfTypeLevel(nextCtx, cod);
      return piSortLevel(domLevel, codLevel);
    }
    default:
      if (ty.tag === "VNeutral") {
        const neuTy = inferNeutralValueType(ctx, ty);
        if (neuTy?.tag === "VSort") {
          return levelOfSort(neuTy);
        }
      }
      return { tag: "Lit", value: 1 };
  }
}

function isSubType(depth: number, actual: VType, expected: VType): boolean {
  if (conv(depth, actual, expected)) {
    return true;
  }
  if (actual.tag === "VSort" && expected.tag === "VSort") {
    const la = levelOfSort(actual);
    const le = levelOfSort(expected);
    return levelLeq({ tag: "Lit", value: 1 }, la) && levelLeq(la, le);
  }
  if (actual.tag === "VPi" && expected.tag === "VPi") {
    if (!conv(depth, actual.domain, expected.domain)) {
      return false;
    }
    const fresh = makeNeutralVar(depth, actual.name, actual.domain);
    return isSubType(depth + 1, applyClosure(actual.codomain, fresh), applyClosure(expected.codomain, fresh));
  }
  return false;
}

function isCompatibleWithMeta(
  depth: number,
  pattern: VType,
  actual: VType,
  metaLevels: ReadonlySet<number>,
): boolean {
  if (pattern.tag === "VNeutral" && pattern.neu.tag === "NVar" && metaLevels.has(pattern.neu.level)) {
    return true;
  }
  if (actual.tag === "VNeutral" && actual.neu.tag === "NVar" && metaLevels.has(actual.neu.level)) {
    return true;
  }
  if (conv(depth, pattern, actual)) {
    return true;
  }
  switch (pattern.tag) {
    case "VSort":
      return actual.tag === "VSort";
    case "VPrimType":
      return actual.tag === "VPrimType" && pattern.kind === actual.kind;
    case "VProof":
      return actual.tag === "VProof";
    case "VEqType":
      return (
        actual.tag === "VEqType" &&
        isCompatibleWithMeta(depth, pattern.ty, actual.ty, metaLevels) &&
        isCompatibleWithMeta(depth, pattern.left, actual.left, metaLevels) &&
        isCompatibleWithMeta(depth, pattern.right, actual.right, metaLevels)
      );
    case "VEnumType": {
      if (actual.tag !== "VEnumType") return false;
      if ((pattern.enumId ?? pattern.enumName) !== (actual.enumId ?? actual.enumName)) return false;
      if (pattern.typeArgs.length !== actual.typeArgs.length) return false;
      for (let i = 0; i < pattern.typeArgs.length; i++) {
        if (!isCompatibleWithMeta(depth, pattern.typeArgs[i]!, actual.typeArgs[i]!, metaLevels)) {
          return false;
        }
      }
      return true;
    }
    case "VPi": {
      if (actual.tag !== "VPi") return false;
      if (!isCompatibleWithMeta(depth, pattern.domain, actual.domain, metaLevels)) return false;
      const fresh = makeNeutralVar(depth, pattern.name, pattern.domain);
      return isCompatibleWithMeta(
        depth + 1,
        applyClosure(pattern.codomain, fresh),
        applyClosure(actual.codomain, fresh),
        metaLevels,
      );
    }
    case "VRecordType": {
      if (actual.tag !== "VRecordType") return false;
      const pf = dummyInstantiateRecordFields(pattern, depth);
      const af = dummyInstantiateRecordFields(actual, depth);
      if (pf.length !== af.length) return false;
      for (let i = 0; i < pf.length; i++) {
        if (pf[i]!.name !== af[i]!.name) return false;
        if (!isCompatibleWithMeta(depth + i + 1, pf[i]!.ty, af[i]!.ty, metaLevels)) return false;
      }
      return true;
    }
    default:
      if (mentionsMetaVar(pattern, metaLevels) || mentionsMetaVar(actual, metaLevels)) {
        return pattern.tag === actual.tag;
      }
      return false;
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
): { readonly term: CoreTerm; readonly value: VType; readonly sortExpr: LevelExpr; readonly sortLevel: number } {
  if ((expr.tag === "RecordLit" && expr.spread === null) || expr.tag === "RecordType") {
    const rawFields =
      expr.tag === "RecordLit"
        ? expr.fields.map((f) => ({ name: f.name, tyExpr: f.val, span: f.span }))
        : expr.fields.map((f) => ({ name: f.name, tyExpr: f.ty, span: f.span }));
    const fields: Array<{ readonly name: string; readonly ty: CoreTerm; readonly isProp?: boolean }> = [];
    const seen = new Set<string>();
    let curCtx = ctx;
    let accSort: LevelExpr | null = null;
    let allProp = rawFields.length > 0;
    for (const f of rawFields) {
      if (seen.has(f.name)) {
        throw new OwlError("Type", `Duplicate field '${f.name}' in record type`, ctx.source, f.span);
      }
      seen.add(f.name);
      const res = checkIsType(curCtx, f.tyExpr);
      const fieldIsProp = isZeroLevel(res.sortExpr);
      if (!fieldIsProp) {
        allProp = false;
      }
      accSort = accSort === null ? res.sortExpr : normalizeLevel({ tag: "Max", left: accSort, right: res.sortExpr });
      fields.push({ name: f.name, ty: res.term, ...(fieldIsProp ? { isProp: true } : {}) });
      if (f.span) {
        recordHover(
          curCtx,
          f.span,
          hooBlock(`(field) ${f.name}: ${prettyValue(curCtx.env.length, res.value, localNames(curCtx))}`),
          f.span,
        );
      }
      curCtx = pushLocal(curCtx, f.name, res.value, fieldIsProp, f.span, { kind: "field" });
    }
    const term: CoreTerm = { tag: "RecordType", fields };
    const value = evalCore(ctx.env, ctx.globals, term);
    const sortExpr: LevelExpr =
      rawFields.length === 0 ? { tag: "Lit", value: 1 } : allProp ? { tag: "Lit", value: 0 } : (accSort ?? { tag: "Lit", value: 1 });
    return { term, value, sortExpr, sortLevel: sortExpr.tag === "Lit" ? sortExpr.value : 1 };
  }

  const res = infer(ctx, expr);
  if (res.ty.tag === "VSort") {
    const value = evalCore(ctx.env, ctx.globals, res.term);
    const sortExpr = levelOfSort(res.ty);
    return { term: res.term, value, sortExpr, sortLevel: sortExpr.tag === "Lit" ? sortExpr.value : 1 };
  }

  if (res.ty.tag === "VPrimType" && res.ty.kind === "Bool") {
    const lifted: CoreTerm = {
      tag: "EqType",
      ty: { tag: "PrimType", kind: "Bool" },
      left: res.term,
      right: { tag: "Lit", lit: { tag: "Bool", value: true } },
    };
    const value = evalCore(ctx.env, ctx.globals, lifted);
    return { term: lifted, value, sortExpr: { tag: "Lit", value: 0 }, sortLevel: 0 };
  }

  throw new OwlError(
    "Type",
    `Expected a Type or Prop, but '${prettyValue(ctx.env.length, res.ty, localNames(ctx))}' is not a type`,
    ctx.source,
    expr.span,
  );
}

function isDefinitelyContradictory(ctx: CheckCtx, eqTy: Value): string | null {
  if (eqTy.tag !== "VEqType") {
    return null;
  }
  if (isPropType(ctx, eqTy.ty)) {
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
    left.isData === true &&
    right.isData === true &&
    (left.enumId ?? left.enumName) === (right.enumId ?? right.enumName) &&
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
            ...(target.enumId !== undefined ? { enumId: target.enumId } : {}),
            ...(target.univArgs !== undefined ? { univArgs: target.univArgs } : {}),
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
          ...f,
          val: replaceQuotedTerm(f.val, from, to),
          ...(f.proofTy ? { proofTy: replaceQuotedTerm(f.proofTy, from, to) } : {}),
        })),
      };
    case "EnumVal":
      return {
        tag: "EnumVal",
        enumName: target.enumName,
        ...(target.enumId !== undefined ? { enumId: target.enumId } : {}),
        ...(target.univArgs ? { univArgs: target.univArgs } : {}),
        ...(target.typeArgs
          ? { typeArgs: target.typeArgs.map((a) => replaceQuotedTerm(a, from, to)) }
          : {}),
        variant: target.variant,
        fields: target.fields.map((f) => ({
          ...f,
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

function shiftCoreTermChecked(term: CoreTerm | undefined, delta: number, cutoff = 0): CoreTerm | undefined {
  if (!term || delta === 0) return term;
  switch (term.tag) {
    case "Var":
      return term.index >= cutoff ? { ...term, index: term.index + delta } : term;
    case "Global":
    case "Sort":
    case "PrimType":
    case "Lit":
    case "Refl":
    case "Proof":
      return term;
    case "Pi":
      return {
        ...term,
        domain: shiftCoreTermChecked(term.domain, delta, cutoff)!,
        codomain: shiftCoreTermChecked(term.codomain, delta, cutoff + 1)!,
      };
    case "Lam":
      return {
        ...term,
        domain: shiftCoreTermChecked(term.domain, delta, cutoff)!,
        body: shiftCoreTermChecked(term.body, delta, cutoff + 1)!,
      };
    case "App":
      return {
        ...term,
        fn: shiftCoreTermChecked(term.fn, delta, cutoff)!,
        arg: shiftCoreTermChecked(term.arg, delta, cutoff)!,
      };
    case "Let":
      return {
        ...term,
        ty: shiftCoreTermChecked(term.ty, delta, cutoff)!,
        val: shiftCoreTermChecked(term.val, delta, cutoff)!,
        body: shiftCoreTermChecked(term.body, delta, cutoff + 1)!,
      };
    case "If":
      return {
        ...term,
        cond: shiftCoreTermChecked(term.cond, delta, cutoff)!,
        thenBranch: shiftCoreTermChecked(term.thenBranch, delta, cutoff)!,
        elseBranch: shiftCoreTermChecked(term.elseBranch, delta, cutoff)!,
      };
    case "RecordType":
      return {
        ...term,
        fields: term.fields.map((f, j) => ({
          ...f,
          ty: shiftCoreTermChecked(f.ty, delta, cutoff + j)!,
        })),
      };
    case "RecordLit":
      return {
        ...term,
        fields: term.fields.map((f) => ({
          ...f,
          val: shiftCoreTermChecked(f.val, delta, cutoff)!,
          ...(f.proofTy ? { proofTy: shiftCoreTermChecked(f.proofTy, delta, cutoff)! } : {}),
        })),
      };
    case "Field":
      return { ...term, target: shiftCoreTermChecked(term.target, delta, cutoff)! };
    case "EnumType":
      return {
        ...term,
        ...(term.typeArgs ? { typeArgs: term.typeArgs.map((a) => shiftCoreTermChecked(a, delta, cutoff)!) } : {}),
      };
    case "EnumVal":
      return {
        ...term,
        ...(term.typeArgs ? { typeArgs: term.typeArgs.map((a) => shiftCoreTermChecked(a, delta, cutoff)!) } : {}),
        fields: term.fields.map((f) => ({
          ...f,
          val: shiftCoreTermChecked(f.val, delta, cutoff)!,
        })),
      };
    case "Match":
      return {
        ...term,
        ...(term.typeArgs ? { typeArgs: term.typeArgs.map((a) => shiftCoreTermChecked(a, delta, cutoff)!) } : {}),
        scrutinee: shiftCoreTermChecked(term.scrutinee, delta, cutoff)!,
        cases: term.cases.map((c) => ({
          ...c,
          body: shiftCoreTermChecked(c.body, delta, cutoff + c.bindings.length)!,
        })),
      };
    case "Unary":
      return { ...term, expr: shiftCoreTermChecked(term.expr, delta, cutoff)! };
    case "Bin":
      return {
        ...term,
        left: shiftCoreTermChecked(term.left, delta, cutoff)!,
        right: shiftCoreTermChecked(term.right, delta, cutoff)!,
      };
    case "EqType":
      return {
        ...term,
        ty: shiftCoreTermChecked(term.ty, delta, cutoff)!,
        left: shiftCoreTermChecked(term.left, delta, cutoff)!,
        right: shiftCoreTermChecked(term.right, delta, cutoff)!,
      };
  }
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
        hooBlock(`(parameter) ${expr.param}: ${formatTypeCode(ctx, expected.domain)}`),
        paramDefSpan,
      );
    }
    const nextCtx = pushLocal(ctx, expr.param, expected.domain, domIsProp, paramDefSpan, { kind: "parameter" });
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
        hooBlock(`(let) ${expr.name}: ${formatTypeCode(ctx, valTy)}`),
        expr.nameSpan,
      );
    }
    const nextCtx: CheckCtx = {
      moduleId: ctx.moduleId,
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
          bindingKind: "let",
          ...(expr.nameSpan !== undefined ? { defSpan: expr.nameSpan } : {}),
        },
      ],
      env: [...ctx.env, valVal],
      source: ctx.source,
      ...(ctx.univParams !== undefined ? { univParams: ctx.univParams } : {}),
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
    let baseType: VType | null = null;
    let baseFields: ReadonlyArray<{ readonly name: string; readonly ty: VType; readonly isProp: boolean }> = [];
    if (expr.spread !== null) {
      const base = infer(ctx, expr.spread);
      const baseVal = evalCore(ctx.env, ctx.globals, base.term);
      baseFields = unwrapRecordType(ctx, base.ty, baseVal, expr.spread.span);
      baseTerm = base.term;
      baseType = base.ty;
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
    const outFields: Array<{
      readonly name: string;
      readonly val: CoreTerm;
      readonly proofTy?: CoreTerm;
      readonly erased?: boolean;
      readonly typeErased?: boolean;
    }> = [];
    const inheritedFlags: boolean[] = [];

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
            hooBlock(`(field) ${ef.name}: ${prettyValue(ctx.env.length, expFieldTy, localNames(ctx))}`),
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
        inheritedFlags.push(true);
      }
      if (ov) inheritedFlags.push(false);
      const fieldVal = evalCore(ctx.env, ctx.globals, fieldCore);
      prevVals.push(fieldVal);
      const isPropErased = Boolean(ef.isProp) || isPropType(ctx, expFieldTy);
      const isTypeErased = !isPropErased && isSortFamilyType(expFieldTy, ctx.env.length);
      const isErased = isPropErased || isTypeErased;
      outFields.push({
        name: ef.name,
        val: fieldCore,
        ...(isPropErased ? { proofTy: quote(ctx.env.length, expFieldTy) } : {}),
        ...(isErased ? { erased: true } : {}),
        ...(isTypeErased ? { typeErased: true } : {}),
      });
    }

    if (baseTerm !== null && baseType !== null) {
      const bodyFields = outFields.map((f, idx) => ({
        ...f,
        val: inheritedFlags[idx]
          ? ({ tag: "Field", target: { tag: "Var", index: 0 }, field: f.name } as CoreTerm)
          : shiftCoreTermChecked(f.val, 1)!,
        ...(f.proofTy ? { proofTy: shiftCoreTermChecked(f.proofTy, 1)! } : {}),
      }));
      return {
        tag: "Let",
        name: "__owl_spread",
        ty: quote(ctx.env.length, baseType),
        val: baseTerm,
        body: { tag: "RecordLit", fields: bodyFields },
      };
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
    if (expected.tag !== "VEqType") {
      throw new OwlError(
        "Proof",
        `'linear' requires an equality / boolean proposition goal, got '${prettyValue(ctx.env.length, expected, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
    proveLinear(ctx.env.length, localNames(ctx), collectHypotheses(ctx), expected, ctx.source, expr.span);
    return { tag: "Proof", kind: "Linear" };
  }

  if (expr.tag === "Decide") {
    recordProofState(ctx, expr.span, "by decide", expected);
    if (expected.tag !== "VEqType") {
      throw new OwlError(
        "Proof",
        `'decide' requires an equality / boolean proposition goal, got '${prettyValue(ctx.env.length, expected, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
    proveDecide(ctx.env, ctx.locals, ctx.globals, ctx.enumDefs, expected, ctx.source, expr.span);
    return { tag: "Proof", kind: "Decide" };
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
    const contradiction = isDefinitelyContradictory(ctx, p.ty);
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
    if (!isPropType(ctx, expected)) {
      throw new OwlError(
        "Proof",
        `'rewrite' requires a Prop goal, got '${prettyValue(ctx.env.length, expected, localNames(ctx))}'`,
        ctx.source,
        expr.span,
      );
    }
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
    if (!isSubType(ctx.env.length, spineElab.ty, expected)) {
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
    isZeroLevel(levelOfSort(expected)) &&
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
  if (!isSubType(ctx.env.length, inferred.ty, expected)) {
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
  for (let m = 0; m < ctx.env.length; m++) {
    if (m === level) continue;
    const oldVal = ctx.env[m]!;
    if (!(oldVal.tag === "VNeutral" && oldVal.neu.tag === "NVar" && oldVal.neu.level === m)) {
      const q = quote(ctx.env.length, oldVal);
      newEnv[m] = evalCore(newEnv, ctx.globals, q);
    }
  }

  const newLocals: LocalBinding[] = [];
  for (const b of ctx.locals) {
    if (b.level >= 0 && b.level > level) {
      const reEvaluatedTy = evalCore(newEnv.slice(0, b.level), ctx.globals, b.tyCore);
      newLocals.push({
        ...b,
        ty: reEvaluatedTy,
      });
      if (b.bindingKind !== "let" && b.level < newEnv.length && newEnv[b.level]?.tag === "VNeutral") {
        newEnv[b.level] = makeNeutralVar(b.level, b.name, reEvaluatedTy);
      }
    } else {
      newLocals.push(b);
    }
  }
  const nextCtx: CheckCtx = {
    moduleId: ctx.moduleId,
    globals: ctx.globals,
    enumDefs: ctx.enumDefs,
    modules: ctx.modules,
    locals: newLocals,
    env: newEnv,
    source: ctx.source,
    ...(ctx.univParams !== undefined ? { univParams: ctx.univParams } : {}),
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

function mentionsAnyInductive(targetNames: ReadonlySet<string>, term: CoreTerm): boolean {
  switch (term.tag) {
    case "Var":
    case "Sort":
    case "PrimType":
    case "Lit":
    case "Refl":
    case "Proof":
      return false;
    case "Global":
      return targetNames.has(term.name);
    case "EnumType":
      return targetNames.has(term.enumName) || (term.typeArgs?.some((a) => mentionsAnyInductive(targetNames, a)) ?? false);
    case "Pi":
      return mentionsAnyInductive(targetNames, term.domain) || mentionsAnyInductive(targetNames, term.codomain);
    case "Lam":
      return mentionsAnyInductive(targetNames, term.domain) || mentionsAnyInductive(targetNames, term.body);
    case "App":
      return mentionsAnyInductive(targetNames, term.fn) || mentionsAnyInductive(targetNames, term.arg);
    case "Let":
      return (
        mentionsAnyInductive(targetNames, term.ty) ||
        mentionsAnyInductive(targetNames, term.val) ||
        mentionsAnyInductive(targetNames, term.body)
      );
    case "If":
      return (
        mentionsAnyInductive(targetNames, term.cond) ||
        mentionsAnyInductive(targetNames, term.thenBranch) ||
        mentionsAnyInductive(targetNames, term.elseBranch)
      );
    case "RecordType":
      return term.fields.some((f) => mentionsAnyInductive(targetNames, f.ty));
    case "RecordLit":
      return term.fields.some((f) => mentionsAnyInductive(targetNames, f.val));
    case "Field":
      return mentionsAnyInductive(targetNames, term.target);
    case "EnumVal":
      return (
        targetNames.has(term.enumName) ||
        (term.typeArgs?.some((a) => mentionsAnyInductive(targetNames, a)) ?? false) ||
        term.fields.some((f) => mentionsAnyInductive(targetNames, f.val))
      );
    case "Match":
      return (
        targetNames.has(term.enumName) ||
        (term.typeArgs?.some((a) => mentionsAnyInductive(targetNames, a)) ?? false) ||
        mentionsAnyInductive(targetNames, term.scrutinee) ||
        term.cases.some((c) => mentionsAnyInductive(targetNames, c.body))
      );
    case "Unary":
      return mentionsAnyInductive(targetNames, term.expr);
    case "Bin":
      return mentionsAnyInductive(targetNames, term.left) || mentionsAnyInductive(targetNames, term.right);
    case "EqType":
      return (
        mentionsAnyInductive(targetNames, term.ty) ||
        mentionsAnyInductive(targetNames, term.left) ||
        mentionsAnyInductive(targetNames, term.right)
      );
  }
}

function mentionsVar(term: CoreTerm, varIdx: number): boolean {
  switch (term.tag) {
    case "Var":
      return term.index === varIdx;
    case "Global":
    case "Sort":
    case "PrimType":
    case "Lit":
    case "Refl":
    case "Proof":
      return false;
    case "Pi":
      return mentionsVar(term.domain, varIdx) || mentionsVar(term.codomain, varIdx + 1);
    case "Lam":
      return mentionsVar(term.domain, varIdx) || mentionsVar(term.body, varIdx + 1);
    case "App":
      return mentionsVar(term.fn, varIdx) || mentionsVar(term.arg, varIdx);
    case "Let":
      return mentionsVar(term.ty, varIdx) || mentionsVar(term.val, varIdx) || mentionsVar(term.body, varIdx + 1);
    case "If":
      return (
        mentionsVar(term.cond, varIdx) ||
        mentionsVar(term.thenBranch, varIdx) ||
        mentionsVar(term.elseBranch, varIdx)
      );
    case "RecordType":
      return term.fields.some((f, j) => mentionsVar(f.ty, varIdx + j));
    case "RecordLit":
      return term.fields.some((f) => mentionsVar(f.val, varIdx));
    case "Field":
      return mentionsVar(term.target, varIdx);
    case "EnumType":
      return term.typeArgs?.some((a) => mentionsVar(a, varIdx)) ?? false;
    case "EnumVal":
      return (
        (term.typeArgs?.some((a) => mentionsVar(a, varIdx)) ?? false) ||
        term.fields.some((f) => mentionsVar(f.val, varIdx))
      );
    case "Match":
      return (
        (term.typeArgs?.some((a) => mentionsVar(a, varIdx)) ?? false) ||
        mentionsVar(term.scrutinee, varIdx) ||
        term.cases.some((c) => mentionsVar(c.body, varIdx + c.bindings.length))
      );
    case "Unary":
      return mentionsVar(term.expr, varIdx);
    case "Bin":
      return mentionsVar(term.left, varIdx) || mentionsVar(term.right, varIdx);
    case "EqType":
      return mentionsVar(term.ty, varIdx) || mentionsVar(term.left, varIdx) || mentionsVar(term.right, varIdx);
  }
}

function isVarStrictlyPositive(
  ctx: CheckCtx,
  term: CoreTerm,
  varIdx: number,
  selfEnum: string,
  selfParamIdx: number,
  visited: ReadonlySet<string>,
): boolean {
  if (!mentionsVar(term, varIdx)) {
    return true;
  }
  switch (term.tag) {
    case "Var":
      return term.index === varIdx;
    case "Pi":
      return (
        !mentionsVar(term.domain, varIdx) &&
        isVarStrictlyPositive(ctx, term.codomain, varIdx + 1, selfEnum, selfParamIdx, visited)
      );
    case "RecordType":
      return term.fields.every((f, j) =>
        isVarStrictlyPositive(ctx, f.ty, varIdx + j, selfEnum, selfParamIdx, visited),
      );
    case "EnumType": {
      const args = term.typeArgs ?? [];
      for (let m = 0; m < args.length; m++) {
        const arg = args[m]!;
        if (!mentionsVar(arg, varIdx)) {
          continue;
        }
        if (term.enumName === selfEnum) {
          if (m !== selfParamIdx || !isVarStrictlyPositive(ctx, arg, varIdx, selfEnum, selfParamIdx, visited)) {
            return false;
          }
          continue;
        }
        if (visited.has(term.enumName)) {
          return false;
        }
        const otherDef = resolveEnumDef(ctx, term.enumName, term.enumId);
        if (!otherDef || m >= otherDef.params.length) {
          return false;
        }
        const nextVisited = new Set(visited);
        nextVisited.add(term.enumName);
        if (!isParamStrictlyPositiveInEnum(ctx, otherDef, m, nextVisited)) {
          return false;
        }
        if (!isVarStrictlyPositive(ctx, arg, varIdx, selfEnum, selfParamIdx, visited)) {
          return false;
        }
      }
      return true;
    }
    default:
      return false;
  }
}

function isParamStrictlyPositiveInEnum(
  ctx: CheckCtx,
  enumDef: GlobalEnumDef,
  paramIdx: number,
  visited: ReadonlySet<string>,
): boolean {
  if (enumDef.indices.length > 0 || paramIdx < 0 || paramIdx >= enumDef.params.length) {
    return false;
  }
  const enumGlobals = enumDef.moduleGlobals ?? ctx.globals;
  const paramEnv: Value[] = [];
  for (let i = 0; i < enumDef.params.length; i++) {
    const p = enumDef.params[i]!;
    const pVal = evalCore(paramEnv, enumGlobals, p.ty);
    paramEnv.push(makeNeutralVar(i, p.name, pVal));
  }
  for (const v of enumDef.variants) {
    const fEnv: Value[] = [...paramEnv];
    for (let j = 0; j < v.fields.length; j++) {
      const f = v.fields[j]!;
      const fVal = evalCore(fEnv, enumGlobals, f.ty);
      const fNorm = quote(fEnv.length, fVal);
      const varIdx = fEnv.length - 1 - paramIdx;
      if (!isVarStrictlyPositive(ctx, fNorm, varIdx, enumDef.name, paramIdx, visited)) {
        return false;
      }
      fEnv.push(makeNeutralVar(fEnv.length, f.name, fVal));
    }
  }
  return true;
}

function checkStrictlyPositive(
  ctx: CheckCtx,
  targetNames: ReadonlySet<string>,
  selfName: string,
  paramCount: number,
  targetSortExpr: LevelExpr,
  term: CoreTerm,
  binderDepth: number,
  source: string,
  span?: Span,
): void {
  switch (term.tag) {
    case "EnumType":
      if (targetNames.has(term.enumName)) {
        const targetDef = resolveEnumDef(ctx, term.enumName, term.enumId);
        const tParamCount = targetDef ? targetDef.params.length : 0;
        const tIndexCount = targetDef ? targetDef.indices.length : 0;
        const args = term.typeArgs ?? [];
        const expectedArity = tParamCount + tIndexCount;
        if (args.length !== expectedArity) {
          throw new OwlError(
            "Type",
            `Inductive type '${term.enumName}' expects ${expectedArity} type argument(s) in constructor field, got ${args.length}`,
            source,
            span,
          );
        }
        if (tParamCount !== paramCount) {
          throw new OwlError(
            "Type",
            `Mutually recursive inductive '${term.enumName}' expects ${tParamCount} uniform parameter(s), mismatched with '${selfName}' (${paramCount})`,
            source,
            span,
          );
        }
        for (let i = 0; i < tParamCount; i++) {
          const arg = args[i]!;
          const expectedIndex = binderDepth + (paramCount - 1 - i);
          if (arg.tag !== "Var" || arg.index !== expectedIndex) {
            throw new OwlError(
              "Type",
              `Non-uniform recursive occurrence of inductive parameter in '${term.enumName}' constructor field`,
              source,
              span,
            );
          }
        }
        for (let i = tParamCount; i < expectedArity; i++) {
          if (mentionsAnyInductive(targetNames, args[i]!)) {
            throw new OwlError(
              "Type",
              `Inductive index argument in '${term.enumName}' cannot recursively reference mutual/self inductive type`,
              source,
              span,
            );
          }
        }
        return;
      }

      // Nested inductive occurrence: verify container universe matches and parameter is strictly positive, then recurse!
      const args = term.typeArgs ?? [];
      const otherDef = resolveEnumDef(ctx, term.enumName, term.enumId);
      for (let k = 0; k < args.length; k++) {
        const arg = args[k]!;
        if (!mentionsAnyInductive(targetNames, arg)) {
          continue;
        }
        if (
          !otherDef ||
          k >= otherDef.params.length ||
          !isParamStrictlyPositiveInEnum(ctx, otherDef, k, new Set([otherDef.name]))
        ) {
          throw new OwlError(
            "Type",
            `Non-strictly-positive occurrence inside type argument of '${term.enumName}'`,
            source,
            span,
          );
        }
        const otherBase = otherDef.sortLevelExpr ?? { tag: "Lit" as const, value: otherDef.sortLevel };
        const otherUSubst = buildUnivSubst(otherDef.univParams, term.univArgs);
        const containerSort = otherUSubst ? substLevel(otherBase, otherUSubst) : normalizeLevel(otherBase);
        if (!levelEq(containerSort, targetSortExpr)) {
          throw new OwlError(
            "Type",
            `Nested inductive container '${term.enumName}' must live in the same universe as '${selfName}'`,
            source,
            span,
          );
        }
        checkStrictlyPositive(ctx, targetNames, selfName, paramCount, targetSortExpr, arg, binderDepth, source, span);
      }
      return;
    case "Global":
      if (targetNames.has(term.name)) {
        throw new OwlError(
          "Type",
          `Invalid unapplied occurrence of inductive type '${term.name}'`,
          source,
          span,
        );
      }
      return;
    case "Pi":
      if (mentionsAnyInductive(targetNames, term.domain)) {
        throw new OwlError(
          "Type",
          `Non-positive occurrence of inductive type to the left of an arrow ('->')`,
          source,
          span,
        );
      }
      checkStrictlyPositive(ctx, targetNames, selfName, paramCount, targetSortExpr, term.codomain, binderDepth + 1, source, span);
      return;
    case "RecordType":
      for (let i = 0; i < term.fields.length; i++) {
        checkStrictlyPositive(ctx, targetNames, selfName, paramCount, targetSortExpr, term.fields[i]!.ty, binderDepth + i, source, span);
      }
      return;
    default:
      if (mentionsAnyInductive(targetNames, term)) {
        throw new OwlError(
          "Type",
          `Non-strictly-positive occurrence of inductive type '${selfName}' in constructor field`,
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
    case "VHostFn":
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

function mentionsUnivMetaInLevel(
  expr: LevelExpr,
  uMetaNames: ReadonlySet<string>,
  uSolved: ReadonlyMap<string, LevelExpr>,
): boolean {
  const s = substLevel(expr, uSolved);
  const used = new Set<string>();
  extractLevelParams(s, used);
  for (const name of used) {
    if (uMetaNames.has(name)) return true;
  }
  return false;
}

function mentionsUnivMeta(
  val: Value,
  uMetaNames: ReadonlySet<string>,
  uSolved: ReadonlyMap<string, LevelExpr>,
): boolean {
  if (uMetaNames.size === 0) return false;
  switch (val.tag) {
    case "VSort":
      return mentionsUnivMetaInLevel(levelOfSort(val), uMetaNames, uSolved);
    case "VPrimType":
    case "VNat":
    case "VInt":
    case "VBool":
    case "VString":
    case "VUnit":
    case "VProof":
    case "VHostFn":
    case "VLam":
      return false;
    case "VRecFn":
      return val.univArgs?.some((u) => mentionsUnivMetaInLevel(u, uMetaNames, uSolved)) ?? false;
    case "VPi": {
      if (mentionsUnivMeta(val.domain, uMetaNames, uSolved)) return true;
      const dummy = makeNeutralVar(-1, "_", val.domain);
      return mentionsUnivMeta(applyClosure(val.codomain, dummy), uMetaNames, uSolved);
    }
    case "VRecordType": {
      const inst = dummyInstantiateRecordFields(val, 0);
      return inst.some((f) => mentionsUnivMeta(f.ty, uMetaNames, uSolved));
    }
    case "VRecord":
      return Array.from(val.fields.values()).some((v) => mentionsUnivMeta(v, uMetaNames, uSolved));
    case "VEnumType":
      return (
        (val.univArgs?.some((u) => mentionsUnivMetaInLevel(u, uMetaNames, uSolved)) ?? false) ||
        val.typeArgs.some((a) => mentionsUnivMeta(a, uMetaNames, uSolved))
      );
    case "VEnumVal":
      return (
        (val.univArgs?.some((u) => mentionsUnivMetaInLevel(u, uMetaNames, uSolved)) ?? false) ||
        val.fields.some((f) => mentionsUnivMeta(f.val, uMetaNames, uSolved))
      );
    case "VEqType":
      return (
        mentionsUnivMeta(val.ty, uMetaNames, uSolved) ||
        mentionsUnivMeta(val.left, uMetaNames, uSolved) ||
        mentionsUnivMeta(val.right, uMetaNames, uSolved)
      );
    case "VNeutral":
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
  uMetaNames?: ReadonlySet<string>,
  uSolved?: Map<string, LevelExpr>,
): void {
  if (pattern.tag === "VSort" && actual.tag === "VSort") {
    if (uMetaNames && uSolved) {
      unifyLevelEq(uMetaNames, uSolved, levelOfSort(pattern), levelOfSort(actual));
    }
    return;
  }

  if (
    (pattern.tag === "VNat" && actual.tag === "VNat") ||
    (pattern.tag === "VInt" && actual.tag === "VInt") ||
    (pattern.tag === "VBool" && actual.tag === "VBool") ||
    (pattern.tag === "VString" && actual.tag === "VString") ||
    (pattern.tag === "VPrimType" && actual.tag === "VPrimType") ||
    (pattern.tag === "VUnit" && actual.tag === "VUnit") ||
    (pattern.tag === "VProof" && actual.tag === "VProof")
  ) {
    return;
  }

  if (pattern.tag === "VNeutral" && pattern.neu.tag === "NVar" && metaLevels.has(pattern.neu.level)) {
    const lvl = pattern.neu.level;
    const existing = solved.get(lvl);
    if (existing !== undefined) {
      unifyPattern(metaLevels, solved, existing, actual, depth, minForbiddenLevel, uMetaNames, uSolved);
      return;
    }
    if (!mentionsMetaVar(actual, metaLevels) && !mentionsLevelAtOrAbove(actual, minForbiddenLevel)) {
      solved.set(lvl, actual);
    }
    return;
  }

  if (pattern.tag === "VEnumType" && actual.tag === "VEnumType" && pattern.enumName === actual.enumName) {
    if (uMetaNames && uSolved && pattern.univArgs && actual.univArgs) {
      const un = Math.min(pattern.univArgs.length, actual.univArgs.length);
      for (let i = 0; i < un; i++) {
        unifyLevelEq(uMetaNames, uSolved, pattern.univArgs[i]!, actual.univArgs[i]!);
      }
    }
    const n = Math.min(pattern.typeArgs.length, actual.typeArgs.length);
    for (let i = 0; i < n; i++) {
      unifyPattern(metaLevels, solved, pattern.typeArgs[i]!, actual.typeArgs[i]!, depth, minForbiddenLevel, uMetaNames, uSolved);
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
      unifyPattern(metaLevels, solved, pTy, aTy, depth + i, minForbiddenLevel, uMetaNames, uSolved);
      const fresh = makeNeutralVar(depth + i, pf.name, aTy);
      pEnv.push(fresh);
      aEnv.push(fresh);
    }
    return;
  }

  if (pattern.tag === "VPi" && actual.tag === "VPi") {
    unifyPattern(metaLevels, solved, pattern.domain, actual.domain, depth, minForbiddenLevel, uMetaNames, uSolved);
    const fresh = makeNeutralVar(depth, pattern.name, actual.domain);
    const pCod = applyClosure(pattern.codomain, fresh);
    const aCod = applyClosure(actual.codomain, fresh);
    unifyPattern(metaLevels, solved, pCod, aCod, depth + 1, minForbiddenLevel, uMetaNames, uSolved);
    return;
  }

  if (pattern.tag === "VEqType" && actual.tag === "VEqType") {
    unifyPattern(metaLevels, solved, pattern.ty, actual.ty, depth, minForbiddenLevel, uMetaNames, uSolved);
    unifyPattern(metaLevels, solved, pattern.left, actual.left, depth, minForbiddenLevel, uMetaNames, uSolved);
    unifyPattern(metaLevels, solved, pattern.right, actual.right, depth, minForbiddenLevel, uMetaNames, uSolved);
    return;
  }

  const pPred = extractNatPred(pattern);
  const aPred = extractNatPred(actual);
  if (pPred !== null && aPred !== null) {
    unifyPattern(metaLevels, solved, pPred, aPred, depth, minForbiddenLevel, uMetaNames, uSolved);
  }
}

function unwrapAppSpine(expr: SurfaceExpr): {
  readonly head: SurfaceExpr;
  readonly args: SurfaceExpr[];
  readonly emptyCalls: boolean[];
} {
  const args: SurfaceExpr[] = [];
  const emptyCalls: boolean[] = [];
  let cur: SurfaceExpr = expr;
  while (cur.tag === "App") {
    args.push(cur.arg);
    emptyCalls.push(Boolean(cur.emptyCall));
    cur = cur.fn;
  }
  args.reverse();
  emptyCalls.reverse();
  return { head: cur, args, emptyCalls };
}

function peelUnivHead(head: SurfaceExpr): {
  readonly inner: SurfaceExpr;
  readonly levels?: ReadonlyArray<LevelExpr>;
  readonly span?: Span;
} {
  if (head.tag === "UnivInst") {
    return { inner: head.target, levels: head.levels, ...(head.span ? { span: head.span } : {}) };
  }
  if (head.tag === "Field" && head.target.tag === "UnivInst") {
    return {
      inner: { tag: "Field", target: head.target.target, field: head.field, ...(head.span ? { span: head.span } : {}) },
      levels: head.target.levels,
      ...(head.span ? { span: head.span } : {}),
    };
  }
  return { inner: head, ...(head.span ? { span: head.span } : {}) };
}

function resolveImplicitEnumVariantCtor(
  ctx: CheckCtx,
  head: SurfaceExpr,
): { readonly enumDef: GlobalEnumDef; readonly variant: GlobalEnumVariant; readonly levels?: ReadonlyArray<LevelExpr> } | null {
  const peeled = peelUnivHead(head);
  const h = peeled.inner;
  if (h.tag !== "Field") {
    return null;
  }
  let g: GlobalEnumDef | undefined;
  if (h.target.tag === "Var") {
    if (findLocalBinding(ctx, h.target.name)) {
      return null;
    }
    const direct = ctx.globals.get(h.target.name);
    if (direct?.tag === "Enum") g = direct;
  } else if (
    h.target.tag === "Field" &&
    h.target.target.tag === "Var" &&
    !findLocalBinding(ctx, h.target.target.name)
  ) {
    const mod = ctx.modules.get(h.target.target.name);
    if (mod && mod.checked.declOrder.includes(h.target.field)) {
      const member = mod.checked.globals.get(h.target.field);
      if (member?.tag === "Enum") g = member;
    }
  }
  if (!g) {
    return null;
  }
  const hasAnyExtraArgs =
    g.params.length > 0 ||
    g.indices.length > 0 ||
    (g.univParams?.length ?? 0) > 0 ||
    peeled.levels !== undefined ||
    g.variants.some((v) => v.fields.some((f) => f.implicit));
  if (!hasAnyExtraArgs) {
    return null;
  }
  const variant = g.variants.find((v) => v.name === h.field);
  if (!variant) {
    return null;
  }
  return { enumDef: g, variant, ...(peeled.levels !== undefined ? { levels: peeled.levels } : {}) };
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
  if (!ctx.recCheck) {
    return;
  }
  const isMutualTarget = ctx.recCheck.mutualTargets?.has(declName) ?? false;
  if (ctx.recCheck.declName !== declName && !isMutualTarget) {
    return;
  }
  if (ctx.recCheck.declName === declName) {
    ctx.recCheck.sawRecursiveCall = true;
  }
  if (explicitStartIdx + explicitArgs.length < paramCount) {
    throw new OwlError(
      "Type",
      `Recursive call to '${declName}' must supply all ${paramCount} arguments`,
      ctx.source,
      span,
    );
  }
  if (isMutualTarget && ctx.recCheck.mutualCalls) {
    const pairs: Array<{ readonly callerParam: number; readonly calleeParam: number }> = [];
    for (let k = 0; k < explicitArgs.length; k++) {
      const calleeParam = explicitStartIdx + k;
      const sp = unwrapAppSpine(explicitArgs[k]!);
      const headExpr = sp.head;
      if (headExpr.tag === "Var") {
        const b = findLocalBinding(ctx, headExpr.name);
        if (b?.subtermOfParam !== undefined && sp.args.length === (b.subtermAppArity ?? 0)) {
          pairs.push({ callerParam: b.subtermOfParam, calleeParam });
        }
      }
    }
    if (pairs.length === 0) {
      throw new OwlError(
        "Type",
        `Mutually recursive call from '${ctx.recCheck.declName}' to '${declName}' is not structurally decreasing on any inductive parameter`,
        ctx.source,
        span,
      );
    }
    ctx.recCheck.mutualCalls.push({
      caller: ctx.recCheck.declName,
      callee: declName,
      pairs,
      ...(span ? { span } : {}),
    });
    return;
  }

  const decreasingIndices: number[] = [];
  for (let k = 0; k < explicitArgs.length; k++) {
    const paramIdx = explicitStartIdx + k;
    const argExpr = explicitArgs[k]!;
    const sp = unwrapAppSpine(argExpr);
    const headExpr = sp.head;
    if (headExpr.tag === "Var") {
      const b = findLocalBinding(ctx, headExpr.name);
      if (b?.subtermOfParam === paramIdx && sp.args.length === (b.subtermAppArity ?? 0)) {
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
  univArgs?: ReadonlyArray<LevelExpr>,
): { readonly term: CoreTerm; readonly ty: VType } {
  const depth = ctx.env.length;
  const enumGlobals = enumDef.moduleGlobals ?? ctx.globals;
  const uSubst = buildUnivSubst(enumDef.univParams, univArgs);
  const sortLE =
    uSubst && enumDef.sortLevelExpr
      ? substLevel(enumDef.sortLevelExpr, uSubst)
      : (enumDef.sortLevelExpr ?? { tag: "Lit" as const, value: enumDef.sortLevel });
  const isProp = sortLE.tag === "Lit" && sortLE.value === 0;
  const univCoreField = univArgs && univArgs.length > 0 ? { univArgs: univArgs.map(normalizeLevel) } : {};

  if (variant.fields.length === 0) {
    const retIdxVals = (variant.returnIndices ?? []).map((ic) =>
      evalCore(paramArgs, enumGlobals, uSubst ? substUnivInCore(ic, uSubst) : ic),
    );
    const fullTypeArgs = [...paramArgs, ...retIdxVals];
    const fullTypeArgCores = fullTypeArgs.map((a) => quote(depth, a));
    const enumIdField = enumDef.enumId !== undefined ? { enumId: enumDef.enumId } : {};
    return {
      term: {
        tag: "EnumVal",
        enumName: enumDef.name,
        ...enumIdField,
        ...univCoreField,
        ...(fullTypeArgCores.length > 0 ? { typeArgs: fullTypeArgCores } : {}),
        variant: variant.name,
        fields: [],
      },
      ty: {
        tag: "VEnumType",
        enumName: enumDef.name,
        ...enumIdField,
        ...univCoreField,
        typeArgs: fullTypeArgs,
        ...(isProp ? { isProp: true } : {}),
      },
    };
  }

  const n = variant.fields.length;
  const fieldEnv: Value[] = [...paramArgs];
  const fieldTypeCores: CoreTerm[] = [];
  for (let i = 0; i < n; i++) {
    const f = variant.fields[i]!;
    const fTyCore = uSubst ? substUnivInCore(f.ty, uSubst) : f.ty;
    const ft = evalCore(fieldEnv, enumGlobals, fTyCore);
    fieldTypeCores.push(quote(depth + i, ft));
    fieldEnv.push(makeNeutralVar(depth + i, f.name, ft));
  }
  const retIdxCores = (variant.returnIndices ?? []).map((ic) =>
    quote(depth + n, evalCore(fieldEnv, enumGlobals, uSubst ? substUnivInCore(ic, uSubst) : ic)),
  );
  const fullRetArgCores = [
    ...paramArgs.map((a) => quote(depth + n, a)),
    ...retIdxCores,
  ];
  const enumIdField = enumDef.enumId !== undefined ? { enumId: enumDef.enumId } : {};
  let ctorTerm: CoreTerm = {
    tag: "EnumVal",
    enumName: enumDef.name,
    ...enumIdField,
    ...univCoreField,
    ...(fullRetArgCores.length > 0 ? { typeArgs: fullRetArgCores } : {}),
    variant: variant.name,
    fields: variant.fields.map((f, idx) => ({
      name: f.name,
      val: { tag: "Var", index: n - 1 - idx, debugName: f.name },
      ...(f.implicit || f.isProp || f.ty.tag === "Sort" ? { erased: true } : {}),
    })),
  };

  const pLen = enumDef.params.length;
  const rawParamVars: CoreTerm[] = enumDef.params.map((p, pi) => ({
    tag: "Var",
    index: pLen + n - 1 - pi,
    debugName: p.name,
  }));
  const rawRetIdxCores = (variant.returnIndices ?? []).map((ic) => (uSubst ? substUnivInCore(ic, uSubst) : ic));
  const allRawRetArgs = [...rawParamVars, ...rawRetIdxCores];
  let rawPiCore: CoreTerm = {
    tag: "EnumType",
    enumName: enumDef.name,
    ...enumIdField,
    ...univCoreField,
    ...(allRawRetArgs.length > 0 ? { typeArgs: allRawRetArgs } : {}),
  };

  for (let i = n - 1; i >= 0; i--) {
    const f = variant.fields[i]!;
    ctorTerm = { tag: "Lam", name: f.name, domain: fieldTypeCores[i]!, body: ctorTerm };
    rawPiCore = {
      tag: "Pi",
      name: f.name,
      domain: uSubst ? substUnivInCore(f.ty, uSubst) : f.ty,
      codomain: rawPiCore,
    };
  }
  return {
    term: ctorTerm,
    ty: evalCore(paramArgs, enumGlobals, rawPiCore),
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
  uMetaNames?: ReadonlySet<string>,
  uSolved?: Map<string, LevelExpr>,
): { readonly term: CoreTerm; readonly val: Value; readonly pending: boolean } {
  const curTy = substituteValue(paramTy);
  const hasUnivMetas = uMetaNames && uSolved && mentionsUnivMeta(curTy, uMetaNames, uSolved);
  if (!mentionsMetaVar(curTy, metaLevels) && !hasUnivMetas) {
    const term = check(ctx, argExpr, curTy);
    return { term, val: evalCore(ctx.env, ctx.globals, term), pending: false };
  }

  if (
    argExpr.tag === "Lam" &&
    argExpr.paramType === null &&
    curTy.tag === "VPi" &&
    !mentionsMetaVar(curTy.domain, metaLevels) &&
    !(uMetaNames && uSolved && mentionsUnivMeta(curTy.domain, uMetaNames, uSolved))
  ) {
    const domIsProp = isPropType(ctx, curTy.domain);
    const paramDefSpan = argExpr.paramSpan ?? argExpr.span;
    if (argExpr.paramSpan && argExpr.param !== "_") {
      recordHover(
        ctx,
        argExpr.paramSpan,
        hooBlock(`(parameter) ${argExpr.param}: ${formatTypeCode(ctx, curTy.domain)}`),
        paramDefSpan,
      );
    }
    const nextCtx = pushLocal(ctx, argExpr.param, curTy.domain, domIsProp, paramDefSpan, { kind: "parameter" });
    const bodyInf = infer(nextCtx, argExpr.body);
    const fresh = nextCtx.env[nextCtx.env.length - 1]!;
    const codPattern = applyClosure(curTy.codomain, fresh);
    unifyPattern(metaLevels, solved, codPattern, bodyInf.ty, nextCtx.env.length, ctx.env.length, uMetaNames, uSolved);
    if (!isCompatibleWithMeta(nextCtx.env.length, codPattern, bodyInf.ty, metaLevels)) {
      throw new OwlError(
        "Type",
        `Type mismatch:\n  Expected: ${prettyValue(nextCtx.env.length, codPattern, localNames(nextCtx))}\n  Actual:   ${prettyValue(nextCtx.env.length, bodyInf.ty, localNames(nextCtx))}`,
        ctx.source,
        argExpr.body.span,
      );
    }
    const domCore = quote(ctx.env.length, curTy.domain);
    const lamTerm: CoreTerm = {
      tag: "Lam",
      name: argExpr.param,
      domain: domCore,
      body: bodyInf.term,
    };
    return { term: lamTerm, val: evalCore(ctx.env, ctx.globals, lamTerm), pending: true };
  }

  const inf = tryElaborateSpine(ctx, argExpr, curTy) ?? infer(ctx, argExpr);
  unifyPattern(metaLevels, solved, curTy, inf.ty, ctx.env.length, minForbiddenLevel, uMetaNames, uSolved);
  const refinedTy = substituteValue(curTy);
  const stillHasMetas =
    mentionsMetaVar(refinedTy, metaLevels) ||
    Boolean(uMetaNames && uSolved && mentionsUnivMeta(refinedTy, uMetaNames, uSolved));
  if (!stillHasMetas) {
    if (
      argExpr.tag === "IntToken" ||
      (argExpr.tag === "UnaryOp" && argExpr.op === "-" && argExpr.expr.tag === "IntToken")
    ) {
      const term = check(ctx, argExpr, refinedTy);
      return { term, val: evalCore(ctx.env, ctx.globals, term), pending: true };
    }
    if (!isSubType(ctx.env.length, inf.ty, refinedTy)) {
      throw new OwlError(
        "Type",
        `Type mismatch:\n  Expected: ${prettyValue(ctx.env.length, refinedTy, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, inf.ty, localNames(ctx))}`,
        ctx.source,
        argExpr.span,
      );
    }
  } else if (!isCompatibleWithMeta(ctx.env.length, refinedTy, inf.ty, metaLevels)) {
    throw new OwlError(
      "Type",
      `Type mismatch:\n  Expected: ${prettyValue(ctx.env.length, refinedTy, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, inf.ty, localNames(ctx))}`,
      ctx.source,
      argExpr.span,
    );
  }
  return { term: inf.term, val: evalCore(ctx.env, ctx.globals, inf.term), pending: true };
}

function tryElaborateSpine(
  ctx: CheckCtx,
  expr: SurfaceExpr,
  expected: VType | null,
): { readonly term: CoreTerm; readonly ty: VType } | null {
  const spine = unwrapAppSpine(expr);
  const headPeeled = peelUnivHead(spine.head);

  // Case A: Parametric / Indexed / Universe-Polymorphic Enum Constructor
  const enumRes = resolveImplicitEnumVariantCtor(ctx, spine.head);
  if (enumRes) {
    const { enumDef, variant, levels: explicitLevels } = enumRes;
    const headField = headPeeled.inner as Extract<SurfaceExpr, { tag: "Field" }>;
    const headTarget = headField.target;

    const vImplFields = variant.fields.filter((f) => f.implicit);
    const vExplFields = variant.fields.filter((f) => !f.implicit);

    if (spine.args.length === 0 && vExplFields.length > 0 && enumDef.params.length === 0 && (enumDef.univParams?.length ?? 0) === 0) {
      return null;
    }

    const isZeroArgCall =
      vExplFields.length === 0 &&
      spine.args.length >= 1 &&
      spine.emptyCalls[0] === true;
    const callExplicitArgs = isZeroArgCall ? spine.args.slice(1) : spine.args;

    if (callExplicitArgs.length !== vExplFields.length) {
      throw new OwlError(
        "Type",
        `Variant '${enumDef.name}.${variant.name}' expects ${vExplFields.length} argument(s), got ${callExplicitArgs.length}`,
        ctx.source,
        expr.span,
      );
    }

    const enumUnivParams = enumDef.univParams ?? [];
    if (explicitLevels !== undefined && explicitLevels.length !== enumUnivParams.length) {
      throw new OwlError(
        "Type",
        `'${enumDef.name}.${variant.name}' expects ${enumUnivParams.length} universe argument(s), got ${explicitLevels.length}`,
        ctx.source,
        expr.span,
      );
    }
    const uSolved = new Map<string, LevelExpr>();
    const uMetaNames = new Set<string>();
    const uMetaList: string[] = [];
    if (explicitLevels !== undefined) {
      for (let i = 0; i < enumUnivParams.length; i++) {
        uSolved.set(enumUnivParams[i]!, validateLevelExpr(ctx, explicitLevels[i]!, expr.span));
      }
    } else {
      for (let i = 0; i < enumUnivParams.length; i++) {
        const mn = `?u_${ctx.env.length}_${i}`;
        uMetaNames.add(mn);
        uMetaList.push(mn);
      }
    }
    const currentUSubst = (): ReadonlyMap<string, LevelExpr> => {
      const m = new Map<string, LevelExpr>();
      for (let i = 0; i < enumUnivParams.length; i++) {
        if (explicitLevels !== undefined) {
          m.set(enumUnivParams[i]!, uSolved.get(enumUnivParams[i]!)!);
        } else {
          const mn = uMetaList[i]!;
          m.set(enumUnivParams[i]!, uSolved.get(mn) ?? { tag: "Param", name: mn });
        }
      }
      return m;
    };
    const enumGlobals = enumDef.moduleGlobals ?? ctx.globals;
    const evalWithCurU = (evalEnv: ReadonlyArray<Value>, core: CoreTerm): Value => {
      const s = currentUSubst();
      return evalCore(evalEnv, enumGlobals, s.size > 0 ? substUnivInCore(core, s) : core);
    };

    const baseMetaLevel = ctx.env.length + 10000;
    const solved = new Map<number, Value>();
    const metaLevels = new Set<number>();
    const paramMetaVars: Value[] = [];
    for (let i = 0; i < enumDef.params.length; i++) {
      const lvl = baseMetaLevel + i;
      const p = enumDef.params[i]!;
      const pDom = evalWithCurU(
        paramMetaVars.map((mv, idx) => solved.get(baseMetaLevel + idx) ?? mv),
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
      const vfDom = evalWithCurU(curEnv, vf.ty);
      const mv = makeNeutralVar(lvl, `?${vf.name}`, vfDom);
      metaLevels.add(lvl);
      implMetaVars.push(mv);
    }

    const getCurParamVals = (): Value[] => paramMetaVars.map((mv, i) => solved.get(baseMetaLevel + i) ?? mv);
    const getCurImplVals = (): Value[] => implMetaVars.map((mv, i) => solved.get(implMetaStart + i) ?? mv);

    if (expected?.tag === "VEnumType" && expected.enumName === enumDef.name) {
      if (explicitLevels === undefined && uMetaList.length > 0 && expected.univArgs) {
        const un = Math.min(uMetaList.length, expected.univArgs.length);
        for (let i = 0; i < un; i++) {
          unifyLevelEq(uMetaNames, uSolved, { tag: "Param", name: uMetaList[i]! }, expected.univArgs[i]!);
        }
      }
      for (let i = 0; i < enumDef.params.length && i < expected.typeArgs.length; i++) {
        unifyPattern(metaLevels, solved, paramMetaVars[i]!, expected.typeArgs[i]!, ctx.env.length, ctx.env.length, uMetaNames, uSolved);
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
            const ft = evalWithCurU([...getCurParamVals(), ...preFieldVals], f.ty);
            preFieldVals.push(makeNeutralVar(dummyExplicitStart + explCursor, f.name, ft));
            explCursor += 1;
          }
        }
        const dummyRetEnv = [...getCurParamVals(), ...preFieldVals];
        for (let j = 0; j < variant.returnIndices.length; j++) {
          const retIdxPat = evalWithCurU(dummyRetEnv, variant.returnIndices[j]!);
          const expIdxVal = expected.typeArgs[enumDef.params.length + j]!;
          unifyPattern(metaLevels, solved, retIdxPat, expIdxVal, ctx.env.length, ctx.env.length, uMetaNames, uSolved);
        }
      }
    }

    const explicitValByFieldIdx = new Map<number, { readonly term: CoreTerm; readonly val: Value }>();
    let explArgIdx = 0;
    const explIdxList: number[] = [];
    for (let k = 0; k < variant.fields.length; k++) {
      if (!variant.fields[k]!.implicit) {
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
      const fieldTy = evalWithCurU(buildFieldEnvUpTo(fieldIdx), f.ty);
      const res = checkExprWithMetaTy(
        ctx,
        callExplicitArgs[explArgIdx]!,
        fieldTy,
        metaLevels,
        solved,
        () => evalWithCurU(buildFieldEnvUpTo(fieldIdx), f.ty),
        ctx.env.length,
        uMetaNames,
        uSolved,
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

    // Refine universe parameters from inferred parameter values' sorts (e.g. `PList.Cons(Nat, ...)` -> `Nat : Type` -> `u := 0`)
    if (explicitLevels === undefined && uMetaList.length > 0) {
      for (let i = 0; i < enumDef.params.length; i++) {
        const p = enumDef.params[i]!;
        const pTyWithU = evalWithCurU(finalParamArgs.slice(0, i), p.ty);
        if (pTyWithU.tag === "VSort") {
          const argSortVal = makeVSort(typeOfTypeLevel(ctx, finalParamArgs[i]!));
          unifyLevelEq(uMetaNames, uSolved, levelOfSort(pTyWithU), levelOfSort(argSortVal));
        }
      }
    }

    const finalUnivArgs: LevelExpr[] = [];
    if (enumUnivParams.length > 0) {
      if (explicitLevels !== undefined) {
        for (let i = 0; i < enumUnivParams.length; i++) {
          finalUnivArgs.push(uSolved.get(enumUnivParams[i]!)!);
        }
      } else {
        for (let i = 0; i < enumUnivParams.length; i++) {
          const mn = uMetaList[i]!;
          const uv = uSolved.get(mn);
          if (!uv) {
            throw new OwlError(
              "Type",
              `Cannot infer universe level '${enumUnivParams[i]!}' for '${enumDef.name}.${variant.name}'; write ${enumDef.name}.${variant.name}@{...}`,
              ctx.source,
              expr.span,
            );
          }
          finalUnivArgs.push(normalizeLevel(uv));
        }
      }
    }

    const finalUSubst = buildUnivSubst(enumDef.univParams, finalUnivArgs);
    const evalFinal = (evalEnv: ReadonlyArray<Value>, core: CoreTerm): Value =>
      evalCore(evalEnv, enumGlobals, finalUSubst ? substUnivInCore(core, finalUSubst) : core);

    for (let i = 0; i < enumDef.params.length; i++) {
      const p = enumDef.params[i]!;
      const domVal = evalFinal(finalParamArgs.slice(0, i), p.ty);
      verifySynthesizedImplicitArg(ctx, p.name, domVal, finalParamArgs[i]!, expr.span);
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
        const fDomVal = evalFinal([...finalParamArgs, ...finalAllFieldVals], f.ty);
        verifySynthesizedImplicitArg(ctx, f.name, fDomVal, s, expr.span);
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
          ...(f.isProp || f.ty.tag === "Sort" ? { erased: true } : {}),
        });
      }
    }

    const retIdxVals = (variant.returnIndices ?? []).map((ic) =>
      evalFinal([...finalParamArgs, ...finalAllFieldVals], ic),
    );
    const finalTypeArgs = [...finalParamArgs, ...retIdxVals];
    const finalSortLE = finalUSubst && enumDef.sortLevelExpr
      ? substLevel(enumDef.sortLevelExpr, finalUSubst)
      : (enumDef.sortLevelExpr ?? { tag: "Lit" as const, value: enumDef.sortLevel });
    const isProp = finalSortLE.tag === "Lit" && finalSortLE.value === 0;
    const univCoreField = finalUnivArgs.length > 0 ? { univArgs: finalUnivArgs } : {};
    const enumIdField = enumDef.enumId !== undefined ? { enumId: enumDef.enumId } : {};

    recordHover(
      ctx,
      headTarget.span,
      formatEnumHover(enumDef),
      ctx.collector?.defSpans.get(enumDef.name),
      ctx.collector?.defUris.get(enumDef.name),
    );
    const vDefSpan = ctx.collector?.enumVariantSpans.get(enumDef.name)?.get(variant.name);
    const vDefUri = ctx.collector?.enumVariantDefUris.get(enumDef.name)?.get(variant.name);
    const ctorInfo = buildEnumVariantFromArgs(ctx, enumDef, variant, finalParamArgs, finalUnivArgs);
    recordHover(
      ctx,
      headField.span,
      hooBlock(`(variant) ${enumDef.name}.${variant.name}: ${prettyValue(ctx.env.length, ctorInfo.ty, localNames(ctx))}`),
      vDefSpan,
      vDefUri,
    );

    return {
      term: {
        tag: "EnumVal",
        enumName: enumDef.name,
        ...enumIdField,
        ...univCoreField,
        ...(finalTypeArgs.length > 0 ? { typeArgs: finalTypeArgs.map((a) => quote(ctx.env.length, a)) } : {}),
        variant: variant.name,
        fields: elabFields,
      },
      ty: {
        tag: "VEnumType",
        enumName: enumDef.name,
        ...enumIdField,
        ...univCoreField,
        typeArgs: finalTypeArgs,
        ...(isProp ? { isProp: true } : {}),
      },
    };
  }

  // Case B: Function, Law, TypeAlias, or Enum Type Constructor (with implicit params, univParams, @{...}, or recursive call)
  let targetDef: GlobalFnDef | GlobalLawDef | undefined;
  let targetEnumCtorDef: GlobalEnumDef | undefined;
  let targetTypeDef: Extract<GlobalEntry, { tag: "TypeAlias" }> | undefined;
  let targetDeclName = "";
  let globalTermName = "";
  let evalGlobals: GlobalEnv = ctx.globals;
  let defSpan: Span | undefined;
  let defUri: string | undefined;
  let headSpan: Span | undefined = headPeeled.span;
  let modHoverInfo: { readonly span?: Span; readonly modName: string; readonly uri?: string } | undefined;

  const explicitUnivLevels = headPeeled.levels;
  const targetHead = headPeeled.inner;

  if (targetHead.tag === "Var" && !findLocalBinding(ctx, targetHead.name)) {
    const g = ctx.globals.get(targetHead.name);
    if (g && (g.tag === "Fn" || g.tag === "Law")) {
      targetDef = g;
      targetDeclName = targetHead.name;
      globalTermName = targetHead.name;
      evalGlobals = g.moduleGlobals ?? ctx.globals;
      defSpan = ctx.collector?.defSpans.get(targetHead.name);
      defUri = ctx.collector?.defUris.get(targetHead.name);
      headSpan = targetHead.span ?? headSpan;
    } else if (g && g.tag === "Enum" && (g.params.some((p) => p.implicit) || (g.univParams?.length ?? 0) > 0 || explicitUnivLevels !== undefined)) {
      targetEnumCtorDef = g;
      targetDeclName = targetHead.name;
      globalTermName = targetHead.name;
      evalGlobals = g.moduleGlobals ?? ctx.globals;
      defSpan = ctx.collector?.defSpans.get(targetHead.name);
      defUri = ctx.collector?.defUris.get(targetHead.name);
      headSpan = targetHead.span ?? headSpan;
    } else if (g && g.tag === "TypeAlias" && ((g.univParams?.length ?? 0) > 0 || explicitUnivLevels !== undefined)) {
      targetTypeDef = g;
      targetDeclName = targetHead.name;
      globalTermName = targetHead.name;
      evalGlobals = g.moduleGlobals ?? ctx.globals;
      defSpan = ctx.collector?.defSpans.get(targetHead.name);
      defUri = ctx.collector?.defUris.get(targetHead.name);
      headSpan = targetHead.span ?? headSpan;
    }
  } else if (
    targetHead.tag === "Field" &&
    targetHead.target.tag === "Var" &&
    !findLocalBinding(ctx, targetHead.target.name) &&
    !ctx.globals.get(targetHead.target.name) &&
    ctx.modules.has(targetHead.target.name)
  ) {
    const mod = ctx.modules.get(targetHead.target.name)!;
    const entry = !targetHead.field.includes("::")
      ? mod.checked.globals.get(targetHead.field)
      : undefined;
    if (entry && (entry.tag === "Fn" || entry.tag === "Law") && mod.checked.declOrder.includes(targetHead.field)) {
      targetDef = entry;
      targetDeclName = targetHead.field;
      globalTermName = `${targetHead.target.name}::${targetHead.field}`;
      evalGlobals = entry.moduleGlobals ?? mod.checked.globals;
      defSpan = mod.defSpans?.get(targetHead.field);
      defUri = mod.defUris?.get(targetHead.field) ?? mod.uri;
      headSpan = targetHead.span ?? headSpan;
      modHoverInfo = { span: targetHead.target.span, modName: targetHead.target.name, uri: mod.uri };
    } else if (
      entry &&
      entry.tag === "Enum" &&
      (entry.params.some((p) => p.implicit) || (entry.univParams?.length ?? 0) > 0 || explicitUnivLevels !== undefined) &&
      mod.checked.declOrder.includes(targetHead.field)
    ) {
      targetEnumCtorDef = entry;
      targetDeclName = targetHead.field;
      globalTermName = `${targetHead.target.name}::${targetHead.field}`;
      evalGlobals = entry.moduleGlobals ?? mod.checked.globals;
      defSpan = mod.defSpans?.get(targetHead.field);
      defUri = mod.defUris?.get(targetHead.field) ?? mod.uri;
      headSpan = targetHead.span ?? headSpan;
      modHoverInfo = { span: targetHead.target.span, modName: targetHead.target.name, uri: mod.uri };
    } else if (
      entry &&
      entry.tag === "TypeAlias" &&
      ((entry.univParams?.length ?? 0) > 0 || explicitUnivLevels !== undefined) &&
      mod.checked.declOrder.includes(targetHead.field)
    ) {
      targetTypeDef = entry;
      targetDeclName = targetHead.field;
      globalTermName = `${targetHead.target.name}::${targetHead.field}`;
      evalGlobals = entry.moduleGlobals ?? mod.checked.globals;
      defSpan = mod.defSpans?.get(targetHead.field);
      defUri = mod.defUris?.get(targetHead.field) ?? mod.uri;
      headSpan = targetHead.span ?? headSpan;
      modHoverInfo = { span: targetHead.target.span, modName: targetHead.target.name, uri: mod.uri };
    }
  }

  if (!targetDef && !targetEnumCtorDef && !targetTypeDef) {
    return null;
  }

  const targetUnivParams = (targetDef?.univParams ?? targetEnumCtorDef?.univParams ?? targetTypeDef?.univParams) ?? [];
  const hasUniv = targetUnivParams.length > 0 || explicitUnivLevels !== undefined;

  let typeAliasParams: GlobalFnParam[] = [];
  let typeAliasRetCore: CoreTerm = { tag: "Sort", level: 1 };
  if (targetTypeDef) {
    let curTyC: CoreTerm = targetTypeDef.fullTyCore ?? quote(0, targetTypeDef.ty);
    while (curTyC.tag === "Pi") {
      typeAliasParams.push({ name: curTyC.name, ty: curTyC.domain, isProp: false });
      curTyC = curTyC.codomain;
    }
    typeAliasRetCore = curTyC;
  }

  const allTargetParams: ReadonlyArray<GlobalFnParam> = targetDef
    ? targetDef.params
    : targetEnumCtorDef
      ? [
          ...targetEnumCtorDef.params.map((p) => ({ name: p.name, ty: p.ty, isProp: false, ...(p.implicit ? { implicit: true } : {}) })),
          ...targetEnumCtorDef.indices.map((idx) => ({ name: idx.name, ty: idx.ty, isProp: false })),
        ]
      : typeAliasParams;

  const hasImplicit = allTargetParams.some((p) => p.implicit);
  const targetIsLocal =
    (targetDef !== undefined && ctx.globals.get(targetDeclName) === targetDef) ||
    (targetEnumCtorDef !== undefined && ctx.globals.get(targetDeclName) === targetEnumCtorDef) ||
    (targetTypeDef !== undefined && ctx.globals.get(targetDeclName) === targetTypeDef);
  const isRecCall =
    targetIsLocal &&
    ctx.recCheck !== undefined &&
    (ctx.recCheck.declName === targetDeclName || (ctx.recCheck.mutualTargets?.has(targetDeclName) ?? false));

  if (!hasImplicit && !isRecCall && !hasUniv) {
    return null;
  }

  if (explicitUnivLevels !== undefined && explicitUnivLevels.length !== targetUnivParams.length) {
    throw new OwlError(
      "Type",
      `'${targetDeclName}' expects ${targetUnivParams.length} universe argument(s), got ${explicitUnivLevels.length}`,
      ctx.source,
      expr.span,
    );
  }

  if (spine.args.length === 0 && explicitUnivLevels === undefined && !isRecCall) {
    if (!hasUniv && (!hasImplicit || expected === null)) {
      return null;
    }
    if (allTargetParams.filter((p) => !p.implicit).length > 0) {
      return null;
    }
  }

  let implicitCount = 0;
  while (implicitCount < allTargetParams.length && allTargetParams[implicitCount]!.implicit) {
    implicitCount += 1;
  }
  const implicitParams = allTargetParams.slice(0, implicitCount);
  const explicitParams = allTargetParams.slice(implicitCount);

  const isZeroArgCall =
    explicitParams.length === 0 &&
    spine.args.length >= 1 &&
    spine.emptyCalls[0] === true;

  if (!isZeroArgCall && spine.args.length < explicitParams.length) {
    throw new OwlError(
      "Type",
      `'${targetDeclName}' expects ${explicitParams.length} explicit argument(s), got ${spine.args.length}`,
      ctx.source,
      expr.span,
    );
  }

  const callArgs = isZeroArgCall
    ? []
    : spine.args.slice(0, explicitParams.length);
  const extraArgs = isZeroArgCall
    ? spine.args.slice(1)
    : spine.args.slice(explicitParams.length);

  if (isRecCall && targetDef) {
    verifyRecursiveCallArgs(ctx, targetDeclName, allTargetParams.length, implicitCount, callArgs, expr.span);
  }

  const uSolved = new Map<string, LevelExpr>();
  const uMetaNames = new Set<string>();
  const uMetaList: string[] = [];
  if (explicitUnivLevels !== undefined) {
    for (let i = 0; i < targetUnivParams.length; i++) {
      uSolved.set(targetUnivParams[i]!, validateLevelExpr(ctx, explicitUnivLevels[i]!, expr.span));
    }
  } else {
    for (let i = 0; i < targetUnivParams.length; i++) {
      const mn = `?u_${ctx.env.length}_${i}`;
      uMetaNames.add(mn);
      uMetaList.push(mn);
    }
  }
  const currentUSubst = (): ReadonlyMap<string, LevelExpr> => {
    const m = new Map<string, LevelExpr>();
    for (let i = 0; i < targetUnivParams.length; i++) {
      if (explicitUnivLevels !== undefined) {
        m.set(targetUnivParams[i]!, uSolved.get(targetUnivParams[i]!)!);
      } else {
        const mn = uMetaList[i]!;
        m.set(targetUnivParams[i]!, uSolved.get(mn) ?? { tag: "Param", name: mn });
      }
    }
    return m;
  };
  const evalWithCurU = (evalEnv: ReadonlyArray<Value>, core: CoreTerm): Value => {
    const s = currentUSubst();
    return evalCore(evalEnv, evalGlobals, s.size > 0 ? substUnivInCore(core, s) : core);
  };

  const baseMetaLevel = ctx.env.length + 10000;
  const solved = new Map<number, Value>();
  const metaLevels = new Set<number>();
  const metaVars: Value[] = [];
  for (let i = 0; i < implicitParams.length; i++) {
    const lvl = baseMetaLevel + i;
    const p = implicitParams[i]!;
    const domVal = evalWithCurU(
      metaVars.map((mv, idx) => solved.get(baseMetaLevel + idx) ?? mv),
      p.ty,
    );
    const mv = makeNeutralVar(lvl, `?${p.name}`, domVal);
    metaLevels.add(lvl);
    metaVars.push(mv);
  }

  const currentMetaEnv = (): Value[] => metaVars.map((mv, i) => solved.get(baseMetaLevel + i) ?? mv);
  const targetRetCore: CoreTerm = targetDef
    ? (targetDef.tag === "Fn" ? targetDef.retType : targetDef.goal)
    : targetEnumCtorDef
      ? makeSortCore(targetEnumCtorDef.sortLevelExpr ?? { tag: "Lit", value: targetEnumCtorDef.sortLevel })
      : typeAliasRetCore;

  if (expected !== null && extraArgs.length === 0 && (implicitParams.length > 0 || uMetaList.length > 0)) {
    const dummyExplicitEnv = [...currentMetaEnv()];
    for (let k = 0; k < explicitParams.length; k++) {
      const ep = explicitParams[k]!;
      const eTy = evalWithCurU(dummyExplicitEnv, ep.ty);
      dummyExplicitEnv.push(makeNeutralVar(baseMetaLevel + metaVars.length + k, ep.name, eTy));
    }
    const retWithMetas = evalWithCurU(dummyExplicitEnv, targetRetCore);
    unifyPattern(metaLevels, solved, retWithMetas, expected, ctx.env.length, ctx.env.length, uMetaNames, uSolved);
  }

  const explicitCoreArgs: CoreTerm[] = [];
  const explicitValArgs: Value[] = [];
  const explicitPending: boolean[] = [];
  for (let k = 0; k < explicitParams.length; k++) {
    const ep = explicitParams[k]!;
    const paramEnv = [...currentMetaEnv(), ...explicitValArgs];
    const paramTy = evalWithCurU(paramEnv, ep.ty);
    const argRes = checkExprWithMetaTy(
      ctx,
      callArgs[k]!,
      paramTy,
      metaLevels,
      solved,
      () => evalWithCurU([...currentMetaEnv(), ...explicitValArgs], ep.ty),
      ctx.env.length,
      uMetaNames,
      uSolved,
    );
    explicitCoreArgs.push(argRes.term);
    explicitValArgs.push(argRes.val);
    explicitPending.push(argRes.pending);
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

  if (explicitUnivLevels === undefined && uMetaList.length > 0) {
    for (let i = 0; i < implicitParams.length; i++) {
      const pTyWithU = evalWithCurU(finalImplicitVals.slice(0, i), implicitParams[i]!.ty);
      if (pTyWithU.tag === "VSort") {
        const argSortVal = makeVSort(typeOfTypeLevel(ctx, finalImplicitVals[i]!));
        unifyLevelEq(uMetaNames, uSolved, levelOfSort(pTyWithU), levelOfSort(argSortVal));
      }
    }
  }

  const finalUnivArgs: LevelExpr[] = [];
  if (targetUnivParams.length > 0) {
    if (explicitUnivLevels !== undefined) {
      for (let i = 0; i < targetUnivParams.length; i++) {
        finalUnivArgs.push(uSolved.get(targetUnivParams[i]!)!);
      }
    } else {
      for (let i = 0; i < targetUnivParams.length; i++) {
        const mn = uMetaList[i]!;
        const uv = uSolved.get(mn);
        if (!uv) {
          throw new OwlError(
            "Type",
            `Cannot infer universe level '${targetUnivParams[i]!}' in call to '${targetDeclName}'; write ${targetDeclName}@{...}`,
            ctx.source,
            expr.span,
          );
        }
        finalUnivArgs.push(normalizeLevel(uv));
      }
    }
  }

  const finalUSubst = buildUnivSubst(targetUnivParams, finalUnivArgs);
  const evalFinal = (evalEnv: ReadonlyArray<Value>, core: CoreTerm): Value =>
    evalCore(evalEnv, evalGlobals, finalUSubst ? substUnivInCore(core, finalUSubst) : core);

  for (let k = 0; k < explicitParams.length; k++) {
    if (!explicitPending[k]) continue;
    const ep = explicitParams[k]!;
    const finalParamTy = evalFinal(
      [...finalImplicitVals, ...explicitValArgs.slice(0, k)],
      ep.ty,
    );
    const rechecked = check(ctx, callArgs[k]!, finalParamTy);
    explicitCoreArgs[k] = rechecked;
    explicitValArgs[k] = evalCore(ctx.env, ctx.globals, rechecked);
  }

  for (let i = 0; i < implicitParams.length; i++) {
    const p = implicitParams[i]!;
    const domVal = evalFinal(finalImplicitVals.slice(0, i), p.ty);
    verifySynthesizedImplicitArg(ctx, p.name, domVal, finalImplicitVals[i]!, expr.span);
  }

  const univCoreField = finalUnivArgs.length > 0 ? { univArgs: finalUnivArgs } : {};

  if (modHoverInfo) {
    recordHover(
      ctx,
      modHoverInfo.span,
      hooBlock(`(module) ${modHoverInfo.modName}`),
      modHoverInfo.uri ? { line: 1, col: 1, offset: 0, length: 0 } : undefined,
      modHoverInfo.uri,
    );
  }

  if (targetEnumCtorDef) {
    if (extraArgs.length > 0) {
      throw new OwlError(
        "Type",
        `'${targetDeclName}' expects ${explicitParams.length} explicit argument(s), got ${spine.args.length}`,
        ctx.source,
        expr.span,
      );
    }
    const enumFullTy = targetEnumCtorDef.typeCtorTy ?? makeVSort(targetEnumCtorDef.sortLevelExpr ?? { tag: "Lit", value: targetEnumCtorDef.sortLevel });
    recordHover(
      ctx,
      headSpan,
      formatEnumHover(targetEnumCtorDef),
      defSpan,
      defUri,
    );
    const allArgCores = [...finalImplicitCores, ...explicitCoreArgs];
    const retSortLE = finalUSubst && targetEnumCtorDef.sortLevelExpr
      ? substLevel(targetEnumCtorDef.sortLevelExpr, finalUSubst)
      : (targetEnumCtorDef.sortLevelExpr ?? { tag: "Lit" as const, value: targetEnumCtorDef.sortLevel });
    if (allArgCores.length === 0 && (targetEnumCtorDef.params.length + targetEnumCtorDef.indices.length) > 0) {
      return {
        term: { tag: "Global", name: globalTermName, ...univCoreField },
        ty: evalFinal([], targetEnumCtorDef.typeCtorTyCore ?? quote(0, enumFullTy)),
      };
    }
    return {
      term: {
        tag: "EnumType",
        enumName: targetEnumCtorDef.name,
        ...(targetEnumCtorDef.enumId !== undefined ? { enumId: targetEnumCtorDef.enumId } : {}),
        ...univCoreField,
        ...(allArgCores.length > 0 ? { typeArgs: allArgCores } : {}),
      },
      ty: makeVSort(retSortLE),
    };
  }

  if (targetTypeDef) {
    recordHover(
      ctx,
      headSpan,
      formatTypeAliasHover(targetDeclName, targetTypeDef),
      defSpan,
      defUri,
    );
    let term: CoreTerm = { tag: "Global", name: globalTermName, ...univCoreField };
    for (const ic of finalImplicitCores) {
      term = { tag: "App", fn: term, arg: ic };
    }
    for (const ec of explicitCoreArgs) {
      term = { tag: "App", fn: term, arg: ec };
    }
    let curTy = evalFinal([...finalImplicitVals, ...explicitValArgs], targetRetCore);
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

  const resolvedDef = targetDef!;
  recordHover(
    ctx,
    headSpan,
    resolvedDef.tag === "Law"
      ? formatLawHover(targetDeclName, resolvedDef.univParams, resolvedDef.params, resolvedDef.goal)
      : formatFnHover(targetDeclName, resolvedDef),
    defSpan,
    defUri,
  );

  let term: CoreTerm = { tag: "Global", name: globalTermName, ...univCoreField };
  for (const ic of finalImplicitCores) {
    term = { tag: "App", fn: term, arg: ic };
  }
  for (const ec of explicitCoreArgs) {
    term = { tag: "App", fn: term, arg: ec };
  }

  let curTy = evalFinal([...finalImplicitVals, ...explicitValArgs], targetRetCore);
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

function mentionsExactNeutral(neu: Neutral, targetLevel: number): boolean {
  switch (neu.tag) {
    case "NVar":
      return neu.level === targetLevel;
    case "NGlobal":
      return false;
    case "NApp":
      return mentionsExactNeutral(neu.fn, targetLevel) || mentionsExactLevel(neu.arg, targetLevel);
    case "NField":
      return mentionsExactNeutral(neu.target, targetLevel);
    case "NUnary":
      return mentionsExactNeutral(neu.expr, targetLevel);
    case "NBin":
      return mentionsExactLevel(neu.left, targetLevel) || mentionsExactLevel(neu.right, targetLevel);
    case "NIf":
      return mentionsExactNeutral(neu.cond, targetLevel) || neu.env.length > targetLevel;
    case "NMatch":
      return (
        mentionsExactNeutral(neu.scrutinee, targetLevel) ||
        neu.typeArgs.some((a) => mentionsExactLevel(a, targetLevel)) ||
        neu.cases.some((c) => c.env.length > targetLevel)
      );
  }
}

function mentionsExactLevel(val: Value, targetLevel: number): boolean {
  switch (val.tag) {
    case "VSort":
    case "VPrimType":
    case "VNat":
    case "VInt":
    case "VBool":
    case "VString":
    case "VUnit":
    case "VProof":
    case "VHostFn":
      return false;
    case "VNeutral":
      return mentionsExactNeutral(val.neu, targetLevel);
    case "VRecFn":
      return val.args.some((a) => mentionsExactLevel(a, targetLevel));
    case "VPi":
      return mentionsExactLevel(val.domain, targetLevel) || val.codomain.env.length > targetLevel;
    case "VLam":
      return mentionsExactLevel(val.domain, targetLevel) || val.body.env.length > targetLevel;
    case "VRecordType":
      return val.env.length > targetLevel;
    case "VRecord":
      for (const v of val.fields.values()) {
        if (mentionsExactLevel(v, targetLevel)) return true;
      }
      return false;
    case "VEnumType":
      return val.typeArgs.some((a) => mentionsExactLevel(a, targetLevel));
    case "VEnumVal":
      return val.fields.some((f) => mentionsExactLevel(f.val, targetLevel));
    case "VEqType":
      return (
        mentionsExactLevel(val.ty, targetLevel) ||
        mentionsExactLevel(val.left, targetLevel) ||
        mentionsExactLevel(val.right, targetLevel)
      );
  }
}

function refineOneIndexPair(
  ctx: CheckCtx,
  sIdx: Value,
  cIdx: Value,
  scrutDepth: number,
): CheckCtx {
  // Peel matching successor offsets iteratively so large constant offsets do not
  // overflow the stack or depend on unrelated outer parameter counts.
  let guard = 0;
  while (guard < 100000) {
    if (sIdx.tag === "VNat" && cIdx.tag === "VNat") return ctx;
    const sp = extractNatPred(sIdx);
    const cp = extractNatPred(cIdx);
    if (sp === null || cp === null) break;
    if (sp === sIdx && cp === cIdx) break;
    sIdx = sp;
    cIdx = cp;
    guard += 1;
  }
  if (
    sIdx.tag === "VNeutral" &&
    sIdx.neu.tag === "NVar" &&
    cIdx.tag === "VNeutral" &&
    cIdx.neu.tag === "NVar" &&
    sIdx.neu.level === cIdx.neu.level
  ) {
    return ctx;
  }
  if (
    sIdx.tag === "VNeutral" &&
    sIdx.neu.tag === "NVar" &&
    sIdx.neu.level < scrutDepth &&
    !mentionsExactLevel(cIdx, sIdx.neu.level)
  ) {
    return refineCtxAtLevel(ctx, sIdx.neu.level, cIdx);
  }
  if (
    cIdx.tag === "VNeutral" &&
    cIdx.neu.tag === "NVar" &&
    cIdx.neu.level >= scrutDepth &&
    cIdx.neu.level < ctx.env.length &&
    !mentionsExactLevel(sIdx, cIdx.neu.level)
  ) {
    return refineCtxAtLevel(ctx, cIdx.neu.level, sIdx);
  }
  if (sIdx.tag === "VNat" && cIdx.tag === "VNat") {
    return ctx;
  }
  if (
    sIdx.tag === "VEnumVal" &&
    cIdx.tag === "VEnumVal" &&
    !sIdx.isProp &&
    !cIdx.isProp &&
    (sIdx.enumId ?? sIdx.enumName) === (cIdx.enumId ?? cIdx.enumName) &&
    sIdx.variant === cIdx.variant
  ) {
    let cur = ctx;
    for (let i = 0; i < sIdx.fields.length && i < cIdx.fields.length; i++) {
      cur = refineOneIndexPair(cur, sIdx.fields[i]!.val, cIdx.fields[i]!.val, scrutDepth);
    }
    return cur;
  }
  return ctx;
}

function canEliminateEnumIntoTarget(ctx: CheckCtx, scrutTy: VType, enumDef: GlobalEnumDef): boolean {
  const scrutLevel = typeOfTypeLevel(ctx, scrutTy);
  if (levelLeq({ tag: "Lit", value: 1 }, scrutLevel)) {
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
    if (
      v.fields.every(
        (f, idx) =>
          Boolean(f.isProp) ||
          (Boolean(f.implicit) &&
            fixedByReturnIndices.has(idx) &&
            (f.ty.tag === "Sort" || f.ty.tag === "Var")),
      )
    ) {
      return true;
    }
  }
  return false;
}

function surfaceExprMentionsFreeName(
  node: unknown,
  name: string,
  shadowed: ReadonlySet<string> = new Set(),
  visited = new Set<object>(),
): boolean {
  if (typeof node !== "object" || node === null) return false;
  if (visited.has(node as object)) return false;
  visited.add(node as object);
  const rec = node as Record<string, unknown>;
  switch (rec.tag) {
    case "Var":
      return rec.name === name && !shadowed.has(name);
    case "Let": {
      if (surfaceExprMentionsFreeName(rec.ty, name, shadowed, visited)) return true;
      if (surfaceExprMentionsFreeName(rec.val, name, shadowed, visited)) return true;
      const next = rec.name === name ? new Set([...shadowed, name]) : shadowed;
      return surfaceExprMentionsFreeName(rec.body, name, next, visited);
    }
    case "Lam": {
      if (surfaceExprMentionsFreeName(rec.paramType, name, shadowed, visited)) return true;
      const next = rec.param === name ? new Set([...shadowed, name]) : shadowed;
      return surfaceExprMentionsFreeName(rec.body, name, next, visited);
    }
    case "Pi": {
      if (surfaceExprMentionsFreeName(rec.domain, name, shadowed, visited)) return true;
      const next = rec.param === name ? new Set([...shadowed, name]) : shadowed;
      return surfaceExprMentionsFreeName(rec.codomain, name, next, visited);
    }
    case "Match": {
      if (surfaceExprMentionsFreeName(rec.scrutinee, name, shadowed, visited)) return true;
      if (rec.returnMotive !== undefined) {
        const motiveShadowed = rec.asName === name ? new Set([...shadowed, name]) : shadowed;
        if (surfaceExprMentionsFreeName(rec.returnMotive, name, motiveShadowed, visited)) return true;
      }
      if (Array.isArray(rec.cases)) {
        for (const c of rec.cases) {
          if (typeof c !== "object" || c === null) continue;
          const caseRec = c as Record<string, unknown>;
          const bindings = Array.isArray(caseRec.bindings) ? (caseRec.bindings as unknown[]) : [];
          const next = bindings.includes(name) ? new Set([...shadowed, name]) : shadowed;
          if (surfaceExprMentionsFreeName(caseRec.body, name, next, visited)) return true;
        }
      }
      return false;
    }
    case "RecordType": {
      let cur = shadowed;
      if (Array.isArray(rec.fields)) {
        for (const f of rec.fields) {
          if (typeof f !== "object" || f === null) continue;
          const fr = f as Record<string, unknown>;
          if (surfaceExprMentionsFreeName(fr.ty, name, cur, visited)) return true;
          if (fr.name === name) cur = new Set([...cur, name]);
        }
      }
      return false;
    }
    default:
      for (const [k, v] of Object.entries(rec)) {
        if (
          k === "span" || k === "nameSpan" || k === "bindingSpans" || k === "variantSpan" ||
          k === "qualifierSpan" || k === "paramSpan" || k === "asSpan"
        ) continue;
        if (Array.isArray(v)) {
          if (v.some((item) => surfaceExprMentionsFreeName(item, name, shadowed, visited))) return true;
        } else if (typeof v === "object" && v !== null) {
          if (surfaceExprMentionsFreeName(v, name, shadowed, visited)) return true;
        }
      }
      return false;
  }
}

function maxFreeLevelTypeForEscape(ty: VType): number {
  if (ty.tag !== "VRecordType") {
    return maxFreeLevelValue(ty);
  }
  let max = -1;
  const prevFields: Value[] = [];
  for (let i = 0; i < ty.fields.length; i++) {
    const f = ty.fields[i]!;
    let fVal: Value;
    try {
      fVal = evalCore([...ty.env, ...prevFields], ty.globals, f.ty);
    } catch {
      fVal = { tag: "VSort", level: 1 };
    }
    max = Math.max(max, maxFreeLevelValue(fVal));
    prevFields.push(makeNeutralVar(-1000000 - i, f.name, fVal));
  }
  return max;
}

function checkMatch(
  ctx: CheckCtx,
  expr: Extract<SurfaceExpr, { tag: "Match" }>,
  expected: VType | null,
): { readonly term: CoreTerm; readonly ty: VType } {
  const outerExpected = expected;
  const scrut = infer(ctx, expr.scrutinee);
  const scrutBinding = expr.scrutinee.tag === "Var" ? findLocalBinding(ctx, expr.scrutinee.name) : undefined;
  const inheritedSubtermParam = scrutBinding
    ? (scrutBinding.subtermOfParam ?? scrutBinding.rootParamIndex)
    : undefined;
  const scrutineeLevel =
    scrut.term.tag === "Var" ? ctx.env.length - 1 - scrut.term.index : -1;
  const scrutVal = evalCore(ctx.env, ctx.globals, scrut.term);

  // Nat induction / recursion match (`case 0n => ...` / `case Zero => ...`, `case Succ(k) => ...`)
  if (scrut.ty.tag === "VPrimType" && scrut.ty.kind === "Nat") {
    let natMotiveTerm: CoreTerm | null = null;
    if (expr.returnMotive !== undefined) {
      const asName = expr.asName ?? "_";
      if (expr.asSpan) {
        recordHover(
          ctx,
          expr.asSpan,
          hooBlock(`(match) ${asName}: Nat`),
          expr.asSpan,
        );
      }
      const motiveCtx = pushLocal(ctx, asName, scrut.ty, false, expr.asSpan, { kind: "match" });
      const mRes = checkIsType(motiveCtx, expr.returnMotive);
      natMotiveTerm = mRes.term;
      const motiveAtScrut = evalCore([...ctx.env, scrutVal], ctx.globals, natMotiveTerm);
      if (outerExpected !== null && !isSubType(ctx.env.length, motiveAtScrut, outerExpected)) {
        throw new OwlError(
          "Type",
          `Match return motive type mismatch:\n  Expected: ${prettyValue(ctx.env.length, outerExpected, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, motiveAtScrut, localNames(ctx))}`,
          ctx.source,
          expr.returnMotive.span ?? expr.span,
        );
      }
      expected = motiveAtScrut;
    }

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
      let branchNatVal: Value;
      if (c.variant === "Zero") {
        if (c.bindings.length !== 0) {
          throw new OwlError("Type", `Nat 'Zero' case expects 0 bindings, got ${c.bindings.length}`, ctx.source, c.span);
        }
        if (c.variantSpan) {
          recordHover(ctx, c.variantSpan, hooBlock("0n : Nat"), c.variantSpan);
        }
        branchNatVal = { tag: "VNat", value: 0n };
        if (scrutineeLevel >= 0) {
          branchCtx = refineCtxAtLevel(branchCtx, scrutineeLevel, branchNatVal);
        }
      } else {
        if (c.bindings.length !== 1) {
          throw new OwlError("Type", `Nat 'Succ' case expects 1 binding (k), got ${c.bindings.length}`, ctx.source, c.span);
        }
        const kName = c.bindings[0]!;
        const kSpan = c.bindingSpans?.[0];
        if (c.variantSpan) {
          recordHover(ctx, c.variantSpan, hooBlock("Succ(k: Nat) : Nat"), c.variantSpan);
        }
        if (kSpan) {
          recordHover(branchCtx, kSpan, hooBlock(`(pattern) ${kName}: Nat`), kSpan);
        }
        branchCtx = pushLocal(
          branchCtx,
          kName,
          { tag: "VPrimType", kind: "Nat" },
          false,
          kSpan,
          {
            kind: "pattern",
            ...(inheritedSubtermParam !== undefined
              ? { subtermOfParam: inheritedSubtermParam, subtermAppArity: 0 }
              : {}),
          },
        );
        const kVar = branchCtx.env[branchCtx.env.length - 1]!;
        branchNatVal = evalBin("+", "Nat", kVar, { tag: "VNat", value: 1n });
        if (scrutineeLevel >= 0) {
          branchCtx = refineCtxAtLevel(branchCtx, scrutineeLevel, branchNatVal);
        }
      }

      let bodyCore: CoreTerm;
      if (natMotiveTerm !== null) {
        const refinedExpected = evalCore(
          [...branchCtx.env.slice(0, ctx.env.length), branchNatVal],
          ctx.globals,
          natMotiveTerm,
        );
        bodyCore = check(branchCtx, c.body, refinedExpected);
      } else if (inferredBranchTy !== null) {
        const expectedAtParent = quote(ctx.env.length, inferredBranchTy);
        const refinedExpected = evalCore(branchCtx.env.slice(0, ctx.env.length), ctx.globals, expectedAtParent);
        bodyCore = check(branchCtx, c.body, refinedExpected);
      } else {
        const inf = infer(branchCtx, c.body);
        if (maxFreeLevelTypeForEscape(inf.ty) >= ctx.env.length) {
          throw new OwlError(
            "Type",
            `Inferred match result type escapes a branch-local binder: '${prettyValue(branchCtx.env.length, inf.ty, localNames(branchCtx))}'`,
            ctx.source,
            c.body.span,
          );
        }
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
  const enumDef = resolveEnumDef(ctx, enumName, scrut.ty.enumId);
  if (!enumDef) {
    throw new OwlError("Type", `Unknown enum '${enumName}'`, ctx.source, expr.scrutinee.span);
  }

  let motiveInfo: { readonly term: CoreTerm; readonly sortLevel: number } | null = null;
  if (expr.returnMotive !== undefined) {
    const asName = expr.asName ?? "_";
    if (expr.asSpan) {
      recordHover(
        ctx,
        expr.asSpan,
        hooBlock(`(match) ${asName}: ${formatTypeCode(ctx, scrut.ty)}`),
        expr.asSpan,
      );
    }
    const motiveCtx = pushLocal(ctx, asName, scrut.ty, isPropType(ctx, scrut.ty), expr.asSpan, { kind: "match" });
    const mRes = checkIsType(motiveCtx, expr.returnMotive);
    motiveInfo = { term: mRes.term, sortLevel: mRes.sortLevel };
    const motiveAtScrut = evalCore([...ctx.env, scrutVal], ctx.globals, mRes.term);
    if (outerExpected !== null && !isSubType(ctx.env.length, motiveAtScrut, outerExpected)) {
      throw new OwlError(
        "Type",
        `Match return motive type mismatch:\n  Expected: ${prettyValue(ctx.env.length, outerExpected, localNames(ctx))}\n  Actual:   ${prettyValue(ctx.env.length, motiveAtScrut, localNames(ctx))}`,
        ctx.source,
        expr.returnMotive.span ?? expr.span,
      );
    }
    expected = motiveAtScrut;
  }

  if (!canEliminateEnumIntoTarget(ctx, scrut.ty, enumDef) && expected !== null && !isPropType(ctx, expected)) {
    throw new OwlError(
      "Type",
      `Cannot eliminate inductive Prop '${enumName}' into non-Prop type '${prettyValue(ctx.env.length, expected, localNames(ctx))}' (large elimination is restricted to empty or singleton all-Prop inductives)`,
      ctx.source,
      expr.span,
    );
  }

  const scrutUnivArgs = scrut.ty.univArgs;
  const scrutUSubst = buildUnivSubst(enumDef.univParams, scrutUnivArgs);
  const substU = (core: CoreTerm): CoreTerm => (scrutUSubst ? substUnivInCore(core, scrutUSubst) : core);
  const enumGlobals = enumDef.moduleGlobals ?? ctx.globals;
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
        const fTy = evalCore(dummyFieldEnv, enumGlobals, substU(vf.ty));
        dummyFieldEnv.push(makeNeutralVar(dummyLvlBase + i, vf.name, fTy));
      }
      let incompatible = false;
      const isTypeLevelIndexValue = (v: Value): boolean =>
        v.tag === "VSort" ||
        v.tag === "VPrimType" ||
        v.tag === "VPi" ||
        v.tag === "VRecordType" ||
        v.tag === "VEnumType" ||
        v.tag === "VEqType" ||
        v.tag === "VProof";
      const emptyMatchExpectedProp = expected !== null && isPropType(ctx, expected);
      for (let j = 0; j < vDef.returnIndices.length; j++) {
        const cIdx = evalCore(dummyFieldEnv, enumGlobals, substU(vDef.returnIndices[j]!));
        const sIdx = scrutIdxSlice[j]!;
        if (
          areDefinitelyDisjoint(sIdx, cIdx) &&
          !(
            expr.cases.length === 0 &&
            !emptyMatchExpectedProp &&
            (isTypeLevelIndexValue(sIdx) || isTypeLevelIndexValue(cIdx))
          )
        ) {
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
    if (c.enumQualifier !== undefined) {
      const qEntry = ctx.globals.get(c.enumQualifier) ?? ctx.enumDefs.get(c.enumQualifier);
      const qualifierMatches =
        qEntry?.tag === "Enum" &&
        (qEntry === enumDef ||
          (qEntry.enumId !== undefined && qEntry.enumId === enumDef?.enumId));
      if (!qualifierMatches) {
        throw new OwlError(
          "Type",
          `Variant qualifier '${c.enumQualifier}' does not match enum '${enumName}'`,
          ctx.source,
          c.span,
        );
      }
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
        formatEnumHover(enumDef),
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
        const fVal = evalCore(hoverEnv, enumGlobals, f.ty);
        if (!f.implicit) {
          fieldsSigParts.push(`${f.name}: ${prettyValue(paramSlice.length + fi, fVal, hoverNames)}`);
        }
        hoverEnv.push(makeNeutralVar(paramSlice.length + fi, f.name, fVal));
        hoverNames.push(f.name);
      }
      const sig = vExplFields.length === 0 ? `${enumName}.${vDef.name}` : `${enumName}.${vDef.name}(${fieldsSigParts.join(", ")})`;
      recordHover(ctx, c.variantSpan, hooBlock(`(variant) ${sig}`), variantDefSpan, variantDefUri);
    }

    let branchCtx = ctx;
    const rawFieldVars: Value[] = [];
    for (let i = 0; i < vDef.fields.length; i++) {
      const fDef = vDef.fields[i]!;
      const bName = fullBindings[i]!;
      const bSpan = fullBindingSpans[i];
      const fTy = evalCore([...paramSlice, ...rawFieldVars], enumGlobals, substU(fDef.ty));
      if (bSpan) {
        recordHover(
          branchCtx,
          bSpan,
          hooBlock(`(pattern) ${bName}: ${prettyValue(branchCtx.env.length, fTy, localNames(branchCtx))}`),
          bSpan,
        );
      }
      branchCtx = pushLocal(
        branchCtx,
        bName,
        fTy,
        Boolean(fDef.isProp) || isPropType(branchCtx, fTy),
        bSpan,
        {
          kind: "pattern",
          ...(inheritedSubtermParam !== undefined && fDef.recAppArity !== undefined
            ? { subtermOfParam: inheritedSubtermParam, subtermAppArity: fDef.recAppArity }
            : {}),
        },
      );
      rawFieldVars.push(branchCtx.env[branchCtx.env.length - 1]!);
    }

    if (vDef.returnIndices && scrutIdxSlice.length === vDef.returnIndices.length) {
      for (let j = 0; j < vDef.returnIndices.length; j++) {
        const curFieldVals = vDef.fields.map((_, idx) => branchCtx.env[ctx.env.length + idx]!);
        const cIdx = evalCore([...paramSlice, ...curFieldVals], enumGlobals, substU(vDef.returnIndices[j]!));
        const sIdx = evalCore(
          branchCtx.env.slice(0, ctx.env.length),
          ctx.globals,
          quote(ctx.env.length, scrutIdxSlice[j]!),
        );
        branchCtx = refineOneIndexPair(branchCtx, sIdx, cIdx, ctx.env.length);
      }
      for (let j = 0; j < vDef.returnIndices.length; j++) {
        const curFieldVals = vDef.fields.map((_, idx) => branchCtx.env[ctx.env.length + idx]!);
        const cIdx = evalCore([...paramSlice, ...curFieldVals], enumGlobals, substU(vDef.returnIndices[j]!));
        const sIdx = evalCore(
          branchCtx.env.slice(0, ctx.env.length),
          ctx.globals,
          quote(ctx.env.length, scrutIdxSlice[j]!),
        );
        if (!conv(branchCtx.env.length, sIdx, cIdx)) {
          const idxEqProp: VType = {
            tag: "VEqType",
            ty: evalCore(
              [...paramSlice, ...scrutIdxSlice.slice(0, j)],
              enumGlobals,
              substU(enumDef.indices[j]!.ty),
            ),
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
      ...(enumDef.enumId !== undefined ? { enumId: enumDef.enumId } : {}),
      ...(scrutUnivArgs && scrutUnivArgs.length > 0 ? { univArgs: scrutUnivArgs } : {}),
      variant: vDef.name,
      fields: refinedFieldVars,
      ...(scrut.ty.isProp ? { isProp: true } : {}),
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

    const checkPropFieldEscape = (branchResultTy: VType, resultCtx: CheckCtx): void => {
      if (enumDef.sortLevel !== 0) return;
      if (isPropType(resultCtx, branchResultTy)) return;
      for (let fi = 0; fi < vDef.fields.length; fi++) {
        const fDef = vDef.fields[fi]!;
        if (!fDef.isProp && fDef.implicit && fDef.ty.tag === "Var") {
          const bindName = fullBindings[fi] ?? fDef.name;
          if (surfaceExprMentionsFreeName(c.body, bindName)) {
            throw new OwlError(
              "Type",
              `Cannot eliminate implicit runtime data '${bindName}' from inductive Prop '${enumName}' into a data-producing branch`,
              ctx.source,
              c.body.span ?? c.span,
            );
          }
        }
      }
    };

    let bodyCore: CoreTerm;
    if (motiveInfo !== null) {
      const refinedExpected = evalCore(
        [...branchCtx.env.slice(0, ctx.env.length), refinedEnumVal],
        ctx.globals,
        motiveInfo.term,
      );
      checkPropFieldEscape(refinedExpected, branchCtx);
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
      checkPropFieldEscape(refinedExpected, branchCtx);
      bodyCore = check(branchCtx, c.body, refinedExpected);
    } else {
      const inf = infer(branchCtx, c.body);
      if (!canEliminateEnumIntoTarget(ctx, scrut.ty, enumDef) && !isPropType(branchCtx, inf.ty)) {
        throw new OwlError(
          "Type",
          `Cannot eliminate inductive Prop '${enumName}' into non-Prop type '${prettyValue(branchCtx.env.length, inf.ty, localNames(branchCtx))}'`,
          ctx.source,
          c.body.span,
        );
      }
      checkPropFieldEscape(inf.ty, branchCtx);
      if (maxFreeLevelTypeForEscape(inf.ty) >= ctx.env.length) {
        throw new OwlError(
          "Type",
          `Inferred match result type escapes a branch-local binder: '${prettyValue(branchCtx.env.length, inf.ty, localNames(branchCtx))}'`,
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
      ...(enumDef.enumId !== undefined ? { enumId: enumDef.enumId } : {}),
      ...(enumTypeArgs.length > 0 ? { typeArgs: enumTypeArgs.map((a) => quote(ctx.env.length, a)) } : {}),
      scrutinee: scrut.term,
      cases: coreCases,
    },
    ty: inferredBranchTy ?? expected ?? { tag: "VPrimType", kind: "Unit" },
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
    case "Sort": {
      const rawLe = expr.levelExpr ?? { tag: "Lit" as const, value: expr.level };
      const le = validateLevelExpr(ctx, rawLe, expr.span);
      return {
        term: makeSortCore(le),
        ty: makeVSort(addOffset(le, 1)),
      };
    }

    case "UnivInst": {
      const elab = tryElaborateSpine(ctx, expr, null);
      if (elab) {
        return elab;
      }
      throw new OwlError(
        "Type",
        `Cannot apply universe arguments '@{...}' to expression '${expr.target.tag}'`,
        ctx.source,
        expr.span,
      );
    }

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
          const prefix = b.bindingKind ? `(${b.bindingKind}) ` : "";
          recordHover(
            ctx,
            expr.span,
            hooBlock(`${prefix}${b.name}: ${formatTypeCode(ctx, b.ty)}`),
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
        if (ctx.recCheck && (ctx.recCheck.declName === expr.name || ctx.recCheck.mutualTargets?.has(expr.name))) {
          throw new OwlError(
            "Type",
            `Recursive reference to '${expr.name}' must be fully applied with structurally decreasing arguments`,
            ctx.source,
            expr.span,
          );
        }
        if ((g.univParams?.length ?? 0) > 0) {
          const spineElab = tryElaborateSpine(ctx, expr, null);
          if (spineElab) {
            return spineElab;
          }
          throw new OwlError(
            "Type",
            `Universe-polymorphic declaration '${expr.name}' requires universe arguments '@{...}' or call arguments to infer them`,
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
            formatFnHover(expr.name, g),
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
            formatTypeAliasHover(expr.name, g),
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
            formatEnumHover(g),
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
            term: {
              tag: "EnumType",
              enumName: g.name,
              ...(g.enumId !== undefined ? { enumId: g.enumId } : {}),
            },
            ty: { tag: "VSort", level: g.sortLevel },
          };
        }
        if (g.tag === "Law") {
          const lawTy = evalCore([], evalGlobals, g.fullType);
          recordHover(
            ctx,
            expr.span,
            formatLawHover(expr.name, g.univParams, g.params, g.goal),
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
      const domIsProp = isZeroLevel(dom.sortExpr);
      const paramDefSpan = expr.paramSpan ?? expr.span;
      if (expr.paramSpan && expr.param !== "_") {
        recordHover(
          ctx,
          expr.paramSpan,
          hooBlock(`(parameter) ${expr.param}: ${formatTypeCode(ctx, dom.value)}`),
          paramDefSpan,
        );
      }
      const nextCtx = pushLocal(ctx, expr.param, dom.value, domIsProp, paramDefSpan, { kind: "parameter" });
      const cod = checkIsType(nextCtx, expr.codomain);
      const piSort = piSortLevel(dom.sortExpr, cod.sortExpr);
      return {
        term: { tag: "Pi", name: expr.param, domain: dom.term, codomain: cod.term },
        ty: makeVSort(piSort),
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
          hooBlock(`(parameter) ${expr.param}: ${formatTypeCode(ctx, dom.value)}`),
          paramDefSpan,
        );
      }
      const nextCtx = pushLocal(ctx, expr.param, dom.value, domIsProp, paramDefSpan, { kind: "parameter" });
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
      if (expr.emptyCall) {
        let isZeroParamFn = false;
        if (expr.fn.tag === "Var") {
          if (!findLocalBinding(ctx, expr.fn.name)) {
            const direct = ctx.globals.get(expr.fn.name);
            if ((direct?.tag === "Fn" || direct?.tag === "Law") && direct.params.length === 0) {
              isZeroParamFn = true;
            }
          }
        } else if (
          expr.fn.tag === "Field" &&
          expr.fn.target.tag === "Var" &&
          !findLocalBinding(ctx, expr.fn.target.name)
        ) {
          const mod = !ctx.globals.get(expr.fn.target.name)
            ? ctx.modules.get(expr.fn.target.name)
            : undefined;
          const direct = mod?.checked.globals.get(expr.fn.field);
          if ((direct?.tag === "Fn" || direct?.tag === "Law") && direct.params.length === 0) {
            isZeroParamFn = true;
          }
        }
        if (isZeroParamFn) {
          return infer(ctx, expr.fn);
        }
      }
      const spineElab = tryElaborateSpine(ctx, expr, null);
      if (spineElab) {
        return spineElab;
      }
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
          hooBlock(`(let) ${expr.name}: ${formatTypeCode(ctx, valTy)}`),
          expr.nameSpan,
        );
      }
      const nextCtx: CheckCtx = {
        moduleId: ctx.moduleId,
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
            bindingKind: "let",
            ...(expr.nameSpan !== undefined ? { defSpan: expr.nameSpan } : {}),
          },
        ],
        env: [...ctx.env, valVal],
        source: ctx.source,
        ...(ctx.univParams !== undefined ? { univParams: ctx.univParams } : {}),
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
        ty: makeVSort(info.sortExpr),
      };
    }

    case "RecordLit": {
      if (expr.spread !== null) {
        const base = infer(ctx, expr.spread);
        if (base.ty.tag !== "VRecordType") {
          unwrapRecordType(ctx, base.ty, undefined, expr.spread.span);
        }
        return {
          term: check(ctx, expr, base.ty),
          ty: base.ty,
        };
      }

      if (expr.fields.length > 0) {
        const firstInf = infer(ctx, expr.fields[0]!.val);
        if (firstInf.ty.tag === "VSort" && !isZeroLevel(levelOfSort(firstInf.ty))) {
          const info = checkIsType(ctx, expr);
          return {
            term: info.term,
            ty: makeVSort(info.sortExpr),
          };
        }
      }

      const seenInferredFields = new Set<string>();
      const inferredFields = expr.fields.map((f) => {
        if (seenInferredFields.has(f.name)) {
          throw new OwlError("Type", `Duplicate field '${f.name}' in record literal`, ctx.source, f.span ?? expr.span);
        }
        seenInferredFields.add(f.name);
        return {
          name: f.name,
          res: infer(ctx, f.val),
          span: f.span,
        };
      });

      const sig = recordSigKey(inferredFields.map((f) => f.name));
      const fieldDefMap = ctx.collector?.recordFieldSpans.get(sig);
      const fieldUriMap = ctx.collector?.fieldDefUris.get(sig);
      for (const f of inferredFields) {
        if (f.span) {
          recordHover(
            ctx,
            f.span,
            hooBlock(`(field) ${f.name}: ${prettyValue(ctx.env.length, f.res.ty, localNames(ctx))}`),
            fieldDefMap?.get(f.name),
            fieldUriMap?.get(f.name),
          );
        }
      }

      return {
        term: {
          tag: "RecordLit",
          fields: inferredFields.map((f) => {
            const isProp = isPropType(ctx, f.res.ty);
            const typeErased = !isProp && isSortFamilyType(f.res.ty, ctx.env.length);
            const erased = isProp || typeErased;
            return {
              name: f.name,
              val: f.res.term,
              ...(isProp ? { proofTy: quote(ctx.env.length, f.res.ty) } : {}),
              ...(erased ? { erased: true } : {}),
              ...(typeErased ? { typeErased: true } : {}),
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
            formatEnumHover(g),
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
              ? hooBlock(`(variant) ${g.name}.${variant.name}: ${g.name}`)
              : hooBlock(`(variant) ${g.name}.${variant.name}: ${prettyValue(0, built.ty, [])}`),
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
            hooBlock(`(module) ${expr.target.name}`),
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
              formatEnumHover(entry),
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
              term: {
                tag: "EnumType",
                enumName: entry.name,
                ...(entry.enumId !== undefined ? { enumId: entry.enumId } : {}),
              },
              ty: { tag: "VSort", level: entry.sortLevel },
            };
          }
          if (entry.tag === "TypeAlias") {
            if ((entry.univParams?.length ?? 0) > 0) {
              const spineElab = tryElaborateSpine(ctx, expr, null);
              if (spineElab) return spineElab;
            }
            recordHover(
              ctx,
              expr.span,
              formatTypeAliasHover(expr.field, entry),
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
              formatFnHover(expr.field, entry),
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
            formatLawHover(expr.field, entry.univParams, entry.params, entry.goal),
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
          const enumDef = resolveEnumDef(ctx, typeVal.enumName, typeVal.enumId);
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
            typeVal.univArgs,
          );
          recordHover(
            ctx,
            expr.span,
            hooBlock(`(variant) ${enumDef.name}.${variant.name}: ${prettyValue(ctx.env.length, built.ty, localNames(ctx))}`),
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
        hooBlock(`(field) ${expr.field}: ${prettyValue(ctx.env.length, f.ty, localNames(ctx))}`),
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
      if (op === "+" || op === "-" || op === "*" || op === "/" || op === "%") {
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
        if (!isDecidableEqDataType(ctx, eqTy)) {
          throw new OwlError(
            "Type",
            `Boolean operator '${op}' requires a decidable runtime data type, got '${prettyValue(ctx.env.length, eqTy, localNames(ctx))}' (use '===' for propositional equality)`,
            ctx.source,
            expr.span,
          );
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
      if (isPropType(ctx, p.ty.ty)) {
        throw new OwlError(
          "Proof",
          `Cannot apply 'injection' to an equality of Prop proofs (proof irrelevance)`,
          ctx.source,
          expr.span,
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
        !p.ty.left.isProp &&
        !p.ty.right.isProp &&
        (p.ty.left.enumId ?? p.ty.left.enumName) === (p.ty.right.enumId ?? p.ty.right.enumName) &&
        p.ty.left.variant === p.ty.right.variant
      ) {
        const enumName = p.ty.left.enumName;
        const variantName = p.ty.left.variant;
        const enumDef = resolveEnumDef(ctx, enumName, p.ty.left.enumId);
        const vDef = enumDef?.variants.find((v) => v.name === variantName);
        const fieldDef = vDef?.fields[expr.fieldIndex];
        const lField = p.ty.left.fields[expr.fieldIndex];
        const rField = p.ty.right.fields[expr.fieldIndex];
        if (enumDef && enumDef.sortLevel > 0 && fieldDef && lField && rField) {
          const typeArgs = p.ty.ty.tag === "VEnumType" ? p.ty.ty.typeArgs : [];
          const univArgs = p.ty.ty.tag === "VEnumType" ? p.ty.ty.univArgs : undefined;
          const uSubst = buildUnivSubst(enumDef.univParams, univArgs);
          const fTyCore = uSubst ? substUnivInCore(fieldDef.ty, uSubst) : fieldDef.ty;
          const fieldEnvLeft = [
            ...typeArgs.slice(0, enumDef.params.length),
            ...p.ty.left.fields.slice(0, expr.fieldIndex).map((f) => f.val),
          ];
          const fieldEnvRight = [
            ...typeArgs.slice(0, enumDef.params.length),
            ...p.ty.right.fields.slice(0, expr.fieldIndex).map((f) => f.val),
          ];
          const enumGlobals = enumDef.moduleGlobals ?? ctx.globals;
          const fieldTyLeft = evalCore(fieldEnvLeft, enumGlobals, fTyCore);
          const fieldTyRight = evalCore(fieldEnvRight, enumGlobals, fTyCore);
          if (!conv(ctx.env.length, fieldTyLeft, fieldTyRight)) {
            throw new OwlError(
              "Proof",
              `Cannot apply 'injection' to dependent field #${expr.fieldIndex} when preceding fields differ in type`,
              ctx.source,
              expr.span,
            );
          }
          return {
            term: { tag: "Proof", kind: "Injection" },
            ty: { tag: "VEqType", ty: fieldTyLeft, left: lField.val, right: rField.val },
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
    case "Decide":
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
  readonly retSortExpr: LevelExpr;
  readonly retSortLevel: number;
  readonly fullTypeCore: CoreTerm;
} {
  let curCtx = ctx;
  const paramDefs: GlobalFnParam[] = [];
  for (let i = 0; i < params.length; i++) {
    const p = params[i]!;
    const tyInfo = checkIsType(curCtx, p.ty);
    const isProp = isZeroLevel(tyInfo.sortExpr);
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
        hooBlock(`(parameter) ${p.name}: ${formatTypeCode(curCtx, tyInfo.value)}`),
        p.span,
      );
    }
    curCtx = pushLocal(
      curCtx,
      p.name,
      tyInfo.value,
      isProp,
      p.span,
      { kind: "parameter", ...(markRootParams ? { rootParamIndex: i } : {}) },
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
    retSortExpr: retInfo.sortExpr,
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
      if (entry.enumId) {
        ctx.enumDefs.set(entry.enumId, entry);
      }
      if (!ctx.enumDefs.has(entry.name)) {
        ctx.enumDefs.set(entry.name, entry);
      }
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

    let hoverMd = hooBlock(item.imported);
    if (entry.tag === "TypeAlias") {
      hoverMd = formatTypeAliasHover(item.imported, entry);
    } else if (entry.tag === "Enum") {
      hoverMd = formatEnumHover(entry);
    } else if (entry.tag === "Fn") {
      hoverMd = formatFnHover(item.imported, entry);
    } else if (entry.tag === "Law") {
      hoverMd = formatLawHover(item.imported, entry.univParams, entry.params, entry.goal);
    }
    recordHover(ctx, item.importedSpan, hoverMd, localDefSpan, remoteDefUri);
    if (item.localSpan.offset !== item.importedSpan.offset) {
      recordHover(ctx, item.localSpan, hoverMd, localDefSpan, remoteDefUri);
    }
  }
}

interface PreparedEnumHeader {
  readonly decl: Extract<SurfaceDecl, { tag: "EnumDecl" }>;
  readonly enumCtx: CheckCtx;
  readonly enumParamCtx: CheckCtx;
  readonly enumParams: ReadonlyArray<{ readonly name: string; readonly ty: CoreTerm; readonly implicit?: boolean }>;
  readonly enumIndices: ReadonlyArray<{ readonly name: string; readonly ty: CoreTerm }>;
  readonly neutralParamNames: ReadonlyArray<string>;
  readonly neutralIndexNames: ReadonlyArray<string>;
  readonly targetSortExpr: LevelExpr;
  readonly targetSortLevel: number;
  readonly typeCtorVal?: Value;
  readonly typeCtorTy?: Value;
  readonly typeCtorTerm?: CoreTerm;
  readonly typeCtorTyCore?: CoreTerm;
  readonly prelimEnumDef: GlobalEnumDef;
}

function prepareEnumHeader(
  ctx: CheckCtx,
  decl: Extract<SurfaceDecl, { tag: "EnumDecl" }>,
  source: string,
): PreparedEnumHeader {
  const enumUnivSet = validateUnivParams(decl.univParams, source, decl.nameSpan ?? decl.span);
  const enumCtx = withUnivParams(ctx, enumUnivSet);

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
        const peeledHead = peelUnivHead(sp.head).inner;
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

  let enumParamCtx = enumCtx;
  const enumParams: Array<{ readonly name: string; readonly ty: CoreTerm; readonly implicit?: boolean }> = [];
  const neutralParamNames: string[] = [];
  for (const p of paramDecls) {
    const pInfo = checkIsType(enumParamCtx, p.ty);
    const isProp = isZeroLevel(pInfo.sortExpr);
    enumParams.push({ name: p.name, ty: pInfo.term, ...(p.implicit ? { implicit: true } : {}) });
    neutralParamNames.push(p.name);
    if (p.span) {
      recordHover(
        enumParamCtx,
        p.span,
        hooBlock(`(parameter) ${p.name}: ${formatTypeCode(enumParamCtx, pInfo.value)}`),
        p.span,
      );
    }
    enumParamCtx = pushLocal(enumParamCtx, p.name, pInfo.value, isProp, p.span, { kind: "parameter" });
  }

  let enumHeaderCtx = enumParamCtx;
  const enumIndices: Array<{ readonly name: string; readonly ty: CoreTerm }> = [];
  const neutralIndexNames: string[] = [];
  for (const idxP of indexDecls) {
    const iInfo = checkIsType(enumHeaderCtx, idxP.ty);
    const isProp = isZeroLevel(iInfo.sortExpr);
    enumIndices.push({ name: idxP.name, ty: iInfo.term });
    neutralIndexNames.push(idxP.name);
    if (idxP.span) {
      recordHover(
        enumHeaderCtx,
        idxP.span,
        hooBlock(`(index) ${idxP.name}: ${formatTypeCode(enumHeaderCtx, iInfo.value)}`),
        idxP.span,
      );
    }
    enumHeaderCtx = pushLocal(enumHeaderCtx, idxP.name, iInfo.value, isProp, idxP.span, { kind: "index" });
  }

  let targetSortExpr: LevelExpr = { tag: "Lit", value: 1 };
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
    targetSortExpr = levelOfSort(sortVal);
  }
  const targetSortLevel = targetSortExpr.tag === "Lit" ? targetSortExpr.value : 1;

  const allHeaderBinders = [...enumParams, ...enumIndices];
  const univParamExprs =
    decl.univParams && decl.univParams.length > 0
      ? decl.univParams.map((u) => ({ tag: "Param" as const, name: u }))
      : undefined;

  let typeCtorVal: Value | undefined;
  let typeCtorTy: Value | undefined;
  let typeCtorTerm: CoreTerm | undefined;
  let typeCtorTyCore: CoreTerm | undefined;
  const enumId = `${ctx.moduleId}::${decl.name}`;
  if (allHeaderBinders.length > 0) {
    let ctorTerm: CoreTerm = {
      tag: "EnumType",
      enumName: decl.name,
      enumId,
      ...(univParamExprs ? { univArgs: univParamExprs } : {}),
      typeArgs: allHeaderBinders.map((_, idx) => ({
        tag: "Var",
        index: allHeaderBinders.length - 1 - idx,
        debugName: allHeaderBinders[idx]!.name,
      })),
    };
    let ctorTyCore: CoreTerm = makeSortCore(targetSortExpr);
    for (let i = allHeaderBinders.length - 1; i >= 0; i--) {
      const ep = allHeaderBinders[i]!;
      ctorTerm = { tag: "Lam", name: ep.name, domain: ep.ty, body: ctorTerm };
      ctorTyCore = { tag: "Pi", name: ep.name, domain: ep.ty, codomain: ctorTyCore };
    }
    typeCtorTerm = ctorTerm;
    typeCtorTyCore = ctorTyCore;
    typeCtorVal = evalCore([], ctx.globals, ctorTerm);
    typeCtorTy = evalCore([], ctx.globals, ctorTyCore);
  }

  const prelimEnumDef: GlobalEnumDef = {
    tag: "Enum",
    name: decl.name,
    enumId,
    ...(decl.univParams && decl.univParams.length > 0 ? { univParams: decl.univParams } : {}),
    params: enumParams,
    indices: enumIndices,
    sortLevel: targetSortLevel,
    sortLevelExpr: targetSortExpr,
    variants: [],
    ...(typeCtorVal !== undefined ? { typeCtorVal } : {}),
    ...(typeCtorTy !== undefined ? { typeCtorTy } : {}),
    ...(typeCtorTerm !== undefined ? { typeCtorTerm } : {}),
    ...(typeCtorTyCore !== undefined ? { typeCtorTyCore } : {}),
    moduleGlobals: ctx.globals,
  };

  return {
    decl,
    enumCtx,
    enumParamCtx,
    enumParams,
    enumIndices,
    neutralParamNames,
    neutralIndexNames,
    targetSortExpr,
    targetSortLevel,
    ...(typeCtorVal !== undefined ? { typeCtorVal } : {}),
    ...(typeCtorTy !== undefined ? { typeCtorTy } : {}),
    ...(typeCtorTerm !== undefined ? { typeCtorTerm } : {}),
    ...(typeCtorTyCore !== undefined ? { typeCtorTyCore } : {}),
    prelimEnumDef,
  };
}

function finalizeEnumDeclVariants(
  ctx: CheckCtx,
  header: PreparedEnumHeader,
  targetNames: ReadonlySet<string>,
  source: string,
  collector?: AnalysisCollector,
): GlobalEnumDef {
  const { decl, enumParamCtx, enumParams, enumIndices, targetSortExpr, targetSortLevel } = header;
  const seenVariants = new Set<string>();
  const variants: GlobalEnumVariant[] = [];
  const variantSpanMap = new Map<string, Span>();

  for (const v of decl.variants) {
    if (seenVariants.has(v.name)) {
      throw new OwlError("Type", `Duplicate variant '${v.name}' in enum '${decl.name}'`, source, v.span);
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
      readonly recAppArity?: number;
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
      if (!isZeroLevel(targetSortExpr) && !levelLeq(fTy.sortExpr, targetSortExpr)) {
        throw new OwlError(
          "Type",
          `Universe predicativity violation: variant '${decl.name}.${v.name}' field '${f.name}' exceeds inductive sort`,
          source,
          f.span ?? v.span,
        );
      }
      const fTyNormalized = quote(variantCtx.env.length, fTy.value);
      checkStrictlyPositive(
        variantCtx,
        targetNames,
        decl.name,
        enumParams.length,
        targetSortExpr,
        fTyNormalized,
        fields.length,
        source,
        f.span ?? v.span,
      );
      let curCore = fTyNormalized;
      let piCount = 0;
      while (curCore.tag === "Pi") {
        piCount += 1;
        curCore = curCore.codomain;
      }
      const recAppArity =
        piCount === 0
          ? 0
          : curCore.tag === "EnumType" && targetNames.has(curCore.enumName)
            ? piCount
            : undefined;
      const fIsProp = isZeroLevel(fTy.sortExpr);
      fields.push({
        name: f.name,
        ty: fTy.term,
        ...(f.implicit ? { implicit: true } : {}),
        ...(fIsProp ? { isProp: true } : {}),
        ...(recAppArity !== undefined ? { recAppArity } : {}),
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
      const expectedEnumId = header.prelimEnumDef.enumId;
      if (
        retInfo.value.tag !== "VEnumType" ||
        retInfo.value.enumName !== decl.name ||
        (expectedEnumId !== undefined && retInfo.value.enumId !== expectedEnumId) ||
        retInfo.value.typeArgs.length !== enumParams.length + enumIndices.length
      ) {
        throw new OwlError(
          "Type",
          `Variant '${decl.name}.${v.name}' return type must be an application of '${decl.name}'`,
          source,
          v.returnType.span,
        );
      }
      const declUnivParams = decl.univParams ?? [];
      if (declUnivParams.length > 0) {
        const retUniv = retInfo.value.univArgs;
        if (
          !retUniv ||
          retUniv.length !== declUnivParams.length ||
          retUniv.some((lev, idx) => !levelEq(lev, { tag: "Param", name: declUnivParams[idx]! }))
        ) {
          throw new OwlError(
            "Type",
            `Variant '${decl.name}.${v.name}' return type universe arguments must match the inductive's universe parameters`,
            source,
            v.returnType.span,
          );
        }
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
      recordHover(ctx, v.nameSpan, hooBlock(`(variant) ${decl.name}.${sig}`), v.nameSpan);
    }
  }

  if (collector) {
    collector.enumVariantSpans.set(decl.name, variantSpanMap);
  }
  return {
    tag: "Enum",
    name: decl.name,
    enumId: header.prelimEnumDef.enumId!,
    ...(decl.univParams && decl.univParams.length > 0 ? { univParams: decl.univParams } : {}),
    params: enumParams,
    indices: enumIndices,
    sortLevel: targetSortLevel,
    sortLevelExpr: targetSortExpr,
    variants,
    ...(header.typeCtorVal !== undefined ? { typeCtorVal: header.typeCtorVal } : {}),
    ...(header.typeCtorTy !== undefined ? { typeCtorTy: header.typeCtorTy } : {}),
    ...(header.typeCtorTerm !== undefined ? { typeCtorTerm: header.typeCtorTerm } : {}),
    ...(header.typeCtorTyCore !== undefined ? { typeCtorTyCore: header.typeCtorTyCore } : {}),
    moduleGlobals: ctx.globals,
  };
}

function solveMutualRecParams(
  decls: ReadonlyArray<{ readonly name: string; readonly totalParams: number }>,
  calls: ReadonlyArray<MutualCallRecord>,
  source: string,
): Map<string, number> {
  if (calls.length === 0) {
    return new Map();
  }
  const participating = new Set<string>();
  for (const c of calls) {
    participating.add(c.caller);
    participating.add(c.callee);
  }
  const activeDecls = decls.filter((d) => participating.has(d.name));
  const assignment = new Map<string, number>();

  const isPartialValid = (): boolean => {
    for (const c of calls) {
      const aCaller = assignment.get(c.caller);
      const aCallee = assignment.get(c.callee);
      if (aCaller === undefined || aCallee === undefined) {
        continue;
      }
      const ok = c.pairs.some((p) => p.callerParam === aCaller && p.calleeParam === aCallee);
      if (!ok) return false;
    }
    return true;
  };

  const search = (idx: number): boolean => {
    if (idx === activeDecls.length) {
      return true;
    }
    const d = activeDecls[idx]!;
    for (let k = 0; k < d.totalParams; k++) {
      assignment.set(d.name, k);
      if (isPartialValid() && search(idx + 1)) {
        return true;
      }
      assignment.delete(d.name);
    }
    return false;
  };

  if (!search(0)) {
    throw new OwlError(
      "Type",
      "Mutually recursive functions do not decrease on a consistent structural parameter",
      source,
      calls[0]?.span,
    );
  }
  return assignment;
}

export function checkProgram(
  decls: ReadonlyArray<SurfaceDecl>,
  source: string,
  collector?: AnalysisCollector,
  options?: CheckOptions,
): CheckedProgram {
  const modules = options?.modules ?? new Map<string, ImportedModuleInfo>();
  const ctx = emptyCtx(source, collector, modules, options?.moduleId);
  const declOrder: string[] = [];
  const laws: LawCheckResult[] = [];

  for (const [modName, mod] of modules) {
    for (const [eName, eVal] of mod.checked.enumDefs) {
      if (eVal.enumId && !ctx.enumDefs.has(eVal.enumId)) {
        ctx.enumDefs.set(eVal.enumId, eVal);
      }
      if (eVal.enumId && !ctx.globals.has(eVal.enumId)) {
        ctx.globals.set(eVal.enumId, eVal);
      }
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
              hooBlock(`(module) "${decl.specifier}"`),
              { line: 1, col: 1, offset: 0, length: 0 },
              mod.uri,
            );
          }
          for (const [eName, eVal] of mod.checked.enumDefs) {
            if (eVal.enumId && !ctx.enumDefs.has(eVal.enumId)) {
              ctx.enumDefs.set(eVal.enumId, eVal);
            }
            if (eVal.enumId && !ctx.globals.has(eVal.enumId)) {
              ctx.globals.set(eVal.enumId, eVal);
            }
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
            hooBlock(`(module) ${decl.moduleName}`),
            mod.uri ? { line: 1, col: 1, offset: 0, length: 0 } : undefined,
            mod.uri,
          );
          bindImportedItems(ctx, mod, decl.items, decl.moduleName);
          break;
        }

        case "TypeDecl": {
          registerDeclName(decl.name, decl.nameSpan ?? decl.span);
          const typeUnivSet = validateUnivParams(decl.univParams, source, decl.nameSpan ?? decl.span);
          let curCtx = withUnivParams(ctx, typeUnivSet);
          const paramDefs: Array<{ readonly name: string; readonly ty: CoreTerm; readonly isProp: boolean }> = [];
          for (const p of decl.params) {
            const pInfo = checkIsType(curCtx, p.ty);
            const isProp = isZeroLevel(pInfo.sortExpr);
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
          let fullTyCore: CoreTerm = makeSortCore(bodyInfo.sortExpr);
          for (let i = paramDefs.length - 1; i >= 0; i--) {
            const pd = paramDefs[i]!;
            fullTerm = { tag: "Lam", name: pd.name, domain: pd.ty, body: fullTerm };
            fullTyCore = { tag: "Pi", name: pd.name, domain: pd.ty, codomain: fullTyCore };
          }
          const value = evalCore([], ctx.globals, fullTerm);
          const ty = evalCore([], ctx.globals, fullTyCore);
          const typeAliasDef: GlobalTypeDef = {
            tag: "TypeAlias",
            name: decl.name,
            declId: `${ctx.moduleId}::${decl.name}`,
            ...(decl.univParams && decl.univParams.length > 0 ? { univParams: decl.univParams } : {}),
            value,
            ty,
            fullTerm,
            fullTyCore,
            moduleGlobals: ctx.globals,
          };
          ctx.globals.set(decl.name, typeAliasDef);
          declOrder.push(decl.name);
          recordHover(
            ctx,
            decl.nameSpan,
            formatTypeAliasHover(decl.name, typeAliasDef),
            decl.nameSpan,
          );
          break;
        }

        case "EnumDecl": {
          registerDeclName(decl.name, decl.nameSpan ?? decl.span);
          const header = prepareEnumHeader(ctx, decl, source);
          ctx.globals.set(decl.name, header.prelimEnumDef);
          ctx.enumDefs.set(decl.name, header.prelimEnumDef);
          if (header.prelimEnumDef.enumId) {
            ctx.globals.set(header.prelimEnumDef.enumId, header.prelimEnumDef);
            ctx.enumDefs.set(header.prelimEnumDef.enumId, header.prelimEnumDef);
          }
          let enumDef: GlobalEnumDef;
          try {
            enumDef = finalizeEnumDeclVariants(ctx, header, new Set([decl.name]), source, collector);
          } catch (enumErr) {
            ctx.globals.delete(decl.name);
            ctx.enumDefs.delete(decl.name);
            if (header.prelimEnumDef.enumId) {
              ctx.globals.delete(header.prelimEnumDef.enumId);
              ctx.enumDefs.delete(header.prelimEnumDef.enumId);
            }
            throw enumErr;
          }
          ctx.globals.set(decl.name, enumDef);
          ctx.enumDefs.set(decl.name, enumDef);
          if (enumDef.enumId) {
            ctx.globals.set(enumDef.enumId, enumDef);
            ctx.enumDefs.set(enumDef.enumId, enumDef);
          }
          declOrder.push(decl.name);
          recordHover(
            ctx,
            decl.nameSpan,
            formatEnumHover(enumDef),
            decl.nameSpan,
          );
          break;
        }

        case "FnDecl": {
          registerDeclName(decl.name, decl.nameSpan ?? decl.span);
          const fnUnivSet = validateUnivParams(decl.univParams, source, decl.nameSpan ?? decl.span);
          const fnBaseCtx = withUnivParams(ctx, fnUnivSet);
          const header = checkParamsHeader(fnBaseCtx, decl.params, decl.retType, true);
          const snapshotGlobals = new Map(ctx.globals);
          const placeholderBody = wrapLambdas(header.paramDefs, { tag: "Proof", kind: "Linear" });
          const prelimFn: GlobalFnDef = {
            tag: "Fn",
            name: decl.name,
            declId: `${ctx.moduleId}::${decl.name}`,
            ...(decl.univParams && decl.univParams.length > 0 ? { univParams: decl.univParams } : {}),
            params: header.paramDefs,
            retType: header.retTypeCore,
            fullType: header.fullTypeCore,
            body: placeholderBody,
            value: evalCore([], snapshotGlobals, placeholderBody),
            ...(header.paramDefs.length > 0 ? { recParamIndex: 0 } : {}),
            moduleGlobals: snapshotGlobals,
          };
          recordHover(
            ctx,
            decl.nameSpan,
            formatFnHover(decl.name, prelimFn),
            decl.nameSpan,
          );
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
            declId: `${ctx.moduleId}::${decl.name}`,
            ...(decl.univParams && decl.univParams.length > 0 ? { univParams: decl.univParams } : {}),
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
          const lawUnivSet = validateUnivParams(decl.univParams, source, decl.nameSpan ?? decl.span);
          const lawBaseCtx = withUnivParams(ctx, lawUnivSet);
          const header = checkParamsHeader(lawBaseCtx, decl.params, decl.goal, true);
          if (!isZeroLevel(header.retSortExpr)) {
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
            ...(decl.univParams && decl.univParams.length > 0 ? { univParams: decl.univParams } : {}),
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
              formatLawHover(decl.name, decl.univParams, header.paramDefs, header.retTypeCore, "verified"),
              decl.nameSpan,
            );
          } catch (proofErr) {
            ctx.globals.delete(decl.name);
            if (collector && proofErr instanceof OwlError) {
              recordHover(
                ctx,
                decl.nameSpan,
                formatLawHover(decl.name, decl.univParams, header.paramDefs, header.retTypeCore, "failed"),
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
          void goalDisplay;
          break;
        }

        case "MutualDecl": {
          if (decl.decls.length === 0) {
            throw new OwlError("Type", "'mutual' block cannot be empty", source, decl.span);
          }
          const allEnums = decl.decls.every(
            (d): d is Extract<SurfaceDecl, { tag: "EnumDecl" }> => d.tag === "EnumDecl",
          );
          const allFnsOrLaws = decl.decls.every(
            (d): d is Extract<SurfaceDecl, { tag: "FnDecl" | "LawDecl" }> =>
              d.tag === "FnDecl" || d.tag === "LawDecl",
          );
          if (!allEnums && !allFnsOrLaws) {
            throw new OwlError(
              "Type",
              `'mutual' block must contain either only inductive/enum declarations or only fn/law declarations`,
              source,
              decl.span,
            );
          }

          if (allEnums) {
            const headers: PreparedEnumHeader[] = [];
            const targetNames = new Set<string>();
            const finalized: GlobalEnumDef[] = [];
            try {
              for (const ed of decl.decls) {
                registerDeclName(ed.name, ed.nameSpan ?? ed.span);
                if (targetNames.has(ed.name)) {
                  throw new OwlError("Type", `Duplicate declaration '${ed.name}' in mutual block`, source, ed.nameSpan ?? ed.span);
                }
                targetNames.add(ed.name);
                const h = prepareEnumHeader(ctx, ed, source);
                headers.push(h);
                ctx.globals.set(ed.name, h.prelimEnumDef);
                ctx.enumDefs.set(ed.name, h.prelimEnumDef);
                if (h.prelimEnumDef.enumId) {
                  ctx.globals.set(h.prelimEnumDef.enumId, h.prelimEnumDef);
                  ctx.enumDefs.set(h.prelimEnumDef.enumId, h.prelimEnumDef);
                }
              }

              const baseH = headers[0]!;
              const baseUniv = baseH.decl.univParams ?? [];
              for (let hi = 1; hi < headers.length; hi++) {
                const curH = headers[hi]!;
                const curUniv = curH.decl.univParams ?? [];
                if (
                  curUniv.length !== baseUniv.length ||
                  curUniv.some((u, idx) => u !== baseUniv[idx])
                ) {
                  throw new OwlError(
                    "Type",
                    `All inductive types in a 'mutual' block must declare the same universe parameters`,
                    source,
                    curH.decl.nameSpan ?? curH.decl.span,
                  );
                }
                if (!levelEq(baseH.targetSortExpr, curH.targetSortExpr)) {
                  throw new OwlError(
                    "Type",
                    `All inductive types in a 'mutual' block must live in the same universe`,
                    source,
                    curH.decl.targetSort?.span ?? curH.decl.nameSpan ?? curH.decl.span,
                  );
                }
                if (curH.enumParams.length !== baseH.enumParams.length) {
                  throw new OwlError(
                    "Type",
                    `Mutually recursive inductive '${curH.decl.name}' has ${curH.enumParams.length} uniform parameter(s), mismatched with '${baseH.decl.name}' (${baseH.enumParams.length})`,
                    source,
                    curH.decl.nameSpan ?? curH.decl.span,
                  );
                }
                const env0: Value[] = [];
                const envI: Value[] = [];
                for (let k = 0; k < baseH.enumParams.length; k++) {
                  const p0 = evalCore(env0, ctx.globals, baseH.enumParams[k]!.ty);
                  const pi = evalCore(envI, ctx.globals, curH.enumParams[k]!.ty);
                  if (!conv(k, p0, pi)) {
                    throw new OwlError(
                      "Type",
                      `Mutually recursive inductive '${curH.decl.name}' parameter #${k + 1} type mismatches '${baseH.decl.name}'`,
                      source,
                      curH.decl.nameSpan ?? curH.decl.span,
                    );
                  }
                  const fresh = makeNeutralVar(k, baseH.enumParams[k]!.name, p0);
                  env0.push(fresh);
                  envI.push(fresh);
                }
              }

              for (const h of headers) {
                finalized.push(finalizeEnumDeclVariants(ctx, h, targetNames, source, collector));
              }
            } catch (enumErr) {
              for (const ed of decl.decls) {
                ctx.globals.delete(ed.name);
                ctx.enumDefs.delete(ed.name);
              }
              for (const h of headers) {
                if (h.prelimEnumDef.enumId) {
                  ctx.globals.delete(h.prelimEnumDef.enumId);
                  ctx.enumDefs.delete(h.prelimEnumDef.enumId);
                }
              }
              throw enumErr;
            }
            for (let i = 0; i < headers.length; i++) {
              const h = headers[i]!;
              const def = finalized[i]!;
              ctx.globals.set(def.name, def);
              ctx.enumDefs.set(def.name, def);
              if (def.enumId) {
                ctx.globals.set(def.enumId, def);
                ctx.enumDefs.set(def.enumId, def);
              }
              declOrder.push(def.name);
              recordHover(
                ctx,
                h.decl.nameSpan,
                formatEnumHover(def),
                h.decl.nameSpan,
              );
            }
            break;
          }

          const mutualTargets = new Map<string, number>();
          const preparedFns: Array<{
            readonly decl: Extract<SurfaceDecl, { tag: "FnDecl" | "LawDecl" }>;
            readonly header: ReturnType<typeof checkParamsHeader>;
            readonly prelimEntry: GlobalEntry;
          }> = [];
          const snapshotGlobals = new Map(ctx.globals);

          for (const d of decl.decls) {
            registerDeclName(d.name, d.nameSpan ?? d.span);
            if (mutualTargets.has(d.name)) {
              throw new OwlError("Type", `Duplicate declaration '${d.name}' in mutual block`, source, d.nameSpan ?? d.span);
            }
            const uSet = validateUnivParams(d.univParams, source, d.nameSpan ?? d.span);
            const baseCtx = withUnivParams(ctx, uSet);
            const header = checkParamsHeader(
              baseCtx,
              d.params,
              d.tag === "FnDecl" ? d.retType : d.goal,
              true,
            );
            mutualTargets.set(d.name, header.paramDefs.length);

            if (d.tag === "FnDecl") {
              const placeholderBody = wrapLambdas(header.paramDefs, { tag: "Proof", kind: "Linear" });
              const prelimFn: GlobalFnDef = {
                tag: "Fn",
                name: d.name,
                declId: `${ctx.moduleId}::${d.name}`,
                ...(d.univParams && d.univParams.length > 0 ? { univParams: d.univParams } : {}),
                params: header.paramDefs,
                retType: header.retTypeCore,
                fullType: header.fullTypeCore,
                body: placeholderBody,
                value: evalCore([], snapshotGlobals, placeholderBody),
                ...(header.paramDefs.length > 0 ? { recParamIndex: 0 } : {}),
                moduleGlobals: snapshotGlobals,
              };
              recordHover(
                ctx,
                d.nameSpan,
                formatFnHover(d.name, prelimFn),
                d.nameSpan,
              );
              preparedFns.push({ decl: d, header, prelimEntry: prelimFn });
              ctx.globals.set(d.name, prelimFn);
              snapshotGlobals.set(d.name, prelimFn);
            } else {
              if (!isZeroLevel(header.retSortExpr)) {
                throw new OwlError(
                  "Proof",
                  `Law '${d.name}' goal must be a Prop (Sort 0), got Type(${header.retSortLevel - 1})`,
                  source,
                  d.goal.span,
                );
              }
              const prelimLaw: GlobalLawDef = {
                tag: "Law",
                name: d.name,
                ...(d.univParams && d.univParams.length > 0 ? { univParams: d.univParams } : {}),
                params: header.paramDefs,
                goal: header.retTypeCore,
                fullType: header.fullTypeCore,
                moduleGlobals: snapshotGlobals,
              };
              preparedFns.push({ decl: d, header, prelimEntry: prelimLaw });
              ctx.globals.set(d.name, prelimLaw);
              snapshotGlobals.set(d.name, prelimLaw);
            }
          }

          const mutualCalls: MutualCallRecord[] = [];
          const fnItems = preparedFns.filter((p) => p.decl.tag === "FnDecl");
          const lawItems = preparedFns.filter((p) => p.decl.tag === "LawDecl");
          const checkedFnBodies = new Map<string, CoreTerm>();
          try {
            // Phase 1: Check all mutually recursive functions first
            for (const item of fnItems) {
              const recState: RecCheckState = {
                declName: item.decl.name,
                totalParams: item.header.paramDefs.length,
                recParamIndex: undefined,
                sawRecursiveCall: false,
                mutualTargets,
                mutualCalls,
              };
              const bodyCtx: CheckCtx = { ...item.header.innerCtx, recCheck: recState };
              checkedFnBodies.set(item.decl.name, check(bodyCtx, (item.decl as Extract<SurfaceDecl, { tag: "FnDecl" }>).body, item.header.retTypeVal));
            }
            const recParamMap = solveMutualRecParams(
              fnItems.map((p) => ({ name: p.decl.name, totalParams: p.header.paramDefs.length })),
              mutualCalls,
              source,
            );
            const finalMutualGlobals = new Map(ctx.globals);
            for (const item of fnItems) {
              const fnDecl = item.decl as Extract<SurfaceDecl, { tag: "FnDecl" }>;
              const bodyCore = checkedFnBodies.get(fnDecl.name)!;
              const fullBodyCore = wrapLambdas(item.header.paramDefs, bodyCore);
              const recIdx = recParamMap.get(fnDecl.name);
              const fnDef: GlobalFnDef = {
                tag: "Fn",
                name: fnDecl.name,
                declId: `${ctx.moduleId}::${fnDecl.name}`,
                ...(fnDecl.univParams && fnDecl.univParams.length > 0 ? { univParams: fnDecl.univParams } : {}),
                params: item.header.paramDefs,
                retType: item.header.retTypeCore,
                fullType: item.header.fullTypeCore,
                body: fullBodyCore,
                value: evalCore([], finalMutualGlobals, fullBodyCore),
                ...(recIdx !== undefined ? { innerBody: bodyCore, recParamIndex: recIdx } : {}),
                moduleGlobals: finalMutualGlobals,
              };
              finalMutualGlobals.set(fnDecl.name, fnDef);
              ctx.globals.set(fnDecl.name, fnDef);
              declOrder.push(fnDecl.name);
            }

            // Re-check function bodies against return types evaluated with the finalized
            // mutual definitions rather than preliminary proof placeholders.
            for (const item of fnItems) {
              const fnDecl = item.decl as Extract<SurfaceDecl, { tag: "FnDecl" }>;
              const recState: RecCheckState = {
                declName: fnDecl.name,
                totalParams: item.header.paramDefs.length,
                recParamIndex: undefined,
                sawRecursiveCall: false,
                mutualTargets,
                mutualCalls: [],
              };
              const paramCount = item.header.paramDefs.length;
              let bodyCtx: CheckCtx = {
                ...item.header.innerCtx,
                globals: ctx.globals,
                env: item.header.innerCtx.env.slice(0, Math.max(0, item.header.innerCtx.env.length - paramCount)),
                locals: item.header.innerCtx.locals.slice(0, Math.max(0, item.header.innerCtx.locals.length - paramCount)),
                recCheck: recState,
              };
              for (let pi = 0; pi < item.header.paramDefs.length; pi++) {
                const pd = item.header.paramDefs[pi]!;
                const pVal = evalCore(bodyCtx.env, ctx.globals, pd.ty);
                bodyCtx = pushLocal(
                  bodyCtx,
                  pd.name,
                  pVal,
                  pd.isProp,
                  fnDecl.params[pi]?.span,
                  { rootParamIndex: pi },
                );
              }
              const refreshedRetTy = evalCore(bodyCtx.env, ctx.globals, item.header.retTypeCore);
              check(bodyCtx, fnDecl.body, refreshedRetTy);
            }

            // Phase 2: Check all laws in the mutual block (collecting all calls before committing)
            const pendingLaws: Array<{
              readonly lawDecl: Extract<SurfaceDecl, { tag: "LawDecl" }>;
              readonly item: (typeof lawItems)[number];
              readonly lawDef: GlobalLawDef;
            }> = [];
            for (const item of lawItems) {
              const lawDecl = item.decl as Extract<SurfaceDecl, { tag: "LawDecl" }>;
              const recState: RecCheckState = {
                declName: lawDecl.name,
                totalParams: item.header.paramDefs.length,
                recParamIndex: undefined,
                sawRecursiveCall: false,
                mutualTargets,
                mutualCalls,
              };
              let lawInnerCtx: CheckCtx = withUnivParams(
                { ...ctx, recCheck: recState },
                validateUnivParams(lawDecl.univParams, source, lawDecl.nameSpan ?? lawDecl.span),
              );
              for (let pi = 0; pi < item.header.paramDefs.length; pi++) {
                const pd = item.header.paramDefs[pi]!;
                const pVal = evalCore(lawInnerCtx.env, ctx.globals, pd.ty);
                lawInnerCtx = pushLocal(
                  lawInnerCtx,
                  pd.name,
                  pVal,
                  pd.isProp,
                  lawDecl.params[pi]?.span,
                  { rootParamIndex: pi },
                );
              }
              const refreshedGoalVal = evalCore(lawInnerCtx.env, ctx.globals, item.header.retTypeCore);
              check(lawInnerCtx, lawDecl.proof, refreshedGoalVal);
              const lawDef: GlobalLawDef = {
                tag: "Law",
                name: lawDecl.name,
                ...(lawDecl.univParams && lawDecl.univParams.length > 0 ? { univParams: lawDecl.univParams } : {}),
                params: item.header.paramDefs,
                goal: item.header.retTypeCore,
                fullType: item.header.fullTypeCore,
                moduleGlobals: finalMutualGlobals,
              };
              pendingLaws.push({ lawDecl, item, lawDef });
            }

            // Verify global structural termination across BOTH fn and law mutual calls before committing laws
            solveMutualRecParams(
              preparedFns.map((p) => ({ name: p.decl.name, totalParams: p.header.paramDefs.length })),
              mutualCalls,
              source,
            );

            for (const { lawDecl, item, lawDef } of pendingLaws) {
              finalMutualGlobals.set(lawDecl.name, lawDef);
              ctx.globals.set(lawDecl.name, lawDef);
              laws.push({ name: lawDecl.name, goal: item.header.retTypeCore });
              recordHover(
                ctx,
                lawDecl.nameSpan,
                formatLawHover(lawDecl.name, lawDecl.univParams, item.header.paramDefs, item.header.retTypeCore, "verified"),
                lawDecl.nameSpan,
              );
              declOrder.push(lawDecl.name);
            }
          } catch (mutualErr) {
            for (const d of decl.decls) {
              ctx.globals.delete(d.name);
            }
            throw mutualErr;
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
