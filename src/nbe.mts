import type {
  CoreBinOpKind,
  CoreMatchCase,
  CoreTerm,
  DomainKind,
  PrimKind,
} from "./ast.mts";
import {
  type LevelExpr,
  levelEq,
  levelOfSort,
  makeSortCore,
  makeVSort,
  normalizeLevel,
  prettyLevel,
  prettyLevelInner,
  substLevel,
} from "./universe.mts";

export type VType = Value;

export interface Closure {
  readonly env: ReadonlyArray<Value>;
  readonly globals: GlobalEnv;
  readonly body: CoreTerm;
}

export interface GlobalFnParam {
  readonly name: string;
  readonly ty: CoreTerm;
  readonly isProp: boolean;
  readonly implicit?: boolean;
}

export interface GlobalFnDef {
  readonly tag: "Fn";
  readonly name: string;
  readonly declId?: string;
  readonly univParams?: ReadonlyArray<string>;
  readonly params: ReadonlyArray<GlobalFnParam>;
  readonly retType: CoreTerm;
  readonly fullType: CoreTerm;
  readonly body: CoreTerm;
  readonly value: Value;
  readonly innerBody?: CoreTerm;
  readonly recParamIndex?: number;
  readonly moduleGlobals?: GlobalEnv;
}

export interface GlobalTypeDef {
  readonly tag: "TypeAlias";
  readonly name: string;
  readonly declId?: string;
  readonly univParams?: ReadonlyArray<string>;
  readonly value: Value;
  readonly ty: Value;
  readonly fullTerm?: CoreTerm;
  readonly fullTyCore?: CoreTerm;
  readonly moduleGlobals?: GlobalEnv;
}

export interface GlobalEnumVariant {
  readonly name: string;
  readonly fields: ReadonlyArray<{
    readonly name: string;
    readonly ty: CoreTerm;
    readonly implicit?: boolean;
    readonly isProp?: boolean;
    readonly recAppArity?: number;
  }>;
  readonly returnIndices?: ReadonlyArray<CoreTerm>;
}

export interface GlobalEnumDef {
  readonly tag: "Enum";
  readonly name: string;
  readonly enumId?: string;
  readonly univParams?: ReadonlyArray<string>;
  readonly params: ReadonlyArray<{ readonly name: string; readonly ty: CoreTerm; readonly implicit?: boolean }>;
  readonly indices: ReadonlyArray<{ readonly name: string; readonly ty: CoreTerm }>;
  readonly sortLevel: number;
  readonly sortLevelExpr?: LevelExpr;
  readonly variants: ReadonlyArray<GlobalEnumVariant>;
  readonly typeCtorVal?: Value;
  readonly typeCtorTy?: Value;
  readonly typeCtorTerm?: CoreTerm;
  readonly typeCtorTyCore?: CoreTerm;
  readonly moduleGlobals?: GlobalEnv;
}

export interface GlobalLawDef {
  readonly tag: "Law";
  readonly name: string;
  readonly univParams?: ReadonlyArray<string>;
  readonly params: ReadonlyArray<GlobalFnParam>;
  readonly goal: CoreTerm;
  readonly fullType: CoreTerm;
  readonly moduleGlobals?: GlobalEnv;
}

export type GlobalEntry = GlobalFnDef | GlobalTypeDef | GlobalEnumDef | GlobalLawDef;
export type GlobalEnv = ReadonlyMap<string, GlobalEntry>;

export interface NeutralMatchCase {
  readonly variant: string;
  readonly bindings: ReadonlyArray<string>;
  readonly env: ReadonlyArray<Value>;
  readonly body: CoreTerm;
}

export type Neutral =
  | { readonly tag: "NVar"; readonly level: number; readonly debugName: string }
  | { readonly tag: "NGlobal"; readonly name: string; readonly declId?: string; readonly univArgs?: ReadonlyArray<LevelExpr> }
  | { readonly tag: "NApp"; readonly fn: Neutral; readonly arg: Value }
  | { readonly tag: "NField"; readonly target: Neutral; readonly field: string }
  | {
      readonly tag: "NIf";
      readonly cond: Neutral;
      readonly env: ReadonlyArray<Value>;
      readonly globals: GlobalEnv;
      readonly thenBranch: CoreTerm;
      readonly elseBranch: CoreTerm;
    }
  | {
      readonly tag: "NMatch";
      readonly enumName: string;
      readonly enumId?: string;
      readonly typeArgs: ReadonlyArray<Value>;
      readonly scrutinee: Neutral;
      readonly globals: GlobalEnv;
      readonly cases: ReadonlyArray<NeutralMatchCase>;
    }
  | { readonly tag: "NUnary"; readonly op: "!" | "-"; readonly expr: Neutral }
  | {
      readonly tag: "NBin";
      readonly op: CoreBinOpKind;
      readonly domainKind: DomainKind;
      readonly left: Value;
      readonly right: Value;
    };

export type Value =
  | { readonly tag: "VSort"; readonly level: number; readonly levelExpr?: LevelExpr }
  | { readonly tag: "VPrimType"; readonly kind: PrimKind }
  | { readonly tag: "VNat"; readonly value: bigint }
  | { readonly tag: "VInt"; readonly value: bigint }
  | { readonly tag: "VBool"; readonly value: boolean }
  | { readonly tag: "VString"; readonly value: string }
  | { readonly tag: "VUnit" }
  | {
      readonly tag: "VPi";
      readonly name: string;
      readonly domain: VType;
      readonly codomain: Closure;
    }
  | {
      readonly tag: "VLam";
      readonly name: string;
      readonly domain: VType;
      readonly body: Closure;
    }
  | {
      readonly tag: "VRecFn";
      readonly def: GlobalFnDef;
      readonly globals: GlobalEnv;
      readonly args: ReadonlyArray<Value>;
      readonly univArgs?: ReadonlyArray<LevelExpr>;
      readonly refName?: string;
    }
  | {
      readonly tag: "VRecordType";
      readonly env: ReadonlyArray<Value>;
      readonly globals: GlobalEnv;
      readonly fields: ReadonlyArray<{ readonly name: string; readonly ty: CoreTerm; readonly isProp?: boolean }>;
      readonly aliasName?: string;
      readonly aliasId?: string;
    }
  | {
      readonly tag: "VRecord";
      readonly fields: ReadonlyMap<string, Value>;
      readonly fieldMeta?: ReadonlyMap<string, { readonly erased?: boolean; readonly typeErased?: boolean }>;
    }
  | {
      readonly tag: "VEnumType";
      readonly enumName: string;
      readonly enumId?: string;
      readonly univArgs?: ReadonlyArray<LevelExpr>;
      readonly typeArgs: ReadonlyArray<Value>;
      readonly isProp?: boolean;
      readonly isData?: boolean;
    }
  | {
      readonly tag: "VEnumVal";
      readonly enumName: string;
      readonly enumId?: string;
      readonly univArgs?: ReadonlyArray<LevelExpr>;
      readonly typeArgs?: ReadonlyArray<Value>;
      readonly variant: string;
      readonly fields: ReadonlyArray<{ readonly name: string; readonly val: Value; readonly erased?: boolean }>;
      readonly isProp?: boolean;
      readonly isData?: boolean;
    }
  | {
      readonly tag: "VEqType";
      readonly ty: VType;
      readonly left: Value;
      readonly right: Value;
    }
  | { readonly tag: "VProof" }
  | { readonly tag: "VHostFn"; readonly name: string; readonly apply: (arg: Value) => Value }
  | { readonly tag: "VNeutral"; readonly ty: VType | null; readonly neu: Neutral };

function lookupEnumGlobal(
  globals: GlobalEnv,
  enumName: string,
  enumId?: string,
): GlobalEnumDef | undefined {
  if (enumId !== undefined) {
    const byId = globals.get(enumId);
    if (byId?.tag === "Enum") return byId;
  }
  const byName = globals.get(enumName);
  return byName?.tag === "Enum" ? byName : undefined;
}

export function globalEntryIdentity(entry: GlobalEntry): string | undefined {
  if (entry.tag === "Fn" || entry.tag === "TypeAlias") return entry.declId;
  if (entry.tag === "Enum") return entry.enumId;
  return undefined;
}

export function lookupGlobalByDeclId(globals: GlobalEnv, declId: string): GlobalEntry | undefined {
  const direct = globals.get(declId);
  if (direct) return direct;
  const visitedGlobals = new Set<GlobalEnv>();
  const visitedEntries = new Set<GlobalEntry>();
  const stack: GlobalEnv[] = [globals];
  while (stack.length > 0) {
    const env = stack.pop()!;
    if (visitedGlobals.has(env)) continue;
    visitedGlobals.add(env);
    for (const entry of env.values()) {
      if (visitedEntries.has(entry)) continue;
      visitedEntries.add(entry);
      if (globalEntryIdentity(entry) === declId) return entry;
      if ((entry.tag === "Fn" || entry.tag === "TypeAlias" || entry.tag === "Enum" || entry.tag === "Law") && entry.moduleGlobals) {
        stack.push(entry.moduleGlobals);
      }
    }
  }
  return undefined;
}

export function resolveGlobalTerm(
  globals: GlobalEnv,
  term: { readonly name: string; readonly declId?: string },
): GlobalEntry | undefined {
  if (term.declId !== undefined) {
    const byId = lookupGlobalByDeclId(globals, term.declId);
    if (byId) return byId;
  }
  return globals.get(term.name);
}

export function buildUnivSubst(
  univParams: ReadonlyArray<string> | undefined,
  univArgs: ReadonlyArray<LevelExpr> | undefined,
): ReadonlyMap<string, LevelExpr> | null {
  if (!univParams || univParams.length === 0 || !univArgs || univArgs.length === 0) {
    return null;
  }
  const subst = new Map<string, LevelExpr>();
  const n = Math.min(univParams.length, univArgs.length);
  for (let i = 0; i < n; i++) {
    subst.set(univParams[i]!, normalizeLevel(univArgs[i]!));
  }
  return subst.size > 0 ? subst : null;
}

export function substUnivInCore(
  term: CoreTerm,
  subst: ReadonlyMap<string, LevelExpr>,
): CoreTerm {
  if (subst.size === 0) return term;
  switch (term.tag) {
    case "Var":
    case "PrimType":
    case "Lit":
    case "Refl":
    case "Proof":
      return term;
    case "Global":
      return term.univArgs && term.univArgs.length > 0
        ? { ...term, univArgs: term.univArgs.map((u) => substLevel(u, subst)) }
        : term;
    case "Sort":
      return makeSortCore(substLevel(levelOfSort(term), subst));
    case "Pi":
      return {
        tag: "Pi",
        name: term.name,
        domain: substUnivInCore(term.domain, subst),
        codomain: substUnivInCore(term.codomain, subst),
      };
    case "Lam":
      return {
        tag: "Lam",
        name: term.name,
        domain: substUnivInCore(term.domain, subst),
        body: substUnivInCore(term.body, subst),
      };
    case "App":
      return {
        tag: "App",
        fn: substUnivInCore(term.fn, subst),
        arg: substUnivInCore(term.arg, subst),
      };
    case "Let":
      return {
        tag: "Let",
        name: term.name,
        ty: substUnivInCore(term.ty, subst),
        val: substUnivInCore(term.val, subst),
        body: substUnivInCore(term.body, subst),
      };
    case "If":
      return {
        tag: "If",
        cond: substUnivInCore(term.cond, subst),
        thenBranch: substUnivInCore(term.thenBranch, subst),
        elseBranch: substUnivInCore(term.elseBranch, subst),
      };
    case "RecordType":
      return {
        tag: "RecordType",
        fields: term.fields.map((f) => ({
          name: f.name,
          ty: substUnivInCore(f.ty, subst),
          ...(f.isProp ? { isProp: true } : {}),
        })),
      };
    case "RecordLit":
      return {
        tag: "RecordLit",
        fields: term.fields.map((f) => ({
          name: f.name,
          val: substUnivInCore(f.val, subst),
          ...(f.proofTy ? { proofTy: substUnivInCore(f.proofTy, subst) } : {}),
          ...(f.erased ? { erased: true } : {}),
        })),
      };
    case "Field":
      return {
        tag: "Field",
        target: substUnivInCore(term.target, subst),
        field: term.field,
      };
    case "EnumType":
      return {
        tag: "EnumType",
        enumName: term.enumName,
        ...(term.enumId !== undefined ? { enumId: term.enumId } : {}),
        ...(term.univArgs && term.univArgs.length > 0
          ? { univArgs: term.univArgs.map((u) => substLevel(u, subst)) }
          : {}),
        ...(term.typeArgs && term.typeArgs.length > 0
          ? { typeArgs: term.typeArgs.map((a) => substUnivInCore(a, subst)) }
          : {}),
      };
    case "EnumVal":
      return {
        tag: "EnumVal",
        enumName: term.enumName,
        ...(term.enumId !== undefined ? { enumId: term.enumId } : {}),
        ...(term.univArgs && term.univArgs.length > 0
          ? { univArgs: term.univArgs.map((u) => substLevel(u, subst)) }
          : {}),
        ...(term.typeArgs && term.typeArgs.length > 0
          ? { typeArgs: term.typeArgs.map((a) => substUnivInCore(a, subst)) }
          : {}),
        variant: term.variant,
        fields: term.fields.map((f) => ({
          name: f.name,
          val: substUnivInCore(f.val, subst),
          ...(f.erased ? { erased: true } : {}),
        })),
      };
    case "Match":
      return {
        tag: "Match",
        enumName: term.enumName,
        ...(term.enumId !== undefined ? { enumId: term.enumId } : {}),
        ...(term.typeArgs && term.typeArgs.length > 0
          ? { typeArgs: term.typeArgs.map((a) => substUnivInCore(a, subst)) }
          : {}),
        scrutinee: substUnivInCore(term.scrutinee, subst),
        cases: term.cases.map((c) => ({
          variant: c.variant,
          bindings: c.bindings,
          body: substUnivInCore(c.body, subst),
        })),
      };
    case "Unary":
      return { tag: "Unary", op: term.op, expr: substUnivInCore(term.expr, subst) };
    case "Bin":
      return {
        tag: "Bin",
        op: term.op,
        domainKind: term.domainKind,
        left: substUnivInCore(term.left, subst),
        right: substUnivInCore(term.right, subst),
      };
    case "EqType":
      return {
        tag: "EqType",
        ty: substUnivInCore(term.ty, subst),
        left: substUnivInCore(term.left, subst),
        right: substUnivInCore(term.right, subst),
      };
  }
}

function sameUnivArgs(
  a?: ReadonlyArray<LevelExpr>,
  b?: ReadonlyArray<LevelExpr>,
): boolean {
  const al = a?.length ?? 0;
  const bl = b?.length ?? 0;
  if (al !== bl) return false;
  for (let i = 0; i < al; i++) {
    if (!levelEq(a![i]!, b![i]!)) {
      return false;
    }
  }
  return true;
}

export function makeNeutralVar(level: number, debugName: string, ty: VType | null): Value {
  return { tag: "VNeutral", ty, neu: { tag: "NVar", level, debugName } };
}

export function applyClosure(closure: Closure, arg: Value): Value {
  return evalCore([...closure.env, arg], closure.globals, closure.body);
}

export function evalRecordFieldType(
  recTy: Extract<Value, { tag: "VRecordType" }>,
  index: number,
  prevFieldVals: ReadonlyArray<Value>,
): VType {
  return evalCore([...recTy.env, ...prevFieldVals], recTy.globals, recTy.fields[index]!.ty);
}

function projectFieldWithType(target: Value, field: string, fieldTy: VType | null): Value {
  if (target.tag === "VProof") {
    return { tag: "VProof" };
  }
  if (target.tag === "VRecord") {
    const v = target.fields.get(field);
    if (v !== undefined) {
      return v;
    }
    throw new Error(`Missing record field '${field}'`);
  }
  if (target.tag === "VNeutral" && target.neu.tag === "NIf") {
    const thenVal = projectField(evalCore(target.neu.env, target.neu.globals, target.neu.thenBranch), field);
    const elseVal = projectField(evalCore(target.neu.env, target.neu.globals, target.neu.elseBranch), field);
    const branchConvDepth = Math.max(maxFreeLevelValue(thenVal), maxFreeLevelValue(elseVal)) + 1;
    if (conv(branchConvDepth, thenVal, elseVal, true)) {
      return thenVal;
    }
    return {
      tag: "VNeutral",
      ty: fieldTy,
      neu: {
        tag: "NIf",
        cond: target.neu.cond,
        env: target.neu.env,
        globals: target.neu.globals,
        thenBranch: { tag: "Field", target: target.neu.thenBranch, field },
        elseBranch: { tag: "Field", target: target.neu.elseBranch, field },
      },
    };
  }
  if (target.tag === "VNeutral") {
    return {
      tag: "VNeutral",
      ty: fieldTy,
      neu: { tag: "NField", target: target.neu, field },
    };
  }
  throw new Error(`Cannot access field '${field}' on ${target.tag}`);
}

export function instantiateRecordFields(
  recTy: Extract<Value, { tag: "VRecordType" }>,
  targetVal: Value,
): Array<{ readonly name: string; readonly ty: VType; readonly isProp: boolean }> {
  const result: Array<{ readonly name: string; readonly ty: VType; readonly isProp: boolean }> = [];
  const prevVals: Value[] = [];
  for (let i = 0; i < recTy.fields.length; i++) {
    const f = recTy.fields[i]!;
    const ty = evalRecordFieldType(recTy, i, prevVals);
    result.push({ name: f.name, ty, isProp: f.isProp ?? false });
    prevVals.push(projectFieldWithType(targetVal, f.name, ty));
  }
  return result;
}

export function dummyInstantiateRecordFields(
  recTy: Extract<Value, { tag: "VRecordType" }>,
  baseDepth: number,
): Array<{ readonly name: string; readonly ty: VType; readonly isProp: boolean }> {
  const result: Array<{ readonly name: string; readonly ty: VType; readonly isProp: boolean }> = [];
  const prevVals: Value[] = [];
  for (let i = 0; i < recTy.fields.length; i++) {
    const f = recTy.fields[i]!;
    const ty = evalRecordFieldType(recTy, i, prevVals);
    result.push({ name: f.name, ty, isProp: f.isProp ?? false });
    prevVals.push(makeNeutralVar(baseDepth + i, f.name, ty));
  }
  return result;
}

export function isKnownPropValue(val: Value): boolean {
  if (val.tag === "VProof") {
    return true;
  }
  if (val.tag === "VEnumVal" && val.isProp) {
    return true;
  }
  if (val.tag === "VNeutral") {
    if (val.ty?.tag === "VSort") return false;
    return isDefinitelyPropTypeValue(val);
  }
  return false;
}

export function extractNatPred(v: Value): Value | null {
  if (v.tag === "VNat") {
    return v.value > 0n ? { tag: "VNat", value: v.value - 1n } : null;
  }
  if (v.tag === "VNeutral" && v.neu.tag === "NBin" && v.neu.op === "+" && v.neu.domainKind === "Nat") {
    if (v.neu.right.tag === "VNat" && v.neu.right.value >= 1n) {
      return v.neu.right.value === 1n
        ? v.neu.left
        : evalBin("+", "Nat", v.neu.left, { tag: "VNat", value: v.neu.right.value - 1n });
    }
    if (v.neu.left.tag === "VNat" && v.neu.left.value >= 1n) {
      return v.neu.left.value === 1n
        ? v.neu.right
        : evalBin("+", "Nat", { tag: "VNat", value: v.neu.left.value - 1n }, v.neu.right);
    }
  }
  return null;
}

function isClosedTypeShape(v: Value, depth: number): boolean {
  if (depth > 2048) return false;
  switch (v.tag) {
    case "VSort":
    case "VPrimType":
    case "VEqType":
    case "VProof":
    case "VEnumType":
      return true;
    case "VPi": {
      if (!isClosedTypeShape(v.domain, depth + 1)) return false;
      const fresh = makeNeutralVar(0, v.name, v.domain);
      return isClosedTypeShape(applyClosure(v.codomain, fresh), depth + 1);
    }
    case "VRecordType":
      return v.env.length === 0;
    default:
      return false;
  }
}

function typeShapesDefinitelyDisjoint(left: Value, right: Value, depth: number): boolean {
  if (depth > 256) return false;
  const lType =
    left.tag === "VPrimType" || left.tag === "VSort" || left.tag === "VPi" ||
    left.tag === "VRecordType" || left.tag === "VEnumType" || left.tag === "VEqType" || left.tag === "VProof";
  const rType =
    right.tag === "VPrimType" || right.tag === "VSort" || right.tag === "VPi" ||
    right.tag === "VRecordType" || right.tag === "VEnumType" || right.tag === "VEqType" || right.tag === "VProof";
  if (!lType || !rType || left.tag === right.tag) return false;
  if (!isClosedTypeShape(left, 0) || !isClosedTypeShape(right, 0)) return false;
  return true;
}

type PropTypeStatus = "prop" | "data" | "unknown";

function valuePropTypeStatus(val: Value, depth = 0): PropTypeStatus {
  if (depth > 64) return "unknown";
  if (val.tag === "VEqType" || val.tag === "VProof") return "prop";
  if (val.tag === "VEnumType") return val.isProp ? "prop" : "data";
  if (val.tag === "VPrimType") return "data";
  if (val.tag === "VSort") return "data";
  if (val.tag === "VPi") {
    try {
      const fresh = makeNeutralVar(depth + 100000, val.name, val.domain);
      return valuePropTypeStatus(applyClosure(val.codomain, fresh), depth + 1);
    } catch {
      return "unknown";
    }
  }
  if (val.tag === "VRecordType") {
    if (val.fields.length === 0) return "data";
    try {
      const inst = dummyInstantiateRecordFields(val, depth + 1);
      let allProp = true;
      for (const f of inst) {
        const st: PropTypeStatus = Boolean(f.isProp) ? "prop" : valuePropTypeStatus(f.ty, depth + 1);
        if (st === "unknown") return "unknown";
        if (st !== "prop") allProp = false;
      }
      return allProp ? "prop" : "data";
    } catch {
      return "unknown";
    }
  }
  if (val.tag === "VNeutral") {
    if (val.neu.tag === "NIf") {
      try {
        const thenVal = evalCore(val.neu.env, val.neu.globals, val.neu.thenBranch);
        const elseVal = evalCore(val.neu.env, val.neu.globals, val.neu.elseBranch);
        const st = valuePropTypeStatus(thenVal, depth + 1);
        const se = valuePropTypeStatus(elseVal, depth + 1);
        if (st === "prop" && se === "prop") return "prop";
        if (st === "data" && se === "data") return "data";
        return "unknown";
      } catch {
        return "unknown";
      }
    }
    if (val.ty?.tag === "VSort") {
      const lvl = normalizeLevel(levelOfSort(val.ty));
      if (lvl.tag === "Lit" && lvl.value === 0) return "prop";
      return "unknown";
    }
    if (val.ty) {
      const inner = valuePropTypeStatus(val.ty, depth + 1);
      if (inner === "prop") return "prop";
    }
    return "unknown";
  }
  return "unknown";
}

function isDefinitelyPropTypeValue(val: Value, depth = 0): boolean {
  return valuePropTypeStatus(val, depth) === "prop";
}

function recordTypesDefinitelyDisjoint(
  left: Extract<Value, { tag: "VRecordType" }>,
  right: Extract<Value, { tag: "VRecordType" }>,
  depth: number,
): boolean {
  if (left.fields.length !== right.fields.length) return true;
  const lInst = dummyInstantiateRecordFields(left, depth + 1);
  const rInst = dummyInstantiateRecordFields(right, depth + 1);
  const fieldPropStatus = (f: { readonly isProp: boolean; readonly ty: Value }): PropTypeStatus =>
    Boolean(f.isProp) ? "prop" : valuePropTypeStatus(f.ty);
  for (let i = 0; i < lInst.length; i++) {
    const lf = lInst[i]!;
    const rf = rInst[i]!;
    if (lf.name !== rf.name) return true;
    const ls = fieldPropStatus(lf);
    const rs = fieldPropStatus(rf);
    if (ls !== "unknown" && rs !== "unknown" && ls !== rs) return true;
    if (areDefinitelyDisjoint(lf.ty, rf.ty, depth + 1)) return true;
  }
  return false;
}

export function areDefinitelyDisjoint(left: Value, right: Value, depth = 0): boolean {
  if (depth > 256) return false;
  if (typeShapesDefinitelyDisjoint(left, right, depth)) return true;
  if (left.tag === "VPrimType" && right.tag === "VPrimType") return left.kind !== right.kind;
  if (left.tag === "VSort" && right.tag === "VSort") {
    const l = normalizeLevel(levelOfSort(left));
    const r = normalizeLevel(levelOfSort(right));
    if (l.tag === "Lit" && r.tag === "Lit") return l.value !== r.value;
    return false;
  }
  if (left.tag === "VPi" && right.tag === "VPi") {
    if (areDefinitelyDisjoint(left.domain, right.domain, depth + 1)) return true;
    const fresh = makeNeutralVar(depth + 100000, left.name, left.domain);
    const lc = applyClosure(left.codomain, fresh);
    const rc = applyClosure(right.codomain, fresh);
    if (areDefinitelyDisjoint(lc, rc, depth + 1)) return true;
    return false;
  }
  if (left.tag === "VRecordType" && right.tag === "VRecordType") {
    return recordTypesDefinitelyDisjoint(left, right, depth);
  }
  if (
    left.tag === "VEnumType" &&
    right.tag === "VEnumType" &&
    (left.enumId ?? left.enumName) !== (right.enumId ?? right.enumName)
  ) {
    return true;
  }
  if (left.tag === "VEnumType" && right.tag === "VEnumType") {
    const n = Math.min(left.typeArgs.length, right.typeArgs.length);
    for (let i = 0; i < n; i++) {
      if (areDefinitelyDisjoint(left.typeArgs[i]!, right.typeArgs[i]!, depth + 1)) return true;
    }
  }
  if (left.tag === "VNat" && right.tag === "VNat") return left.value !== right.value;
  if ((left.tag === "VNat" && left.value === 0n && extractNatPred(right) !== null) ||
      (right.tag === "VNat" && right.value === 0n && extractNatPred(left) !== null)) {
    return true;
  }
  const lPred = extractNatPred(left);
  const rPred = extractNatPred(right);
  if (lPred !== null && rPred !== null && areDefinitelyDisjoint(lPred, rPred, depth + 1)) {
    return true;
  }
  if (left.tag === "VInt" && right.tag === "VInt") return left.value !== right.value;
  if (left.tag === "VBool" && right.tag === "VBool") return left.value !== right.value;
  if (left.tag === "VString" && right.tag === "VString") return left.value !== right.value;
  if (
    left.tag === "VEnumVal" &&
    right.tag === "VEnumVal" &&
    left.isData === true &&
    right.isData === true &&
    (left.enumId ?? left.enumName) === (right.enumId ?? right.enumName)
  ) {
    if (left.variant !== right.variant) {
      return true;
    }
    for (let i = 0; i < left.fields.length && i < right.fields.length; i++) {
      if (areDefinitelyDisjoint(left.fields[i]!.val, right.fields[i]!.val, depth + 1)) {
        return true;
      }
    }
  }
  if (left.tag === "VRecord" && right.tag === "VRecord") {
    for (const [k, lv] of left.fields) {
      const rv = right.fields.get(k);
      if (rv !== undefined && areDefinitelyDisjoint(lv, rv, depth + 1)) {
        return true;
      }
    }
  }
  return false;
}

export function applyVal(fnVal: Value, arg: Value, globals: GlobalEnv): Value {
  if (fnVal.tag === "VLam") {
    return applyClosure(fnVal.body, arg);
  }
  if (fnVal.tag === "VRecFn") {
    const nextArgs = [...fnVal.args, arg];
    if (nextArgs.length < fnVal.def.params.length) {
      return {
        tag: "VRecFn",
        def: fnVal.def,
        globals: fnVal.globals,
        args: nextArgs,
        ...(fnVal.univArgs && fnVal.univArgs.length > 0 ? { univArgs: fnVal.univArgs } : {}),
        ...(fnVal.refName !== undefined ? { refName: fnVal.refName } : {}),
      };
    }
    const recIdx = fnVal.def.recParamIndex ?? -1;
    const decArg = recIdx >= 0 ? nextArgs[recIdx] : undefined;
    const defGlobals = fnVal.def.moduleGlobals ?? fnVal.globals;
    const uSubst = buildUnivSubst(fnVal.def.univParams, fnVal.univArgs);
    const canUnfoldRec =
      decArg !== undefined &&
      (decArg.tag === "VEnumVal" || decArg.tag === "VNat" || extractNatPred(decArg) !== null);
    if (canUnfoldRec && fnVal.def.innerBody !== undefined) {
      const inner = uSubst ? substUnivInCore(fnVal.def.innerBody, uSubst) : fnVal.def.innerBody;
      return evalCore(nextArgs, defGlobals, inner);
    }
    let neu: Neutral = {
      tag: "NGlobal",
      name: fnVal.refName ?? fnVal.def.name,
      ...(fnVal.def.declId !== undefined ? { declId: fnVal.def.declId } : {}),
      ...(fnVal.univArgs && fnVal.univArgs.length > 0 ? { univArgs: fnVal.univArgs } : {}),
    };
    for (const a of nextArgs) {
      neu = { tag: "NApp", fn: neu, arg: a };
    }
    const retCore = uSubst ? substUnivInCore(fnVal.def.retType, uSubst) : fnVal.def.retType;
    const retTy = evalCore(nextArgs, defGlobals, retCore);
    return { tag: "VNeutral", ty: retTy, neu };
  }
  if (fnVal.tag === "VProof") {
    return { tag: "VProof" };
  }
  if (fnVal.tag === "VHostFn") {
    return fnVal.apply(arg);
  }
  if (fnVal.tag === "VNeutral") {
    let resultTy: VType | null = null;
    if (fnVal.ty?.tag === "VPi") {
      resultTy = applyClosure(fnVal.ty.codomain, arg);
    }
    return {
      tag: "VNeutral",
      ty: resultTy,
      neu: { tag: "NApp", fn: fnVal.neu, arg },
    };
  }
  throw new Error(`Cannot apply non-function value: ${fnVal.tag}`);
}

function lookupRecordFieldType(target: Value, field: string): VType | null {
  if ((target.tag === "VNeutral" || target.tag === "VRecord") && "ty" in target && target.ty?.tag === "VRecordType") {
    const prevVals: Value[] = [];
    for (let i = 0; i < target.ty.fields.length; i++) {
      const f = target.ty.fields[i]!;
      const ty = evalRecordFieldType(target.ty, i, prevVals);
      if (f.name === field) {
        return ty;
      }
      prevVals.push(projectFieldWithType(target, f.name, ty));
    }
  }
  return null;
}

export function projectField(target: Value, field: string): Value {
  return projectFieldWithType(target, field, lookupRecordFieldType(target, field));
}

function evalUnary(op: "!" | "-", val: Value): Value {
  if (op === "!") {
    if (val.tag === "VBool") {
      return { tag: "VBool", value: !val.value };
    }
    if (val.tag === "VNeutral") {
      if (val.neu.tag === "NUnary" && val.neu.op === "!") {
        return { tag: "VNeutral", ty: { tag: "VPrimType", kind: "Bool" }, neu: val.neu.expr };
      }
      return {
        tag: "VNeutral",
        ty: { tag: "VPrimType", kind: "Bool" },
        neu: { tag: "NUnary", op: "!", expr: val.neu },
      };
    }
  }
  if (op === "-") {
    if (val.tag === "VInt") {
      return { tag: "VInt", value: -val.value };
    }
    if (val.tag === "VNeutral") {
      if (val.neu.tag === "NUnary" && val.neu.op === "-") {
        return { tag: "VNeutral", ty: { tag: "VPrimType", kind: "Int" }, neu: val.neu.expr };
      }
      return {
        tag: "VNeutral",
        ty: { tag: "VPrimType", kind: "Int" },
        neu: { tag: "NUnary", op: "-", expr: val.neu },
      };
    }
  }
  throw new Error(`Invalid unary op '${op}' on ${val.tag}`);
}

export function owlNatDiv(a: bigint, b: bigint): bigint {
  return b === 0n ? 0n : a / b;
}

export function owlNatMod(a: bigint, b: bigint): bigint {
  return b === 0n ? a : a % b;
}

export function owlIntMod(a: bigint, b: bigint): bigint {
  if (b === 0n) return a;
  const r = a % b;
  return r < 0n ? r + (b < 0n ? -b : b) : r;
}

export function owlIntDiv(a: bigint, b: bigint): bigint {
  if (b === 0n) return 0n;
  return (a - owlIntMod(a, b)) / b;
}

export function maxFreeLevelValue(
  val: Value,
  visited = new Set<object>(),
  below = Number.POSITIVE_INFINITY,
): number {
  if (typeof val !== "object" || val === null) return -1;
  if (visited.has(val as object)) return -1;
  visited.add(val as object);
  switch (val.tag) {
    case "VNeutral": {
      let max = val.ty ? maxFreeLevelValue(val.ty, visited, below) : -1;
      max = Math.max(max, maxFreeLevelNeutral(val.neu, visited, below));
      return max;
    }
    case "VPi":
      return Math.max(
        maxFreeLevelValue(val.domain, visited, below),
        maxFreeLevelClosure(val.codomain, visited, below),
      );
    case "VLam":
      return Math.max(
        maxFreeLevelValue(val.domain, visited, below),
        maxFreeLevelClosure(val.body, visited, below),
      );
    case "VRecordType":
      return maxFreeLevelEnv(val.env, visited, below);
    case "VRecord": {
      let max = -1;
      for (const v of val.fields.values()) max = Math.max(max, maxFreeLevelValue(v, visited, below));
      return max;
    }
    case "VEnumType":
      return maxFreeLevelEnv(val.typeArgs, visited, below);
    case "VEnumVal": {
      let max = maxFreeLevelEnv(val.typeArgs ?? [], visited, below);
      for (const f of val.fields) max = Math.max(max, maxFreeLevelValue(f.val, visited, below));
      return max;
    }
    case "VEqType":
      return Math.max(
        maxFreeLevelValue(val.ty, visited, below),
        maxFreeLevelValue(val.left, visited, below),
        maxFreeLevelValue(val.right, visited, below),
      );
    case "VRecFn":
      return maxFreeLevelEnv(val.args, visited, below);
    default:
      return -1;
  }
}

function maxFreeLevelClosure(closure: Closure, visited: Set<object>, below = Number.POSITIVE_INFINITY): number {
  return Math.max(maxFreeLevelEnv(closure.env, visited, below), maxFreeLevelCore(closure.body, 0, visited, below));
}

function maxFreeLevelCore(
  term: CoreTerm,
  depth: number,
  visited: Set<object>,
  below = Number.POSITIVE_INFINITY,
): number {
  switch (term.tag) {
    case "Var": {
      const lvl = term.index >= depth ? depth : -1;
      return lvl >= 0 && lvl < below ? lvl : -1;
    }
    case "Global":
    case "Sort":
    case "PrimType":
    case "Lit":
    case "Refl":
    case "Proof":
      return -1;
    case "Pi":
    case "Lam":
      return Math.max(
        maxFreeLevelCore(term.tag === "Pi" ? term.domain : term.domain, depth, visited, below),
        maxFreeLevelCore(term.tag === "Pi" ? term.codomain : term.body, depth + 1, visited, below),
      );
    case "App":
      return Math.max(maxFreeLevelCore(term.fn, depth, visited, below), maxFreeLevelCore(term.arg, depth, visited, below));
    case "Let":
      return Math.max(mathMax3(
        maxFreeLevelCore(term.ty, depth, visited, below),
        maxFreeLevelCore(term.val, depth, visited, below),
        maxFreeLevelCore(term.body, depth + 1, visited, below),
      ));
    case "If":
      return Math.max(
        maxFreeLevelCore(term.cond, depth, visited, below),
        maxFreeLevelCore(term.thenBranch, depth, visited, below),
        maxFreeLevelCore(term.elseBranch, depth, visited, below),
      );
    case "RecordType": {
      let max = -1;
      term.fields.forEach((f, i) => { max = Math.max(max, maxFreeLevelCore(f.ty, depth + i, visited, below)); });
      return max;
    }
    case "RecordLit": {
      let max = -1;
      for (const f of term.fields) max = Math.max(max, maxFreeLevelCore(f.val, depth, visited, below));
      return max;
    }
    case "Field":
      return maxFreeLevelCore(term.target, depth, visited, below);
    case "EnumType":
      return (term.typeArgs ?? []).reduce((m, a) => Math.max(m, maxFreeLevelCore(a, depth, visited, below)), -1);
    case "EnumVal": {
      let max = (term.typeArgs ?? []).reduce((m, a) => Math.max(m, maxFreeLevelCore(a, depth, visited, below)), -1);
      for (const f of term.fields) max = Math.max(max, maxFreeLevelCore(f.val, depth, visited, below));
      return max;
    }
    case "Match": {
      let max = maxFreeLevelCore(term.scrutinee, depth, visited, below);
      for (const c of term.cases) max = Math.max(max, maxFreeLevelCore(c.body, depth + c.bindings.length, visited, below));
      return max;
    }
    case "Unary":
      return maxFreeLevelCore(term.expr, depth, visited, below);
    case "Bin":
      return Math.max(maxFreeLevelCore(term.left, depth, visited, below), maxFreeLevelCore(term.right, depth, visited, below));
    case "EqType":
      return Math.max(
        maxFreeLevelCore(term.ty, depth, visited, below),
        maxFreeLevelCore(term.left, depth, visited, below),
        maxFreeLevelCore(term.right, depth, visited, below),
      );
  }
}

function mathMax3(a: number, b: number, c: number): number {
  return Math.max(a, b, c);
}

function maxFreeLevelEnv(
  env: ReadonlyArray<Value>,
  visited: Set<object>,
  below = Number.POSITIVE_INFINITY,
): number {
  let max = -1;
  for (const v of env) max = Math.max(max, maxFreeLevelValue(v, visited, below));
  return max;
}

function maxFreeLevelNeutral(
  neu: Neutral,
  visited: Set<object>,
  below = Number.POSITIVE_INFINITY,
): number {
  switch (neu.tag) {
    case "NVar":
      return neu.level >= 0 && neu.level < below ? neu.level : -1;
    case "NGlobal":
      return -1;
    case "NApp":
      return Math.max(maxFreeLevelNeutral(neu.fn, visited, below), maxFreeLevelValue(neu.arg, visited, below));
    case "NField":
      return maxFreeLevelNeutral(neu.target, visited, below);
    case "NIf":
      return Math.max(
        maxFreeLevelNeutral(neu.cond, visited, below),
        maxFreeLevelEnv(neu.env, visited, below),
        maxFreeLevelCore(neu.thenBranch, 0, visited, below),
        maxFreeLevelCore(neu.elseBranch, 0, visited, below),
      );
    case "NMatch": {
      let max = Math.max(maxFreeLevelNeutral(neu.scrutinee, visited, below), maxFreeLevelEnv(neu.typeArgs, visited, below));
      for (const c of neu.cases) {
        max = Math.max(max, maxFreeLevelEnv(c.env, visited, below), maxFreeLevelCore(c.body, 0, visited, below));
      }
      return max;
    }
    case "NUnary":
      return maxFreeLevelNeutral(neu.expr, visited, below);
    case "NBin":
      return Math.max(maxFreeLevelValue(neu.left, visited, below), maxFreeLevelValue(neu.right, visited, below));
  }
}

export function evalBin(op: CoreBinOpKind, domainKind: DomainKind, left: Value, right: Value): Value {
  // Concrete Nat
  if (left.tag === "VNat" && right.tag === "VNat") {
    const a = left.value;
    const b = right.value;
    switch (op) {
      case "+":
        return { tag: "VNat", value: a + b };
      case "-":
        return { tag: "VNat", value: a >= b ? a - b : 0n };
      case "*":
        return { tag: "VNat", value: a * b };
      case "/":
        return { tag: "VNat", value: owlNatDiv(a, b) };
      case "%":
        return { tag: "VNat", value: owlNatMod(a, b) };
      case "==":
        return { tag: "VBool", value: a === b };
      case "!=":
        return { tag: "VBool", value: a !== b };
      case "<=":
        return { tag: "VBool", value: a <= b };
      case "<":
        return { tag: "VBool", value: a < b };
      case ">=":
        return { tag: "VBool", value: a >= b };
      case ">":
        return { tag: "VBool", value: a > b };
    }
  }

  // Concrete Int
  if (left.tag === "VInt" && right.tag === "VInt") {
    const a = left.value;
    const b = right.value;
    switch (op) {
      case "+":
        return { tag: "VInt", value: a + b };
      case "-":
        return { tag: "VInt", value: a - b };
      case "*":
        return { tag: "VInt", value: a * b };
      case "/":
        return { tag: "VInt", value: owlIntDiv(a, b) };
      case "%":
        return { tag: "VInt", value: owlIntMod(a, b) };
      case "==":
        return { tag: "VBool", value: a === b };
      case "!=":
        return { tag: "VBool", value: a !== b };
      case "<=":
        return { tag: "VBool", value: a <= b };
      case "<":
        return { tag: "VBool", value: a < b };
      case ">=":
        return { tag: "VBool", value: a >= b };
      case ">":
        return { tag: "VBool", value: a > b };
    }
  }

  // Concrete Bool
  if (left.tag === "VBool" && right.tag === "VBool") {
    switch (op) {
      case "&&":
        return { tag: "VBool", value: left.value && right.value };
      case "||":
        return { tag: "VBool", value: left.value || right.value };
      case "==":
        return { tag: "VBool", value: left.value === right.value };
      case "!=":
        return { tag: "VBool", value: left.value !== right.value };
    }
  }

  // Concrete String
  if (left.tag === "VString" && right.tag === "VString") {
    switch (op) {
      case "+":
        return { tag: "VString", value: left.value + right.value };
      case "==":
        return { tag: "VBool", value: left.value === right.value };
      case "!=":
        return { tag: "VBool", value: left.value !== right.value };
    }
  }

  // Concrete Unit
  if (left.tag === "VUnit" && right.tag === "VUnit") {
    if (op === "==") return { tag: "VBool", value: true };
    if (op === "!=") return { tag: "VBool", value: false };
  }

  // Short-circuit algebraic simplifications for Bool
  if (op === "&&") {
    if (left.tag === "VBool") return left.value ? right : { tag: "VBool", value: false };
    if (right.tag === "VBool") return right.value ? left : { tag: "VBool", value: false };
  }
  if (op === "||") {
    if (left.tag === "VBool") return left.value ? { tag: "VBool", value: true } : right;
    if (right.tag === "VBool") return right.value ? { tag: "VBool", value: true } : left;
  }

  // Algebraic identities on Nat / Int
  if (domainKind === "Nat" && op === "+") {
    if (left.tag === "VNat" && left.value === 0n) return right;
    if (right.tag === "VNat" && right.value === 0n) return left;
  }
  if (domainKind === "Nat" && op === "-") {
    if (right.tag === "VNat" && right.value === 0n) return left;
    if (conv(0, left, right, true)) return { tag: "VNat", value: 0n };
  }
  if (domainKind === "Nat" && op === "*") {
    if ((left.tag === "VNat" && left.value === 0n) || (right.tag === "VNat" && right.value === 0n)) {
      return { tag: "VNat", value: 0n };
    }
    if (left.tag === "VNat" && left.value === 1n) return right;
    if (right.tag === "VNat" && right.value === 1n) return left;
  }
  if (domainKind === "Nat" && op === "/") {
    if ((left.tag === "VNat" && left.value === 0n) || (right.tag === "VNat" && right.value === 0n)) {
      return { tag: "VNat", value: 0n };
    }
    if (right.tag === "VNat" && right.value === 1n) return left;
  }
  if (domainKind === "Nat" && op === "%") {
    if (left.tag === "VNat" && left.value === 0n) return { tag: "VNat", value: 0n };
    if (right.tag === "VNat" && right.value === 0n) return left;
    if (right.tag === "VNat" && right.value === 1n) return { tag: "VNat", value: 0n };
  }
  if (domainKind === "Int" && op === "+") {
    if (left.tag === "VInt" && left.value === 0n) return right;
    if (right.tag === "VInt" && right.value === 0n) return left;
  }
  if (domainKind === "Int" && op === "-") {
    if (right.tag === "VInt" && right.value === 0n) return left;
    if (conv(0, left, right, true)) return { tag: "VInt", value: 0n };
  }
  if (domainKind === "Int" && op === "*") {
    if ((left.tag === "VInt" && left.value === 0n) || (right.tag === "VInt" && right.value === 0n)) {
      return { tag: "VInt", value: 0n };
    }
    if (left.tag === "VInt" && left.value === 1n) return right;
    if (right.tag === "VInt" && right.value === 1n) return left;
  }
  if (domainKind === "Int" && op === "/") {
    if ((left.tag === "VInt" && left.value === 0n) || (right.tag === "VInt" && right.value === 0n)) {
      return { tag: "VInt", value: 0n };
    }
    if (right.tag === "VInt" && right.value === 1n) return left;
  }
  if (domainKind === "Int" && op === "%") {
    if (left.tag === "VInt" && left.value === 0n) return { tag: "VInt", value: 0n };
    if (right.tag === "VInt" && right.value === 0n) return left;
    if (right.tag === "VInt" && right.value === 1n) return { tag: "VInt", value: 0n };
  }

  // Structural equality / inequality on Enums and Records
  if (op === "==" || op === "!=") {
    if (areDefinitelyDisjoint(left, right)) {
      return { tag: "VBool", value: op === "!=" };
    }
    const convDepth = Math.max(maxFreeLevelValue(left), maxFreeLevelValue(right)) + 1;
    if (conv(convDepth, left, right, true)) {
      return { tag: "VBool", value: op === "==" };
    }
  }

  const resTy: VType =
    op === "==" || op === "!=" || op === "<=" || op === "<" || op === ">=" || op === ">" || op === "&&" || op === "||"
      ? { tag: "VPrimType", kind: "Bool" }
      : { tag: "VPrimType", kind: domainKind === "Int" ? "Int" : domainKind === "String" ? "String" : "Nat" };

  return {
    tag: "VNeutral",
    ty: resTy,
    neu: { tag: "NBin", op, domainKind, left, right },
  };
}

export function evalCore(env: ReadonlyArray<Value>, globals: GlobalEnv, term: CoreTerm): Value {
  switch (term.tag) {
    case "Var": {
      const idx = env.length - 1 - term.index;
      const v = env[idx];
      if (v === undefined) {
        throw new Error(`Unbound De Bruijn index ${term.index} (env len ${env.length})`);
      }
      return v;
    }
    case "Global": {
      const entry = resolveGlobalTerm(globals, term);
      if (!entry) {
        throw new Error(`Unknown global '${term.name}'`);
      }
      const uSubst = buildUnivSubst(entry.univParams, term.univArgs);
      if (entry.tag === "Enum") {
        const sortLE =
          uSubst && entry.sortLevelExpr
            ? substLevel(entry.sortLevelExpr, uSubst)
            : (entry.sortLevelExpr ?? { tag: "Lit" as const, value: entry.sortLevel });
        const isProp = sortLE.tag === "Lit" && sortLE.value === 0;
        if ((entry.params.length + entry.indices.length) > 0) {
          if (uSubst && entry.typeCtorTerm) {
            return evalCore([], globals, substUnivInCore(entry.typeCtorTerm, uSubst));
          }
          if (entry.typeCtorVal) {
            return entry.typeCtorVal;
          }
        }
        return {
          tag: "VEnumType",
          enumName: entry.name,
          ...(entry.enumId !== undefined ? { enumId: entry.enumId } : {}),
          ...(term.univArgs && term.univArgs.length > 0
            ? { univArgs: term.univArgs.map(normalizeLevel) }
            : {}),
          typeArgs: [],
          ...(isProp ? { isProp: true } : {}),
        };
      }
      if (entry.tag === "Law") {
        return { tag: "VProof" };
      }
      if (entry.tag === "TypeAlias") {
        let evaluatedAlias: Value;
        if (uSubst && entry.fullTerm) {
          evaluatedAlias = evalCore([], entry.moduleGlobals ?? globals, substUnivInCore(entry.fullTerm, uSubst));
        } else {
          evaluatedAlias = entry.value;
        }
        if (evaluatedAlias.tag === "VRecordType" && evaluatedAlias.aliasName === undefined) {
          return {
            ...evaluatedAlias,
            aliasName: entry.name,
            ...(entry.declId !== undefined ? { aliasId: entry.declId } : {}),
          };
        }
        return evaluatedAlias;
      }
      if (entry.tag === "Fn" && entry.recParamIndex !== undefined) {
        return {
          tag: "VRecFn",
          def: entry,
          globals: entry.moduleGlobals ?? globals,
          args: [],
          refName: term.name,
          ...(term.univArgs && term.univArgs.length > 0
            ? { univArgs: term.univArgs.map(normalizeLevel) }
            : {}),
        };
      }
      if (entry.tag === "Fn" && uSubst) {
        return evalCore([], entry.moduleGlobals ?? globals, substUnivInCore(entry.body, uSubst));
      }
      return entry.value;
    }
    case "Sort":
      return makeVSort(levelOfSort(term));
    case "PrimType":
      return { tag: "VPrimType", kind: term.kind };
    case "Lit": {
      switch (term.lit.tag) {
        case "Nat":
          return { tag: "VNat", value: term.lit.value };
        case "Int":
          return { tag: "VInt", value: term.lit.value };
        case "Bool":
          return { tag: "VBool", value: term.lit.value };
        case "String":
          return { tag: "VString", value: term.lit.value };
        case "Unit":
          return { tag: "VUnit" };
      }
    }
    case "Pi":
      return {
        tag: "VPi",
        name: term.name,
        domain: evalCore(env, globals, term.domain),
        codomain: { env, globals, body: term.codomain },
      };
    case "Lam":
      return {
        tag: "VLam",
        name: term.name,
        domain: evalCore(env, globals, term.domain),
        body: { env, globals, body: term.body },
      };
    case "App":
      return applyVal(evalCore(env, globals, term.fn), evalCore(env, globals, term.arg), globals);
    case "Let": {
      const val = evalCore(env, globals, term.val);
      return evalCore([...env, val], globals, term.body);
    }
    case "If": {
      const cond = evalCore(env, globals, term.cond);
      if (cond.tag === "VBool") {
        return cond.value
          ? evalCore(env, globals, term.thenBranch)
          : evalCore(env, globals, term.elseBranch);
      }
      if (cond.tag === "VNeutral") {
        return {
          tag: "VNeutral",
          ty: null,
          neu: {
            tag: "NIf",
            cond: cond.neu,
            env,
            globals,
            thenBranch: term.thenBranch,
            elseBranch: term.elseBranch,
          },
        };
      }
      throw new Error(`If condition must be Bool, got ${cond.tag}`);
    }
    case "RecordType":
      return {
        tag: "VRecordType",
        env,
        globals,
        fields: term.fields,
      };
    case "RecordLit": {
      const map = new Map<string, Value>();
      const meta = new Map<string, { readonly erased?: boolean; readonly typeErased?: boolean }>();
      for (const f of term.fields) {
        map.set(f.name, evalCore(env, globals, f.val));
        if (f.erased || f.typeErased) {
          meta.set(f.name, {
            ...(f.erased ? { erased: true } : {}),
            ...(f.typeErased ? { typeErased: true } : {}),
          });
        }
      }
      return {
        tag: "VRecord",
        fields: map,
        ...(meta.size > 0 ? { fieldMeta: meta } : {}),
      };
    }
    case "Field":
      return projectField(evalCore(env, globals, term.target), term.field);
    case "EnumType": {
      const gEnum = lookupEnumGlobal(globals, term.enumName, term.enumId);
      let isProp = gEnum?.tag === "Enum" && gEnum.sortLevel === 0;
      let isData = gEnum?.tag === "Enum" && gEnum.sortLevel > 0;
      if (gEnum?.tag === "Enum" && gEnum.sortLevelExpr) {
        const uSubst = buildUnivSubst(gEnum.univParams, term.univArgs);
        const sortLE = uSubst ? substLevel(gEnum.sortLevelExpr, uSubst) : gEnum.sortLevelExpr;
        isProp = sortLE.tag === "Lit" && sortLE.value === 0;
        isData = sortLE.tag === "Lit" && sortLE.value > 0;
      }
      const enumId = term.enumId ?? (gEnum?.tag === "Enum" ? gEnum.enumId : undefined);
      return {
        tag: "VEnumType",
        enumName: term.enumName,
        ...(enumId !== undefined ? { enumId } : {}),
        ...(term.univArgs && term.univArgs.length > 0
          ? { univArgs: term.univArgs.map(normalizeLevel) }
          : {}),
        typeArgs: (term.typeArgs ?? []).map((a) => evalCore(env, globals, a)),
        ...(isProp ? { isProp: true } : {}),
        ...(isData ? { isData: true } : {}),
      };
    }
    case "EnumVal": {
      const gEnum = lookupEnumGlobal(globals, term.enumName, term.enumId);
      let isProp = gEnum?.tag === "Enum" && gEnum.sortLevel === 0;
      let isData = gEnum?.tag === "Enum" && gEnum.sortLevel > 0;
      if (gEnum?.tag === "Enum" && gEnum.sortLevelExpr) {
        const uSubst = buildUnivSubst(gEnum.univParams, term.univArgs);
        const sortLE = uSubst ? substLevel(gEnum.sortLevelExpr, uSubst) : gEnum.sortLevelExpr;
        isProp = sortLE.tag === "Lit" && sortLE.value === 0;
        isData = sortLE.tag === "Lit" && sortLE.value > 0;
      }
      const enumId = term.enumId ?? (gEnum?.tag === "Enum" ? gEnum.enumId : undefined);
      return {
        tag: "VEnumVal",
        enumName: term.enumName,
        ...(enumId !== undefined ? { enumId } : {}),
        ...(term.univArgs && term.univArgs.length > 0
          ? { univArgs: term.univArgs.map(normalizeLevel) }
          : {}),
        ...(term.typeArgs && term.typeArgs.length > 0
          ? { typeArgs: term.typeArgs.map((a) => evalCore(env, globals, a)) }
          : {}),
        variant: term.variant,
        fields: term.fields.map((f) => ({
          name: f.name,
          val: evalCore(env, globals, f.val),
          ...(f.erased ? { erased: true } : {}),
        })),
        ...(isProp ? { isProp: true } : {}),
        ...(isData ? { isData: true } : {}),
      };
    }
    case "Match": {
      const scrutinee = evalCore(env, globals, term.scrutinee);
      if (term.enumName === "Nat") {
        if (scrutinee.tag === "VNat" && scrutinee.value === 0n) {
          const zeroCase = term.cases.find((c) => c.variant === "Zero");
          if (!zeroCase) {
            throw new Error("Non-exhaustive match on Nat (missing Zero)");
          }
          return evalCore(env, globals, zeroCase.body);
        }
        const pred = extractNatPred(scrutinee);
        if (pred !== null) {
          const succCase = term.cases.find((c) => c.variant === "Succ");
          if (!succCase) {
            throw new Error("Non-exhaustive match on Nat (missing Succ)");
          }
          return evalCore([...env, pred], globals, succCase.body);
        }
        if (scrutinee.tag === "VNeutral") {
          return {
            tag: "VNeutral",
            ty: null,
            neu: {
              tag: "NMatch",
              enumName: "Nat",
              typeArgs: [],
              scrutinee: scrutinee.neu,
              globals,
              cases: term.cases.map((c) => ({
                variant: c.variant,
                bindings: c.bindings,
                env,
                body: c.body,
              })),
            },
          };
        }
        throw new Error(`Cannot match on non-Nat value: ${scrutinee.tag}`);
      }
      if (scrutinee.tag === "VEnumVal") {
        const matchedCase = term.cases.find((c) => c.variant === scrutinee.variant);
        if (!matchedCase) {
          throw new Error(`Non-exhaustive match on ${scrutinee.enumName}.${scrutinee.variant}`);
        }
        const fieldVals = scrutinee.fields.map((f) => f.val);
        return evalCore([...env, ...fieldVals], globals, matchedCase.body);
      }
      if (scrutinee.tag === "VProof") {
        const firstCase = term.cases[0];
        if (!firstCase) {
          throw new Error(`Cannot match on erased proof value of '${term.enumName}'`);
        }
        const proofBindings = firstCase.bindings.map(() => ({ tag: "VProof" } as const));
        return evalCore([...env, ...proofBindings], globals, firstCase.body);
      }
      if (scrutinee.tag === "VNeutral") {
        const typeArgs = term.typeArgs
          ? term.typeArgs.map((a) => evalCore(env, globals, a))
          : scrutinee.ty?.tag === "VEnumType"
            ? scrutinee.ty.typeArgs
            : [];
        const enumId =
          term.enumId ??
          (scrutinee.ty?.tag === "VEnumType" ? scrutinee.ty.enumId : undefined);
        return {
          tag: "VNeutral",
          ty: null,
          neu: {
            tag: "NMatch",
            enumName: term.enumName,
            ...(enumId !== undefined ? { enumId } : {}),
            typeArgs,
            scrutinee: scrutinee.neu,
            globals,
            cases: term.cases.map((c) => ({
              variant: c.variant,
              bindings: c.bindings,
              env,
              body: c.body,
            })),
          },
        };
      }
      throw new Error(`Cannot match on non-enum value: ${scrutinee.tag}`);
    }
    case "Unary":
      return evalUnary(term.op, evalCore(env, globals, term.expr));
    case "Bin":
      return evalBin(
        term.op,
        term.domainKind,
        evalCore(env, globals, term.left),
        evalCore(env, globals, term.right),
      );
    case "EqType":
      return {
        tag: "VEqType",
        ty: evalCore(env, globals, term.ty),
        left: evalCore(env, globals, term.left),
        right: evalCore(env, globals, term.right),
      };
    case "Refl":
    case "Proof":
      return { tag: "VProof" };
  }
}

export function quoteNeutral(depth: number, neu: Neutral): CoreTerm {
  switch (neu.tag) {
    case "NVar":
      return { tag: "Var", index: depth - 1 - neu.level, debugName: neu.debugName };
    case "NGlobal":
      return {
        tag: "Global",
        name: neu.name,
        ...(neu.declId !== undefined ? { declId: neu.declId } : {}),
        ...(neu.univArgs && neu.univArgs.length > 0 ? { univArgs: neu.univArgs } : {}),
      };
    case "NApp":
      return { tag: "App", fn: quoteNeutral(depth, neu.fn), arg: quote(depth, neu.arg) };
    case "NField":
      return { tag: "Field", target: quoteNeutral(depth, neu.target), field: neu.field };
    case "NIf":
      return {
        tag: "If",
        cond: quoteNeutral(depth, neu.cond),
        thenBranch: quote(depth, evalCore(neu.env, neu.globals, neu.thenBranch)),
        elseBranch: quote(depth, evalCore(neu.env, neu.globals, neu.elseBranch)),
      };
    case "NMatch": {
      const enumDef = lookupEnumGlobal(neu.globals, neu.enumName, neu.enumId);
      const enumGlobals = enumDef?.tag === "Enum" ? enumDef.moduleGlobals ?? neu.globals : neu.globals;
      const cases: CoreMatchCase[] = neu.cases.map((c) => {
        const variantDef = enumDef?.tag === "Enum" ? enumDef.variants.find((v) => v.name === c.variant) : undefined;
        const freshVars: Value[] = [];
        const paramPrefix =
          enumDef?.tag === "Enum" ? neu.typeArgs.slice(0, enumDef.params.length) : [];
        for (let i = 0; i < c.bindings.length; i++) {
          const bName = c.bindings[i]!;
          const fTy =
            neu.enumName === "Nat"
              ? ({ tag: "VPrimType", kind: "Nat" } as const)
              : variantDef?.fields[i] && enumDef?.tag === "Enum" && paramPrefix.length >= enumDef.params.length
                ? evalCore([...paramPrefix, ...freshVars], enumGlobals, variantDef.fields[i]!.ty)
                : null;
          freshVars.push(makeNeutralVar(depth + i, bName, fTy));
        }
        const bodyVal = evalCore([...c.env, ...freshVars], neu.globals, c.body);
        return {
          variant: c.variant,
          bindings: c.bindings,
          body: quote(depth + c.bindings.length, bodyVal),
        };
      });
      return {
        tag: "Match",
        enumName: neu.enumName,
        ...(neu.enumId !== undefined ? { enumId: neu.enumId } : {}),
        ...(neu.typeArgs.length > 0 ? { typeArgs: neu.typeArgs.map((a) => quote(depth, a)) } : {}),
        scrutinee: quoteNeutral(depth, neu.scrutinee),
        cases,
      };
    }
    case "NUnary":
      return { tag: "Unary", op: neu.op, expr: quoteNeutral(depth, neu.expr) };
    case "NBin":
      return {
        tag: "Bin",
        op: neu.op,
        domainKind: neu.domainKind,
        left: quote(depth, neu.left),
        right: quote(depth, neu.right),
      };
  }
}

export function quote(depth: number, val: Value): CoreTerm {
  switch (val.tag) {
    case "VSort":
      return makeSortCore(levelOfSort(val));
    case "VPrimType":
      return { tag: "PrimType", kind: val.kind };
    case "VNat":
      return { tag: "Lit", lit: { tag: "Nat", value: val.value } };
    case "VInt":
      return { tag: "Lit", lit: { tag: "Int", value: val.value } };
    case "VBool":
      return { tag: "Lit", lit: { tag: "Bool", value: val.value } };
    case "VString":
      return { tag: "Lit", lit: { tag: "String", value: val.value } };
    case "VUnit":
      return { tag: "Lit", lit: { tag: "Unit" } };
    case "VPi": {
      const dom = quote(depth, val.domain);
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      const cod = quote(depth + 1, applyClosure(val.codomain, fresh));
      return { tag: "Pi", name: val.name, domain: dom, codomain: cod };
    }
    case "VLam": {
      const dom = quote(depth, val.domain);
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      const body = quote(depth + 1, applyClosure(val.body, fresh));
      return { tag: "Lam", name: val.name, domain: dom, body };
    }
    case "VRecFn": {
      let cur: Value = val;
      const paramLams: Array<{ readonly name: string; readonly domain: CoreTerm }> = [];
      const envSoFar = [...val.args];
      const defGlobals = val.def.moduleGlobals ?? val.globals;
      const uSubst = buildUnivSubst(val.def.univParams, val.univArgs);
      for (let i = val.args.length; i < val.def.params.length; i++) {
        const p = val.def.params[i]!;
        const pTyCore = uSubst ? substUnivInCore(p.ty, uSubst) : p.ty;
        const domVal = evalCore(envSoFar, defGlobals, pTyCore);
        const domCore = quote(depth + paramLams.length, domVal);
        const fresh = makeNeutralVar(depth + paramLams.length, p.name, domVal);
        paramLams.push({ name: p.name, domain: domCore });
        envSoFar.push(fresh);
        cur = applyVal(cur, fresh, defGlobals);
      }
      let res = quote(depth + paramLams.length, cur);
      for (let i = paramLams.length - 1; i >= 0; i--) {
        const pl = paramLams[i]!;
        res = { tag: "Lam", name: pl.name, domain: pl.domain, body: res };
      }
      return res;
    }
    case "VRecordType": {
      const inst = dummyInstantiateRecordFields(val, depth);
      return {
        tag: "RecordType",
        fields: inst.map((f, i) => ({
          name: f.name,
          ty: quote(depth + i, f.ty),
          ...(f.isProp ? { isProp: true } : {}),
        })),
      };
    }
    case "VRecord":
      return {
        tag: "RecordLit",
        fields: Array.from(val.fields.entries()).map(([name, v]) => {
          const fm = val.fieldMeta?.get(name);
          return {
            name,
            val: quote(depth, v),
            ...(fm?.erased ? { erased: true } : {}),
            ...(fm?.typeErased ? { typeErased: true } : {}),
          };
        }),
      };
    case "VEnumType":
      return {
        tag: "EnumType",
        enumName: val.enumName,
        ...(val.enumId !== undefined ? { enumId: val.enumId } : {}),
        ...(val.univArgs && val.univArgs.length > 0 ? { univArgs: val.univArgs } : {}),
        ...(val.typeArgs.length > 0 ? { typeArgs: val.typeArgs.map((a) => quote(depth, a)) } : {}),
      };
    case "VEnumVal":
      return {
        tag: "EnumVal",
        enumName: val.enumName,
        ...(val.enumId !== undefined ? { enumId: val.enumId } : {}),
        ...(val.univArgs && val.univArgs.length > 0 ? { univArgs: val.univArgs } : {}),
        ...(val.typeArgs && val.typeArgs.length > 0 ? { typeArgs: val.typeArgs.map((a) => quote(depth, a)) } : {}),
        variant: val.variant,
        fields: val.fields.map((f) => ({
          name: f.name,
          val: quote(depth, f.val),
          ...(f.erased ? { erased: true } : {}),
        })),
      };
    case "VEqType":
      return {
        tag: "EqType",
        ty: quote(depth, val.ty),
        left: quote(depth, val.left),
        right: quote(depth, val.right),
      };
    case "VProof":
      return { tag: "Proof", kind: "Linear" };
    case "VHostFn":
      throw new Error("Cannot quote a host callback value into a core term");
    case "VNeutral":
      return quoteNeutral(depth, val.neu);
  }
}

function convNeutral(depth: number, n1: Neutral, n2: Neutral, strictOnly = false): boolean {
  if (n1.tag !== n2.tag) {
    return false;
  }
  switch (n1.tag) {
    case "NVar":
      return n2.tag === "NVar" && n1.level === n2.level;
    case "NGlobal":
      return (
        n2.tag === "NGlobal" &&
        (n1.declId ?? n1.name) === (n2.declId ?? n2.name) &&
        sameUnivArgs(n1.univArgs, n2.univArgs)
      );
    case "NApp":
      return (
        n2.tag === "NApp" &&
        convNeutral(depth, n1.fn, n2.fn, strictOnly) &&
        conv(depth, n1.arg, n2.arg, strictOnly)
      );
    case "NField":
      return (
        n2.tag === "NField" &&
        n1.field === n2.field &&
        convNeutral(depth, n1.target, n2.target, strictOnly)
      );
    case "NIf":
      return (
        n2.tag === "NIf" &&
        !strictOnly &&
        convNeutral(depth, n1.cond, n2.cond, strictOnly) &&
        conv(depth, evalCore(n1.env, n1.globals, n1.thenBranch), evalCore(n2.env, n2.globals, n2.thenBranch)) &&
        conv(depth, evalCore(n1.env, n1.globals, n1.elseBranch), evalCore(n2.env, n2.globals, n2.elseBranch))
      );
    case "NMatch": {
      if (
        n2.tag !== "NMatch" ||
        (n1.enumId ?? n1.enumName) !== (n2.enumId ?? n2.enumName) ||
        n1.cases.length !== n2.cases.length
      ) {
        return false;
      }
      if (!convNeutral(depth, n1.scrutinee, n2.scrutinee, strictOnly)) {
        return false;
      }
      for (let i = 0; i < n1.cases.length; i++) {
        const c1 = n1.cases[i]!;
        const c2 = n2.cases[i]!;
        if (c1.variant !== c2.variant || c1.bindings.length !== c2.bindings.length) {
          return false;
        }
        const vars = c1.bindings.map((b, idx) => makeNeutralVar(depth + idx, b, null));
        const v1 = evalCore([...c1.env, ...vars], n1.globals, c1.body);
        const v2 = evalCore([...c2.env, ...vars], n2.globals, c2.body);
        if (!conv(depth + vars.length, v1, v2, strictOnly)) {
          return false;
        }
      }
      return true;
    }
    case "NUnary":
      return n2.tag === "NUnary" && n1.op === n2.op && convNeutral(depth, n1.expr, n2.expr, strictOnly);
    case "NBin":
      return (
        n2.tag === "NBin" &&
        n1.op === n2.op &&
        conv(depth, n1.left, n2.left, strictOnly) &&
        conv(depth, n1.right, n2.right, strictOnly)
      );
  }
}

export function conv(depth: number, v1: Value, v2: Value, strictOnly = false): boolean {
  if (isKnownPropValue(v1) && isKnownPropValue(v2)) {
    return true;
  }

  // Recursive function fast-path & eta expansion
  if (!strictOnly && v1.tag === "VRecFn" && v2.tag === "VRecFn") {
    if (
      (v1.def.declId ?? v1.def.name) === (v2.def.declId ?? v2.def.name) &&
      v1.args.length === v2.args.length &&
      sameUnivArgs(v1.univArgs, v2.univArgs)
    ) {
      let same = true;
      for (let i = 0; i < v1.args.length; i++) {
        if (!conv(depth, v1.args[i]!, v2.args[i]!, strictOnly)) {
          same = false;
          break;
        }
      }
      if (same) return true;
    }
  }

  if (!strictOnly && v1.tag === "VRecFn" && v1.args.length < v1.def.params.length) {
    if (v2.tag === "VNeutral" || v2.tag === "VLam" || v2.tag === "VRecFn") {
      const defGlobals = v1.def.moduleGlobals ?? v1.globals;
      const param = v1.def.params[v1.args.length]!;
      const uSubst = buildUnivSubst(v1.def.univParams, v1.univArgs);
      const pTyCore = uSubst ? substUnivInCore(param.ty, uSubst) : param.ty;
      const domVal = evalCore(v1.args, defGlobals, pTyCore);
      const fresh = makeNeutralVar(depth, param.name, domVal);
      const v2Applied =
        v2.tag === "VNeutral" && v2.ty?.tag === "VPi"
          ? { tag: "VNeutral" as const, ty: applyClosure(v2.ty.codomain, fresh), neu: { tag: "NApp" as const, fn: v2.neu, arg: fresh } }
          : applyVal(v2, fresh, defGlobals);
      return conv(
        depth + 1,
        applyVal(v1, fresh, defGlobals),
        v2Applied,
        strictOnly,
      );
    }
  }

  if (!strictOnly && v2.tag === "VRecFn" && v2.args.length < v2.def.params.length) {
    if (v1.tag === "VNeutral" || v1.tag === "VLam") {
      const defGlobals = v2.def.moduleGlobals ?? v2.globals;
      const param = v2.def.params[v2.args.length]!;
      const uSubst = buildUnivSubst(v2.def.univParams, v2.univArgs);
      const pTyCore = uSubst ? substUnivInCore(param.ty, uSubst) : param.ty;
      const domVal = evalCore(v2.args, defGlobals, pTyCore);
      const fresh = makeNeutralVar(depth, param.name, domVal);
      const v1Applied =
        v1.tag === "VNeutral" && v1.ty?.tag === "VPi"
          ? { tag: "VNeutral" as const, ty: applyClosure(v1.ty.codomain, fresh), neu: { tag: "NApp" as const, fn: v1.neu, arg: fresh } }
          : applyVal(v1, fresh, defGlobals);
      return conv(
        depth + 1,
        v1Applied,
        applyVal(v2, fresh, defGlobals),
        strictOnly,
      );
    }
  }

  // Eta equivalence for functions
  if (!strictOnly && v1.tag === "VLam" && v2.tag === "VNeutral") {
    const fresh = makeNeutralVar(depth, v1.name, v1.domain);
    const appTy = v2.ty?.tag === "VPi" ? applyClosure(v2.ty.codomain, fresh) : null;
    return conv(
      depth + 1,
      applyClosure(v1.body, fresh),
      { tag: "VNeutral", ty: appTy, neu: { tag: "NApp", fn: v2.neu, arg: fresh } },
    );
  }
  if (!strictOnly && v2.tag === "VLam" && v1.tag === "VNeutral") {
    const fresh = makeNeutralVar(depth, v2.name, v2.domain);
    const appTy = v1.ty?.tag === "VPi" ? applyClosure(v1.ty.codomain, fresh) : null;
    return conv(
      depth + 1,
      { tag: "VNeutral", ty: appTy, neu: { tag: "NApp", fn: v1.neu, arg: fresh } },
      applyClosure(v2.body, fresh),
    );
  }

  if (v1.tag !== v2.tag) {
    return false;
  }

  switch (v1.tag) {
    case "VSort":
      return v2.tag === "VSort" && levelEq(levelOfSort(v1), levelOfSort(v2));
    case "VPrimType":
      return v2.tag === "VPrimType" && v1.kind === v2.kind;
    case "VNat":
      return v2.tag === "VNat" && v1.value === v2.value;
    case "VInt":
      return v2.tag === "VInt" && v1.value === v2.value;
    case "VBool":
      return v2.tag === "VBool" && v1.value === v2.value;
    case "VString":
      return v2.tag === "VString" && v1.value === v2.value;
    case "VUnit":
      return true;
    case "VPi": {
      if (v2.tag !== "VPi" || !conv(depth, v1.domain, v2.domain, strictOnly)) {
        return false;
      }
      const fresh = makeNeutralVar(depth, v1.name, v1.domain);
      return conv(depth + 1, applyClosure(v1.codomain, fresh), applyClosure(v2.codomain, fresh), strictOnly);
    }
    case "VLam": {
      if (v2.tag !== "VLam") return false;
      const fresh = makeNeutralVar(depth, v1.name, v1.domain);
      return conv(depth + 1, applyClosure(v1.body, fresh), applyClosure(v2.body, fresh), strictOnly);
    }
    case "VRecFn":
      return false;
    case "VRecordType": {
      if (v2.tag !== "VRecordType" || v1.fields.length !== v2.fields.length) return false;
      const env1 = [...v1.env];
      const env2 = [...v2.env];
      for (let i = 0; i < v1.fields.length; i++) {
        const f1 = v1.fields[i]!;
        const f2 = v2.fields[i]!;
        if (f1.name !== f2.name) return false;
        const t1 = evalCore(env1, v1.globals, f1.ty);
        const t2 = evalCore(env2, v2.globals, f2.ty);
        if (!conv(depth + i, t1, t2, strictOnly)) {
          return false;
        }
        const fresh = makeNeutralVar(depth + i, f1.name, t1);
        env1.push(fresh);
        env2.push(fresh);
      }
      return true;
    }
    case "VRecord": {
      if (v2.tag !== "VRecord" || v1.fields.size !== v2.fields.size) return false;
      for (const [k, fv1] of v1.fields) {
        const fv2 = v2.fields.get(k);
        if (fv2 === undefined || !conv(depth, fv1, fv2, strictOnly)) {
          return false;
        }
      }
      return true;
    }
    case "VEnumType": {
      if (
        v2.tag !== "VEnumType" ||
        (v1.enumId ?? v1.enumName) !== (v2.enumId ?? v2.enumName) ||
        !sameUnivArgs(v1.univArgs, v2.univArgs) ||
        v1.typeArgs.length !== v2.typeArgs.length
      ) {
        return false;
      }
      for (let i = 0; i < v1.typeArgs.length; i++) {
        if (!conv(depth, v1.typeArgs[i]!, v2.typeArgs[i]!, strictOnly)) {
          return false;
        }
      }
      return true;
    }
    case "VEnumVal": {
      if (
        v2.tag !== "VEnumVal" ||
        (v1.enumId ?? v1.enumName) !== (v2.enumId ?? v2.enumName) ||
        v1.variant !== v2.variant ||
        v1.fields.length !== v2.fields.length
      ) {
        return false;
      }
      for (let i = 0; i < v1.fields.length; i++) {
        if (!conv(depth, v1.fields[i]!.val, v2.fields[i]!.val, strictOnly)) {
          return false;
        }
      }
      return true;
    }
    case "VEqType":
      return (
        v2.tag === "VEqType" &&
        conv(depth, v1.ty, v2.ty, strictOnly) &&
        conv(depth, v1.left, v2.left, strictOnly) &&
        conv(depth, v1.right, v2.right, strictOnly)
      );
    case "VProof":
      return v2.tag === "VProof";
    case "VHostFn":
      return v2.tag === "VHostFn" && v1 === v2;
    case "VNeutral":
      return v2.tag === "VNeutral" && convNeutral(depth, v1.neu, v2.neu, strictOnly);
  }
}

function binPrecedence(op: CoreBinOpKind): number {
  switch (op) {
    case "||":
      return 1;
    case "&&":
      return 2;
    case "==":
    case "!=":
    case "<=":
    case "<":
    case ">=":
    case ">":
      return 3;
    case "+":
    case "-":
      return 4;
    case "*":
    case "/":
    case "%":
      return 5;
  }
}

function isSimpleRefinementRecord(term: Extract<CoreTerm, { tag: "RecordType" }>): boolean {
  return (
    term.fields.length === 2 &&
    term.fields[0]!.name === "value" &&
    term.fields[1]!.name === "prf" &&
    Boolean(term.fields[1]!.isProp)
  );
}

function isBoolTrueEqType(term: Extract<CoreTerm, { tag: "EqType" }>): boolean {
  return (
    term.ty.tag === "PrimType" &&
    term.ty.kind === "Bool" &&
    term.right.tag === "Lit" &&
    term.right.lit.tag === "Bool" &&
    term.right.lit.value === true &&
    !(term.left.tag === "Lit" && term.left.lit.tag === "Bool")
  );
}

export function prettyCore(
  term: CoreTerm,
  names: ReadonlyArray<string> = [],
  minPrec = 0,
): string {
  switch (term.tag) {
    case "Var":
      return names[names.length - 1 - term.index] ?? term.debugName ?? `#${term.index}`;
    case "Global":
      return term.univArgs && term.univArgs.length > 0
        ? `${term.name}@{${term.univArgs.map((u) => prettyLevelInner(u)).join(", ")}}`
        : term.name;
    case "Sort":
      return prettyLevel(levelOfSort(term));
    case "PrimType":
      return term.kind;
    case "Lit":
      switch (term.lit.tag) {
        case "Nat":
          return `${term.lit.value}n`;
        case "Int":
          return `${term.lit.value}`;
        case "Bool":
          return `${term.lit.value}`;
        case "String":
          return JSON.stringify(term.lit.value);
        case "Unit":
          return "unit";
      }
    case "Pi": {
      if (term.name === "_") {
        const dom = term.domain.tag === "Pi" ? `(${prettyCore(term.domain, names, 0)})` : prettyCore(term.domain, names, 0);
        const cod = prettyCore(term.codomain, [...names, term.name], 0);
        const raw = `${dom} -> ${cod}`;
        return minPrec > 0 ? `(${raw})` : raw;
      }
      const binderParts: string[] = [];
      const curNames = [...names];
      let cur: CoreTerm = term;
      while (cur.tag === "Pi" && cur.name !== "_") {
        binderParts.push(`${cur.name}: ${prettyCore(cur.domain, curNames, 0)}`);
        curNames.push(cur.name);
        cur = cur.codomain;
      }
      const cod = prettyCore(cur, curNames, 0);
      const raw = `(${binderParts.join(", ")}) -> ${cod}`;
      return minPrec > 0 ? `(${raw})` : raw;
    }
    case "Lam": {
      const raw = `(${term.name}: ${prettyCore(term.domain, names, 0)}) => ${prettyCore(term.body, [...names, term.name], 0)}`;
      return minPrec > 0 ? `(${raw})` : raw;
    }
    case "App":
      return `${prettyCore(term.fn, names, 10)}(${prettyCore(term.arg, names, 0)})`;
    case "Let":
      return `let ${term.name} = ${prettyCore(term.val, names, 0)}; ${prettyCore(term.body, [...names, term.name], 0)}`;
    case "If":
      return `if ${prettyCore(term.cond, names, 0)} { ${prettyCore(term.thenBranch, names, 0)} } else { ${prettyCore(term.elseBranch, names, 0)} }`;
    case "RecordType": {
      if (isSimpleRefinementRecord(term)) {
        const baseStr = prettyCore(term.fields[0]!.ty, names, 0);
        const prfTy = term.fields[1]!.ty;
        const unwrappedPrf = prfTy.tag === "EqType" && isBoolTrueEqType(prfTy) ? prfTy.left : prfTy;
        if (unwrappedPrf.tag === "Let" && unwrappedPrf.val.tag === "Var" && unwrappedPrf.val.index === 0) {
          const predStr = prettyCore(unwrappedPrf.body, [...names, "value", unwrappedPrf.name], 0);
          return `{ ${unwrappedPrf.name}: ${baseStr} | ${predStr} }`;
        }
        const predStr = prettyCore(unwrappedPrf, [...names, "value"], 0);
        return `{ value: ${baseStr} | ${predStr} }`;
      }
      const curNames = [...names];
      const parts: string[] = [];
      for (const f of term.fields) {
        parts.push(`${f.name}: ${prettyCore(f.ty, curNames, 0)}`);
        curNames.push(f.name);
      }
      return `{ ${parts.join(", ")} }`;
    }
    case "RecordLit":
      return `{ ${term.fields.map((f) => `${f.name}: ${prettyCore(f.val, names, 0)}`).join(", ")} }`;
    case "Field":
      return `${prettyCore(term.target, names, 10)}.${term.field}`;
    case "EnumType": {
      const uSuffix = term.univArgs && term.univArgs.length > 0
        ? `@{${term.univArgs.map((u) => prettyLevelInner(u)).join(", ")}}`
        : "";
      return term.typeArgs && term.typeArgs.length > 0
        ? `${term.enumName}${uSuffix}(${term.typeArgs.map((a) => prettyCore(a, names, 0)).join(", ")})`
        : `${term.enumName}${uSuffix}`;
    }
    case "EnumVal":
      return term.fields.length === 0
        ? `${term.enumName}.${term.variant}`
        : `${term.enumName}.${term.variant}(${term.fields.map((f) => prettyCore(f.val, names, 0)).join(", ")})`;
    case "Match":
      return `match ${prettyCore(term.scrutinee, names, 0)} { ... }`;
    case "Unary": {
      const inner = prettyCore(term.expr, names, 6);
      return `${term.op}${inner}`;
    }
    case "Bin": {
      const prec = binPrecedence(term.op);
      const rightMin = term.op === "+" || term.op === "*" || term.op === "&&" || term.op === "||" ? prec : prec + 1;
      const raw = `${prettyCore(term.left, names, prec)} ${term.op} ${prettyCore(term.right, names, rightMin)}`;
      return prec < minPrec ? `(${raw})` : raw;
    }
    case "EqType": {
      if (isBoolTrueEqType(term)) {
        return prettyCore(term.left, names, minPrec);
      }
      const raw = `${prettyCore(term.left, names, 3)} === ${prettyCore(term.right, names, 3)}`;
      return minPrec > 2 ? `(${raw})` : raw;
    }
    case "Refl":
      return "refl";
    case "Proof":
      return term.kind.toLowerCase();
  }
}

export function prettyTypeMultiLine(
  term: CoreTerm,
  names: ReadonlyArray<string> = [],
): string {
  if (term.tag === "RecordType" && !isSimpleRefinementRecord(term) && term.fields.length >= 2) {
    const curNames = [...names];
    const lines: string[] = [];
    for (const f of term.fields) {
      lines.push(`  ${f.name}: ${prettyCore(f.ty, curNames, 0)},`);
      curNames.push(f.name);
    }
    return `{\n${lines.join("\n")}\n}`;
  }
  return prettyCore(term, names, 0);
}

export function prettyValue(depth: number, val: Value, names: ReadonlyArray<string> = []): string {
  return prettyCore(quote(depth, val), names);
}

export function prettyValueMultiLine(
  depth: number,
  val: Value,
  names: ReadonlyArray<string> = [],
): string {
  return prettyTypeMultiLine(quote(depth, val), names);
}
