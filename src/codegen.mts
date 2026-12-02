import type { CoreTerm } from "./ast.mts";
import type { CheckedProgram } from "./check.mts";
import {
  owlIntDiv,
  owlIntMod,
  owlNatDiv,
  owlNatMod,
  type GlobalEntry,
  type GlobalEnumDef,
  type GlobalEnv,
  type GlobalFnDef,
} from "./nbe.mts";

const OWL_TYPE_ARGS = Symbol("owl.typeArgs");

// Sentinel callable returned for erased types/proofs/laws so calling an erased
// helper/law proof term as an argument to another function safely erases to itself.
const ERASED_PROOF: (..._args: unknown[]) => unknown = () => ERASED_PROOF;

// Runtime proof tokens are tracked in an unexported WeakMap keyed by both the
// function Symbol and deep-cloned data arguments so mutations cannot replay tokens.
const issuedProofs = new WeakMap<
  object,
  { readonly fnKey: symbol; readonly dataArgs: ReadonlyArray<unknown> }
>();

function attachTypeArgs<T extends Record<string, unknown>>(obj: T, typeArgs: ReadonlyArray<unknown>): T {
  Object.defineProperty(obj, OWL_TYPE_ARGS, {
    value: [...typeArgs],
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return obj;
}

function getAttachedTypeArgs(val: unknown): ReadonlyArray<unknown> | undefined {
  if (typeof val !== "object" || val === null) {
    return undefined;
  }
  return (val as Record<PropertyKey, unknown>)[OWL_TYPE_ARGS] as ReadonlyArray<unknown> | undefined;
}

function deepCloneRuntime(val: unknown): unknown {
  if (val === null || typeof val !== "object") {
    return val;
  }
  if (typeof val === "function") {
    return val;
  }
  if (Array.isArray(val)) {
    return val.map((item) => deepCloneRuntime(item));
  }
  const cloned: Record<string, unknown> = {};
  for (const [k, v] of Object.entries(val as Record<string, unknown>)) {
    cloned[k] = deepCloneRuntime(v);
  }
  const tArgs = getAttachedTypeArgs(val);
  if (tArgs !== undefined) {
    attachTypeArgs(cloned, tArgs.map((a) => deepCloneRuntime(a)));
  }
  return cloned;
}

function mintProofToken(fnKey: symbol, dataArgs: ReadonlyArray<unknown>): object {
  const token = Object.freeze({ __owlProofFor: fnKey.description ?? "fn" });
  issuedProofs.set(token, { fnKey, dataArgs: dataArgs.map((a) => deepCloneRuntime(a)) });
  return token;
}

function isValidProofToken(
  token: unknown,
  fnKey: symbol,
  dataArgs: ReadonlyArray<unknown>,
): boolean {
  if (typeof token !== "object" || token === null) {
    return false;
  }
  const entry = issuedProofs.get(token);
  if (!entry || entry.fnKey !== fnKey || entry.dataArgs.length !== dataArgs.length) {
    return false;
  }
  return entry.dataArgs.every((arg, i) => deepEqual(arg, dataArgs[i]));
}

function deepEqual(a: unknown, b: unknown): boolean {
  if (Object.is(a, b)) {
    return true;
  }
  if (typeof a !== "object" || a === null || typeof b !== "object" || b === null) {
    return false;
  }
  const objA = a as Record<string, unknown>;
  const objB = b as Record<string, unknown>;
  const keysA = Object.keys(objA);
  const keysB = Object.keys(objB);
  if (keysA.length !== keysB.length) {
    return false;
  }
  for (const k of keysA) {
    if (!Object.prototype.hasOwnProperty.call(objB, k) || !deepEqual(objA[k], objB[k])) {
      return false;
    }
  }
  return true;
}

function isErasedParam(ty: CoreTerm): boolean {
  return ty.tag === "Sort";
}

function unwrapEnumTypeArgs(term: CoreTerm): ReadonlyArray<CoreTerm> | null {
  if (term.tag === "EnumType") {
    return term.typeArgs ?? [];
  }
  if (term.tag === "App") {
    const args: CoreTerm[] = [];
    let cur: CoreTerm = term;
    while (cur.tag === "App") {
      args.push(cur.arg);
      cur = cur.fn;
    }
    args.reverse();
    if (cur.tag === "Global") {
      return args;
    }
  }
  return null;
}

function resolveRuntimeEnumDef(
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  enumName: string,
  enumId?: string,
): GlobalEnumDef | undefined {
  if (enumId !== undefined) {
    const byId = enumDefs.get(enumId);
    if (byId) return byId;
  }
  const gEnum = globals.get(enumName);
  if (gEnum?.tag === "Enum") {
    return gEnum;
  }
  return enumDefs.get(enumName);
}

function extractMatchedVarPattern(
  pattern: CoreTerm,
  actualVal: unknown,
  targetVarIndex: number,
): { readonly found: boolean; readonly value?: unknown } {
  if (pattern.tag === "Var" && pattern.index === targetVarIndex) {
    return { found: true, value: actualVal };
  }
  if (pattern.tag === "Bin" && pattern.op === "+" && pattern.domainKind === "Nat" && typeof actualVal === "bigint") {
    if (pattern.left.tag === "Var" && pattern.left.index === targetVarIndex && pattern.right.tag === "Lit" && pattern.right.lit.tag === "Nat") {
      return { found: true, value: actualVal - pattern.right.lit.value };
    }
    if (pattern.right.tag === "Var" && pattern.right.index === targetVarIndex && pattern.left.tag === "Lit" && pattern.left.lit.tag === "Nat") {
      return { found: true, value: actualVal - pattern.left.lit.value };
    }
  }
  return { found: false };
}

function mentionsVarIndex(term: CoreTerm, varIdx: number): boolean {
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
      return mentionsVarIndex(term.domain, varIdx) || mentionsVarIndex(term.codomain, varIdx + 1);
    case "Lam":
      return mentionsVarIndex(term.domain, varIdx) || mentionsVarIndex(term.body, varIdx + 1);
    case "App":
      return mentionsVarIndex(term.fn, varIdx) || mentionsVarIndex(term.arg, varIdx);
    case "Let":
      return mentionsVarIndex(term.ty, varIdx) || mentionsVarIndex(term.val, varIdx) || mentionsVarIndex(term.body, varIdx + 1);
    case "If":
      return mentionsVarIndex(term.cond, varIdx) || mentionsVarIndex(term.thenBranch, varIdx) || mentionsVarIndex(term.elseBranch, varIdx);
    case "RecordType":
      return term.fields.some((f, j) => mentionsVarIndex(f.ty, varIdx + j));
    case "RecordLit":
      return term.fields.some((f) => !f.erased && mentionsVarIndex(f.val, varIdx));
    case "Field":
      return mentionsVarIndex(term.target, varIdx);
    case "EnumType":
      return term.typeArgs?.some((a) => mentionsVarIndex(a, varIdx)) ?? false;
    case "EnumVal":
      return term.fields.some((f) => !f.erased && mentionsVarIndex(f.val, varIdx));
    case "Match":
      return (
        mentionsVarIndex(term.scrutinee, varIdx) ||
        term.cases.some((c) => mentionsVarIndex(c.body, varIdx + c.bindings.length))
      );
    case "Unary":
      return mentionsVarIndex(term.expr, varIdx);
    case "Bin":
      return mentionsVarIndex(term.left, varIdx) || mentionsVarIndex(term.right, varIdx);
    case "EqType":
      return mentionsVarIndex(term.ty, varIdx) || mentionsVarIndex(term.left, varIdx) || mentionsVarIndex(term.right, varIdx);
  }
}

function evalRuntime(
  term: CoreTerm,
  env: ReadonlyArray<unknown>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): unknown {
  switch (term.tag) {
    case "Var":
      return env[env.length - 1 - term.index];
    case "Global": {
      const entry: GlobalEntry | undefined = globals.get(term.name);
      if (!entry) {
        throw new Error(`Runtime error: unknown global '${term.name}'`);
      }
      if (entry.tag === "Fn") {
        return evalRuntime(entry.body, [], entry.moduleGlobals ?? globals, enumDefs);
      }
      return ERASED_PROOF;
    }
    case "Sort":
    case "PrimType":
    case "RecordType":
    case "EnumType":
    case "EqType":
    case "Refl":
    case "Pi":
      return ERASED_PROOF;
    case "Proof":
      if (term.kind === "Absurd") {
        throw new Error("Runtime error: unreachable absurd branch executed");
      }
      return ERASED_PROOF;
    case "Lit":
      switch (term.lit.tag) {
        case "Nat":
        case "Int":
        case "Bool":
        case "String":
          return term.lit.value;
        case "Unit":
          return undefined;
      }
    case "Lam":
      return (arg: unknown) => evalRuntime(term.body, [...env, arg], globals, enumDefs);
    case "App": {
      const fnVal = evalRuntime(term.fn, env, globals, enumDefs);
      if (fnVal === ERASED_PROOF || typeof fnVal !== "function") {
        return ERASED_PROOF;
      }
      const argVal = evalRuntime(term.arg, env, globals, enumDefs);
      return (fnVal as (arg: unknown) => unknown)(argVal);
    }
    case "Let": {
      const val = evalRuntime(term.val, env, globals, enumDefs);
      return evalRuntime(term.body, [...env, val], globals, enumDefs);
    }
    case "If": {
      const cond = evalRuntime(term.cond, env, globals, enumDefs) as boolean;
      return cond
        ? evalRuntime(term.thenBranch, env, globals, enumDefs)
        : evalRuntime(term.elseBranch, env, globals, enumDefs);
    }
    case "RecordLit": {
      const obj: Record<string, unknown> = {};
      for (const f of term.fields) {
        if (f.erased) {
          continue;
        }
        obj[f.name] = evalRuntime(f.val, env, globals, enumDefs);
      }
      return obj;
    }
    case "Field": {
      const target = evalRuntime(term.target, env, globals, enumDefs) as Record<string, unknown>;
      return target[term.field];
    }
    case "EnumVal": {
      const obj: Record<string, unknown> = { tag: term.variant };
      for (const f of term.fields) {
        if (f.erased) {
          continue;
        }
        obj[f.name] = evalRuntime(f.val, env, globals, enumDefs);
      }
      if (term.typeArgs && term.typeArgs.length > 0) {
        const evaluatedArgs = term.typeArgs.map((a) => evalRuntime(a, env, globals, enumDefs));
        attachTypeArgs(obj, evaluatedArgs);
      }
      return obj;
    }
    case "Match": {
      if (term.enumName === "Nat") {
        const n = evalRuntime(term.scrutinee, env, globals, enumDefs) as bigint;
        if (n === 0n) {
          const zeroCase = term.cases.find((c) => c.variant === "Zero");
          if (!zeroCase) {
            throw new Error("Runtime error: unmatched Nat Zero case");
          }
          return evalRuntime(zeroCase.body, env, globals, enumDefs);
        }
        const succCase = term.cases.find((c) => c.variant === "Succ");
        if (!succCase) {
          throw new Error("Runtime error: unmatched Nat Succ case");
        }
        return evalRuntime(succCase.body, [...env, n - 1n], globals, enumDefs);
      }
      const scrut = evalRuntime(term.scrutinee, env, globals, enumDefs) as { readonly tag: string } & Record<string, unknown>;
      const matched = term.cases.find((c) => c.variant === scrut.tag);
      if (!matched) {
        throw new Error(`Runtime error: unmatched enum variant '${scrut.tag}'`);
      }
      const enumDef = resolveRuntimeEnumDef(globals, enumDefs, term.enumName, term.enumId);
      const variantDef = enumDef?.variants.find((v) => v.name === scrut.tag);
      let boundVals: unknown[] = [];
      if (variantDef) {
        boundVals = variantDef.fields.map((f) => (f.implicit || f.isProp ? undefined : scrut[f.name]));
        // Recover implicit variant fields (e.g. VCons{m}(head, tail: Vec(T, m))) from explicit field type args
        for (let fi = 0; fi < variantDef.fields.length; fi++) {
          const implField = variantDef.fields[fi]!;
          if (!implField.implicit || implField.ty.tag === "Sort" || implField.isProp) continue;
          for (let fj = 0; fj < variantDef.fields.length; fj++) {
            const explicitField = variantDef.fields[fj]!;
            if (explicitField.implicit || explicitField.isProp) continue;
            const eArgs = unwrapEnumTypeArgs(explicitField.ty);
            if (!eArgs) continue;
            const fieldTypeArgs = getAttachedTypeArgs(scrut[explicitField.name]);
            if (!fieldTypeArgs) continue;
            for (let ai = 0; ai < eArgs.length && ai < fieldTypeArgs.length; ai++) {
              const matchedRes = extractMatchedVarPattern(
                eArgs[ai]!,
                fieldTypeArgs[ai],
                fi < fj ? fj - fi - 1 : -1,
              );
              if (matchedRes.found) {
                boundVals[fi] = matchedRes.value;
                break;
              }
            }
          }
        }
      }
      return evalRuntime(matched.body, [...env, ...boundVals], globals, enumDefs);
    }
    case "Unary": {
      const val = evalRuntime(term.expr, env, globals, enumDefs);
      if (term.op === "!") return !(val as boolean);
      return -(val as bigint);
    }
    case "Bin": {
      if (term.op === "&&") {
        const l = evalRuntime(term.left, env, globals, enumDefs) as boolean;
        return l ? (evalRuntime(term.right, env, globals, enumDefs) as boolean) : false;
      }
      if (term.op === "||") {
        const l = evalRuntime(term.left, env, globals, enumDefs) as boolean;
        return l ? true : (evalRuntime(term.right, env, globals, enumDefs) as boolean);
      }
      const l = evalRuntime(term.left, env, globals, enumDefs);
      const r = evalRuntime(term.right, env, globals, enumDefs);
      switch (term.op) {
        case "+":
          return term.domainKind === "String" ? (l as string) + (r as string) : (l as bigint) + (r as bigint);
        case "-": {
          const diff = (l as bigint) - (r as bigint);
          return term.domainKind === "Nat" ? (diff >= 0n ? diff : 0n) : diff;
        }
        case "*":
          return (l as bigint) * (r as bigint);
        case "/":
          return term.domainKind === "Nat"
            ? owlNatDiv(l as bigint, r as bigint)
            : owlIntDiv(l as bigint, r as bigint);
        case "%":
          return term.domainKind === "Nat"
            ? owlNatMod(l as bigint, r as bigint)
            : owlIntMod(l as bigint, r as bigint);
        case "==":
          return deepEqual(l, r);
        case "!=":
          return !deepEqual(l, r);
        case "<=":
          return (l as bigint) <= (r as bigint);
        case "<":
          return (l as bigint) < (r as bigint);
        case ">=":
          return (l as bigint) >= (r as bigint);
        case ">":
          return (l as bigint) > (r as bigint);
      }
    }
  }
}

function evalPropPredicate(
  propTerm: CoreTerm,
  env: ReadonlyArray<unknown>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  if (propTerm.tag === "EqType") {
    const l = evalRuntime(propTerm.left, env, globals, enumDefs);
    const r = evalRuntime(propTerm.right, env, globals, enumDefs);
    return deepEqual(l, r);
  }
  const res = evalRuntime(propTerm, env, globals, enumDefs);
  if (typeof res === "boolean") {
    return res;
  }
  throw new Error(`Runtime proof check is not decidable for predicate of shape '${propTerm.tag}'`);
}

function findImplicitExtractors(
  def: GlobalFnDef,
  dataParamIndices: ReadonlyArray<number>,
  innerBody: CoreTerm,
): Map<number, (dataArgs: ReadonlyArray<unknown>) => unknown> {
  const extractors = new Map<number, (dataArgs: ReadonlyArray<unknown>) => unknown>();
  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    if (!p.implicit || isErasedParam(p.ty) || p.isProp) continue;
    const bodyVarIdx = def.params.length - 1 - i;
    const usedInBody = mentionsVarIndex(innerBody, bodyVarIdx);
    const usedInProp = def.params.some(
      (other, j) => j > i && other.isProp && mentionsVarIndex(other.ty, j - 1 - i),
    );
    if (!usedInBody && !usedInProp) continue;

    for (let dIdx = 0; dIdx < dataParamIndices.length; dIdx++) {
      const pPos = dataParamIndices[dIdx]!;
      if (pPos <= i) continue;
      const dp = def.params[pPos]!;
      const dpArgs = unwrapEnumTypeArgs(dp.ty);
      if (!dpArgs) continue;
      const targetIdxInDp = pPos - 1 - i;
      for (let ai = 0; ai < dpArgs.length; ai++) {
        const pat = dpArgs[ai]!;
        if (pat.tag === "Var" && pat.index === targetIdxInDp) {
          extractors.set(i, (dataArgs) => getAttachedTypeArgs(dataArgs[dIdx])?.[ai]);
          break;
        }
        if (pat.tag === "Bin" && pat.op === "+" && pat.domainKind === "Nat") {
          const offset =
            pat.left.tag === "Var" && pat.left.index === targetIdxInDp && pat.right.tag === "Lit" && pat.right.lit.tag === "Nat"
              ? pat.right.lit.value
              : pat.right.tag === "Var" && pat.right.index === targetIdxInDp && pat.left.tag === "Lit" && pat.left.lit.tag === "Nat"
                ? pat.left.lit.value
                : null;
          if (offset !== null) {
            extractors.set(i, (dataArgs) => {
              const raw = getAttachedTypeArgs(dataArgs[dIdx])?.[ai];
              return typeof raw === "bigint" ? raw - offset : undefined;
            });
            break;
          }
        }
      }
      if (extractors.has(i)) break;
    }
  }
  return extractors;
}

function buildRuntimeFn(
  def: GlobalFnDef,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): unknown {
  const fnGlobals = def.moduleGlobals ?? globals;
  const fnKey = Symbol(def.name);
  let innerBody: CoreTerm = def.body;
  for (let i = 0; i < def.params.length; i++) {
    if (innerBody.tag === "Lam") {
      innerBody = innerBody.body;
    }
  }

  const dataParamIndices: number[] = [];
  const propParamIndices: number[] = [];
  def.params.forEach((p, idx) => {
    if (isErasedParam(p.ty)) {
      return;
    }
    if (p.isProp) {
      propParamIndices.push(idx);
      return;
    }
    if (p.implicit) {
      return;
    }
    dataParamIndices.push(idx);
  });

  const implicitExtractors = findImplicitExtractors(def, dataParamIndices, innerBody);

  // If a runtime-used implicit non-Sort/non-Prop parameter cannot be recovered from
  // any explicit indexed enum argument, fall back to accepting it in dataParamIndices.
  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    if (!p.implicit || isErasedParam(p.ty) || p.isProp) continue;
    if (implicitExtractors.has(i)) continue;
    const bodyVarIdx = def.params.length - 1 - i;
    const usedInBody = mentionsVarIndex(innerBody, bodyVarIdx);
    const usedInProp = def.params.some(
      (other, j) => j > i && other.isProp && mentionsVarIndex(other.ty, j - 1 - i),
    );
    if (usedInBody || usedInProp) {
      dataParamIndices.push(i);
    }
  }
  dataParamIndices.sort((a, b) => a - b);

  const buildFullEnv = (dataArgs: ReadonlyArray<unknown>): unknown[] => {
    const env = new Array<unknown>(def.params.length).fill(ERASED_PROOF);
    for (let i = 0; i < dataParamIndices.length; i++) {
      env[dataParamIndices[i]!] = dataArgs[i];
    }
    for (const [idx, extractFn] of implicitExtractors) {
      env[idx] = extractFn(dataArgs);
    }
    return env;
  };

  if (propParamIndices.length === 0) {
    return (...args: unknown[]): unknown => {
      const env = buildFullEnv(args);
      return evalRuntime(innerBody, env, fnGlobals, enumDefs);
    };
  }

  const check = (...dataArgs: unknown[]): object | null => {
    const env = buildFullEnv(dataArgs);
    for (const pi of propParamIndices) {
      const param = def.params[pi]!;
      const ok = evalPropPredicate(param.ty, env.slice(0, pi), fnGlobals, enumDefs);
      if (!ok) {
        return null;
      }
    }
    return mintProofToken(fnKey, dataArgs);
  };

  const mainFn = (...allArgs: unknown[]): unknown => {
    const dataCount = dataParamIndices.length;
    const dataArgs = allArgs.slice(0, dataCount);
    const prfToken = allArgs[dataCount];
    if (!isValidProofToken(prfToken, fnKey, dataArgs)) {
      throw new Error(
        `[Owl Runtime Guard] Invalid or missing proof token for '${def.name}'. Call '${def.name}.check(...)' or '${def.name}.try(...)' first.`,
      );
    }
    const env = buildFullEnv(dataArgs);
    for (const pi of propParamIndices) {
      const param = def.params[pi]!;
      try {
        if (!evalPropPredicate(param.ty, env.slice(0, pi), fnGlobals, enumDefs)) {
          throw new Error(
            `[Owl Runtime Guard] Precondition failed for '${def.name}' at call time.`,
          );
        }
      } catch (err) {
        if (err instanceof Error && err.message.startsWith("[Owl Runtime Guard]")) {
          throw err;
        }
      }
    }
    return evalRuntime(innerBody, env, fnGlobals, enumDefs);
  };

  const tryFn = (...dataArgs: unknown[]): unknown => {
    const token = check(...dataArgs);
    if (token === null) {
      return null;
    }
    return mainFn(...dataArgs, token);
  };

  return Object.assign(mainFn, { check, try: tryFn });
}

function buildRuntimeEnumVariantCtor(
  enumDef: GlobalEnumDef,
  variant: GlobalEnumDef["variants"][number],
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): unknown {
  const runtimeFields = variant.fields.filter((f) => !f.implicit && !f.isProp);
  const needsIndices = enumDef.indices.length > 0;

  const makeObj = (args: ReadonlyArray<unknown>): Record<string, unknown> => {
    const obj: Record<string, unknown> = { tag: variant.name };
    runtimeFields.forEach((f, idx) => {
      obj[f.name] = args[idx];
    });
    if (needsIndices) {
      const fieldVals = new Array<unknown>(variant.fields.length).fill(undefined);
      let argIdx = 0;
      for (let fi = 0; fi < variant.fields.length; fi++) {
        const f = variant.fields[fi]!;
        if (!f.implicit && !f.isProp) {
          fieldVals[fi] = args[argIdx];
          argIdx += 1;
        }
      }
      // Recover implicit variant fields (e.g. {m: Nat} from tail: Vec(T, m))
      for (let fi = 0; fi < variant.fields.length; fi++) {
        const f = variant.fields[fi]!;
        if (!f.implicit || f.ty.tag === "Sort" || f.isProp) continue;
        for (let fj = 0; fj < variant.fields.length; fj++) {
          if (fj <= fi) continue;
          const ef = variant.fields[fj]!;
          if (ef.implicit || ef.isProp) continue;
          const efArgs = unwrapEnumTypeArgs(ef.ty);
          if (!efArgs) continue;
          const tArgs = getAttachedTypeArgs(fieldVals[fj]);
          if (!tArgs) continue;
          const targetIdx = fj - fi - 1;
          for (let ai = 0; ai < efArgs.length && ai < tArgs.length; ai++) {
            const m = extractMatchedVarPattern(efArgs[ai]!, tArgs[ai], targetIdx);
            if (m.found) {
              fieldVals[fi] = m.value;
              break;
            }
          }
          if (fieldVals[fi] !== undefined) break;
        }
      }
      const envPrefix = new Array<unknown>(enumDef.params.length).fill(undefined);
      const evalEnv = [...envPrefix, ...fieldVals];
      const idxVals = (variant.returnIndices ?? []).map((ic) => evalRuntime(ic, evalEnv, globals, enumDefs));
      attachTypeArgs(obj, [...envPrefix, ...idxVals]);
    }
    return obj;
  };

  if (runtimeFields.length === 0) {
    return makeObj([]);
  }
  return (...args: unknown[]) => makeObj(args);
}

export function compileCheckedProgram(program: CheckedProgram): Record<string, unknown> {
  const exportsObj: Record<string, unknown> = {};

  for (const name of program.declOrder) {
    const entry = program.globals.get(name);
    if (!entry) continue;

    if (entry.tag === "Fn") {
      exportsObj[name] = buildRuntimeFn(entry, program.globals, program.enumDefs);
    } else if (entry.tag === "Enum") {
      const enumNamespace: Record<string, unknown> = {};
      for (const variant of entry.variants) {
        enumNamespace[variant.name] = buildRuntimeEnumVariantCtor(
          entry,
          variant,
          program.globals,
          program.enumDefs,
        );
      }
      exportsObj[name] = enumNamespace;
    }
  }

  return exportsObj;
}
