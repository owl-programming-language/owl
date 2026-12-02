import type { CoreTerm } from "./ast.mts";
import type { CheckedProgram } from "./check.mts";
import type { GlobalEntry, GlobalEnumDef, GlobalEnv, GlobalFnDef } from "./nbe.mts";

// Runtime proof tokens are tracked in an unexported WeakMap keyed by both the
// function Symbol and the checked data arguments so tokens cannot be replayed across args.
const issuedProofs = new WeakMap<
  object,
  { readonly fnKey: symbol; readonly dataArgs: ReadonlyArray<unknown> }
>();

function mintProofToken(fnKey: symbol, dataArgs: ReadonlyArray<unknown>): object {
  const token = Object.freeze({ __owlProofFor: fnKey.description ?? "fn" });
  issuedProofs.set(token, { fnKey, dataArgs: [...dataArgs] });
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
      return undefined;
    }
    case "Sort":
    case "PrimType":
    case "RecordType":
    case "EnumType":
    case "EqType":
    case "Refl":
      return undefined;
    case "Proof":
      if (term.kind === "Absurd") {
        throw new Error("Runtime error: unreachable absurd branch executed");
      }
      return undefined;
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
    case "Pi":
      return undefined;
    case "Lam":
      return (arg: unknown) => evalRuntime(term.body, [...env, arg], globals, enumDefs);
    case "App": {
      const fnVal = evalRuntime(term.fn, env, globals, enumDefs) as (arg: unknown) => unknown;
      const argVal = evalRuntime(term.arg, env, globals, enumDefs);
      return fnVal(argVal);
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
      const gEnum = globals.get(term.enumName);
      const enumDef = gEnum?.tag === "Enum" ? gEnum : enumDefs.get(term.enumName);
      const variantDef = enumDef?.variants.find((v) => v.name === scrut.tag);
      const boundVals: unknown[] = variantDef
        ? variantDef.fields.map((f) => (f.implicit || f.isProp ? undefined : scrut[f.name]))
        : [];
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

function buildRuntimeFn(
  def: GlobalFnDef,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): unknown {
  const fnGlobals = def.moduleGlobals ?? globals;
  const fnKey = Symbol(def.name);
  // Identify body inner expression after stripping top-level parameter Lambdas
  let innerBody: CoreTerm = def.body;
  for (let i = 0; i < def.params.length; i++) {
    if (innerBody.tag === "Lam") {
      innerBody = innerBody.body;
    }
  }

  const dataParamIndices: number[] = [];
  const propParamIndices: number[] = [];
  const sortParamIndices: number[] = [];
  def.params.forEach((p, idx) => {
    if (isErasedParam(p.ty)) {
      sortParamIndices.push(idx);
    } else if (p.isProp) {
      propParamIndices.push(idx);
    } else if (p.implicit) {
      sortParamIndices.push(idx);
    } else {
      dataParamIndices.push(idx);
    }
  });

  const buildFullEnv = (dataArgs: ReadonlyArray<unknown>): unknown[] => {
    const env = new Array<unknown>(def.params.length).fill(undefined);
    for (let i = 0; i < dataParamIndices.length; i++) {
      env[dataParamIndices[i]!] = dataArgs[i];
    }
    return env;
  };

  if (propParamIndices.length === 0) {
    // Pure data/polymorphic function: TS caller passes only dataArgs (Sort params erased)
    return (...args: unknown[]): unknown => {
      const env = buildFullEnv(args);
      return evalRuntime(innerBody, env, fnGlobals, enumDefs);
    };
  }

  // Function gated by 1+ Prop proofs: TS caller passes (...dataArgs, prf)
  const check = (...dataArgs: unknown[]): object | null => {
    const env = new Array<unknown>(def.params.length).fill(undefined);
    let dataIdx = 0;
    for (let i = 0; i < def.params.length; i++) {
      const param = def.params[i]!;
      if (isErasedParam(param.ty) || param.implicit) {
        env[i] = undefined;
      } else if (param.isProp) {
        const ok = evalPropPredicate(param.ty, env.slice(0, i), fnGlobals, enumDefs);
        if (!ok) {
          return null;
        }
        env[i] = undefined;
      } else {
        env[i] = dataArgs[dataIdx];
        dataIdx += 1;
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
        const runtimeFields = variant.fields.filter((f) => !f.implicit && !f.isProp);
        if (runtimeFields.length === 0) {
          enumNamespace[variant.name] = { tag: variant.name };
        } else {
          enumNamespace[variant.name] = (...args: unknown[]) => {
            const obj: Record<string, unknown> = { tag: variant.name };
            runtimeFields.forEach((f, idx) => {
              obj[f.name] = args[idx];
            });
            return obj;
          };
        }
      }
      exportsObj[name] = enumNamespace;
    }
  }

  return exportsObj;
}
