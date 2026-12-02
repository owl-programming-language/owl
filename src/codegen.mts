import type { CoreTerm } from "./ast.mts";
import type { CheckedProgram } from "./check.mts";
import type { GlobalEntry, GlobalEnv, GlobalFnDef } from "./nbe.mts";

// Runtime proof tokens are tracked in an unexported WeakSet per function so
// external callers cannot forge proof tokens even with `as any` in TypeScript.
const issuedProofs = new WeakMap<object, string>();

function mintProofToken(fnName: string): object {
  const token = Object.freeze({ __owlProofFor: fnName });
  issuedProofs.set(token, fnName);
  return token;
}

function isValidProofToken(token: unknown, fnName: string): boolean {
  return typeof token === "object" && token !== null && issuedProofs.get(token) === fnName;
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

function evalRuntime(term: CoreTerm, env: ReadonlyArray<unknown>, globals: GlobalEnv): unknown {
  switch (term.tag) {
    case "Var":
      return env[env.length - 1 - term.index];
    case "Global": {
      const entry: GlobalEntry | undefined = globals.get(term.name);
      if (!entry) {
        throw new Error(`Runtime error: unknown global '${term.name}'`);
      }
      if (entry.tag === "Fn") {
        return evalRuntime(entry.body, [], globals);
      }
      return undefined;
    }
    case "Sort":
    case "PrimType":
    case "RecordType":
    case "EnumType":
    case "EqType":
    case "Refl":
    case "Proof":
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
      return (arg: unknown) => evalRuntime(term.body, [...env, arg], globals);
    case "App": {
      const fnVal = evalRuntime(term.fn, env, globals) as (arg: unknown) => unknown;
      const argVal = evalRuntime(term.arg, env, globals);
      return fnVal(argVal);
    }
    case "Let": {
      const val = evalRuntime(term.val, env, globals);
      return evalRuntime(term.body, [...env, val], globals);
    }
    case "If": {
      const cond = evalRuntime(term.cond, env, globals) as boolean;
      return cond
        ? evalRuntime(term.thenBranch, env, globals)
        : evalRuntime(term.elseBranch, env, globals);
    }
    case "RecordLit": {
      const obj: Record<string, unknown> = {};
      for (const f of term.fields) {
        obj[f.name] = evalRuntime(f.val, env, globals);
      }
      return obj;
    }
    case "Field": {
      const target = evalRuntime(term.target, env, globals) as Record<string, unknown>;
      return target[term.field];
    }
    case "EnumVal": {
      const obj: Record<string, unknown> = { tag: term.variant };
      for (const f of term.fields) {
        obj[f.name] = evalRuntime(f.val, env, globals);
      }
      return obj;
    }
    case "Match": {
      const scrut = evalRuntime(term.scrutinee, env, globals) as { readonly tag: string } & Record<string, unknown>;
      const matched = term.cases.find((c) => c.variant === scrut.tag);
      if (!matched) {
        throw new Error(`Runtime error: unmatched enum variant '${scrut.tag}'`);
      }
      const enumDef = globals.get(term.enumName);
      const variantDef = enumDef?.tag === "Enum" ? enumDef.variants.find((v) => v.name === scrut.tag) : undefined;
      const boundVals: unknown[] = variantDef
        ? variantDef.fields.map((f) => scrut[f.name])
        : [];
      return evalRuntime(matched.body, [...env, ...boundVals], globals);
    }
    case "Unary": {
      const val = evalRuntime(term.expr, env, globals);
      if (term.op === "!") return !(val as boolean);
      return -(val as bigint);
    }
    case "Bin": {
      if (term.op === "&&") {
        const l = evalRuntime(term.left, env, globals) as boolean;
        return l ? (evalRuntime(term.right, env, globals) as boolean) : false;
      }
      if (term.op === "||") {
        const l = evalRuntime(term.left, env, globals) as boolean;
        return l ? true : (evalRuntime(term.right, env, globals) as boolean);
      }
      const l = evalRuntime(term.left, env, globals);
      const r = evalRuntime(term.right, env, globals);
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

function evalPropPredicate(propTerm: CoreTerm, env: ReadonlyArray<unknown>, globals: GlobalEnv): boolean {
  if (propTerm.tag === "EqType") {
    const l = evalRuntime(propTerm.left, env, globals);
    const r = evalRuntime(propTerm.right, env, globals);
    return deepEqual(l, r);
  }
  const res = evalRuntime(propTerm, env, globals);
  if (typeof res === "boolean") {
    return res;
  }
  throw new Error(`Runtime proof check is not decidable for predicate of shape '${propTerm.tag}'`);
}

function buildRuntimeFn(def: GlobalFnDef, globals: GlobalEnv): unknown {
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
      return evalRuntime(innerBody, env, globals);
    };
  }

  // Function gated by 1+ Prop proofs: TS caller passes (...dataArgs, prf)
  const check = (...dataArgs: unknown[]): object | null => {
    const env = new Array<unknown>(def.params.length).fill(undefined);
    let dataIdx = 0;
    for (let i = 0; i < def.params.length; i++) {
      const param = def.params[i]!;
      if (isErasedParam(param.ty)) {
        env[i] = undefined;
      } else if (param.isProp) {
        const ok = evalPropPredicate(param.ty, env.slice(0, i), globals);
        if (!ok) {
          return null;
        }
        env[i] = undefined;
      } else {
        env[i] = dataArgs[dataIdx];
        dataIdx += 1;
      }
    }
    return mintProofToken(def.name);
  };

  const mainFn = (...allArgs: unknown[]): unknown => {
    const dataCount = dataParamIndices.length;
    const dataArgs = allArgs.slice(0, dataCount);
    const prfToken = allArgs[dataCount];
    if (!isValidProofToken(prfToken, def.name)) {
      throw new Error(
        `[Owl Runtime Guard] Invalid or missing proof token for '${def.name}'. Call '${def.name}.check(...)' or '${def.name}.try(...)' first.`,
      );
    }
    const env = buildFullEnv(dataArgs);
    return evalRuntime(innerBody, env, globals);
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
      exportsObj[name] = buildRuntimeFn(entry, program.globals);
    } else if (entry.tag === "Enum") {
      const enumNamespace: Record<string, unknown> = {};
      for (const variant of entry.variants) {
        if (variant.fields.length === 0) {
          enumNamespace[variant.name] = { tag: variant.name };
        } else {
          enumNamespace[variant.name] = (...args: unknown[]) => {
            const obj: Record<string, unknown> = { tag: variant.name };
            variant.fields.forEach((f, idx) => {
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
