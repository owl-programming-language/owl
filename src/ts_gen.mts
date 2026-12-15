import fs from "node:fs";
import path from "node:path";
import type { CoreTerm } from "./ast.mts";
import {
  collectModuleEnumTypes,
  findOwlTypesImport,
  renderCoreType,
  renderEnumTypeAliasDef,
  renderValueType,
} from "./dts_gen.mts";
import { loadHooModule, type OwlModuleMeta } from "./module.mts";
import {
  applyClosure,
  evalCore,
  makeNeutralVar,
  type GlobalEntry,
  type GlobalEnumDef,
  type GlobalEnv,
  type GlobalFnDef,
  type Value,
} from "./nbe.mts";

const JS_RESERVED = new Set([
  "break",
  "case",
  "catch",
  "class",
  "const",
  "continue",
  "debugger",
  "default",
  "delete",
  "do",
  "else",
  "enum",
  "export",
  "extends",
  "false",
  "finally",
  "for",
  "function",
  "if",
  "import",
  "in",
  "instanceof",
  "new",
  "null",
  "return",
  "super",
  "switch",
  "this",
  "throw",
  "true",
  "try",
  "typeof",
  "var",
  "void",
  "while",
  "with",
  "as",
  "implements",
  "interface",
  "let",
  "package",
  "private",
  "protected",
  "public",
  "static",
  "yield",
  "await",
  "any",
  "boolean",
  "number",
  "string",
  "symbol",
  "undefined",
  "bigint",
  "object",
  "unknown",
  "never",
  "prf",
]);

export interface HooToTsCompileResult {
  readonly tsCode: string;
  readonly outPath: string;
}

export function getHooTsOutPath(hooFilePath: string): string {
  const abs = path.resolve(hooFilePath);
  const dir = path.dirname(abs);
  const stem = path.basename(abs, ".hoo");
  return path.join(dir, `${stem}_hoo.gen.mts`);
}

interface TsSharedFlags {
  needsErased: boolean;
  needsDeepEq: boolean;
  needsNatSub: boolean;
  needsNatDiv: boolean;
  needsNatMod: boolean;
  needsIntDiv: boolean;
  needsIntMod: boolean;
  needsTypeArgs: boolean;
  needsProofRuntime: boolean;
  needsProofImport: boolean;
}

interface TsScopeSlot {
  readonly kind: "runtime" | "erased";
  readonly tsExpr: string;
  readonly valType: Value;
}

interface TsEmitState extends TsSharedFlags {
  readonly globals: GlobalEnv;
  readonly enumDefs: ReadonlyMap<string, GlobalEnumDef>;
  readonly fnCallName: ReadonlyMap<string, string>;
  readonly usedScopeNames: Set<string>;
}

function makeFreshTsLocal(preferred: string, usedNames: Set<string>): string {
  let base = preferred.replace(/[^A-Za-z0-9_$]+/g, "_");
  if (!base || /^[0-9]/.test(base) || base === "_" || JS_RESERVED.has(base) || base.startsWith("_owl")) {
    base = `v_${base === "_" ? "arg" : base || "v"}`;
  }
  let candidate = base;
  let n = 1;
  while (usedNames.has(candidate) || JS_RESERVED.has(candidate)) {
    candidate = `${base}_${n}`;
    n += 1;
  }
  usedNames.add(candidate);
  return candidate;
}

function isErasedTsValue(val: Value, enumDefs: ReadonlyMap<string, GlobalEnumDef>): boolean {
  if (val.tag === "VSort" || val.tag === "VEqType" || val.tag === "VProof") {
    return true;
  }
  if (val.tag === "VEnumType") {
    const ed = enumDefs.get(val.enumId ?? val.enumName) ?? enumDefs.get(val.enumName);
    return Boolean(val.isProp || (ed && ed.sortLevel === 0));
  }
  return false;
}

function flattenAppSpineTs(term: CoreTerm): { head: CoreTerm; args: CoreTerm[] } {
  const args: CoreTerm[] = [];
  let cur: CoreTerm = term;
  while (cur.tag === "App") {
    args.push(cur.arg);
    cur = cur.fn;
  }
  args.reverse();
  return { head: cur, args };
}

function unwrapLamBodyTs(body: CoreTerm, paramCount: number): CoreTerm {
  let cur = body;
  for (let i = 0; i < paramCount; i++) {
    if (cur.tag === "Lam") {
      cur = cur.body;
    }
  }
  return cur;
}

function mentionsVarIndexTs(term: CoreTerm, varIdx: number): boolean {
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
      return mentionsVarIndexTs(term.domain, varIdx) || mentionsVarIndexTs(term.codomain, varIdx + 1);
    case "Lam":
      return mentionsVarIndexTs(term.domain, varIdx) || mentionsVarIndexTs(term.body, varIdx + 1);
    case "App":
      return mentionsVarIndexTs(term.fn, varIdx) || mentionsVarIndexTs(term.arg, varIdx);
    case "Let":
      return (
        mentionsVarIndexTs(term.ty, varIdx) ||
        mentionsVarIndexTs(term.val, varIdx) ||
        mentionsVarIndexTs(term.body, varIdx + 1)
      );
    case "If":
      return (
        mentionsVarIndexTs(term.cond, varIdx) ||
        mentionsVarIndexTs(term.thenBranch, varIdx) ||
        mentionsVarIndexTs(term.elseBranch, varIdx)
      );
    case "RecordType":
      return term.fields.some((f, j) => mentionsVarIndexTs(f.ty, varIdx + j));
    case "RecordLit":
      return term.fields.some((f) => !f.erased && mentionsVarIndexTs(f.val, varIdx));
    case "Field":
      return mentionsVarIndexTs(term.target, varIdx);
    case "EnumType":
      return term.typeArgs?.some((a) => mentionsVarIndexTs(a, varIdx)) ?? false;
    case "EnumVal":
      return term.fields.some((f) => !f.erased && mentionsVarIndexTs(f.val, varIdx));
    case "Match":
      return (
        mentionsVarIndexTs(term.scrutinee, varIdx) ||
        term.cases.some((c) => mentionsVarIndexTs(c.body, varIdx + c.bindings.length))
      );
    case "Unary":
      return mentionsVarIndexTs(term.expr, varIdx);
    case "Bin":
      return mentionsVarIndexTs(term.left, varIdx) || mentionsVarIndexTs(term.right, varIdx);
    case "EqType":
      return (
        mentionsVarIndexTs(term.ty, varIdx) ||
        mentionsVarIndexTs(term.left, varIdx) ||
        mentionsVarIndexTs(term.right, varIdx)
      );
  }
}

function resolveTsEnumDef(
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

function unwrapEnumTypeArgsTs(term: CoreTerm): ReadonlyArray<CoreTerm> | null {
  if (term.tag === "EnumType") {
    return term.typeArgs ?? [];
  }
  if (term.tag === "App") {
    const { head, args } = flattenAppSpineTs(term);
    if (head.tag === "Global") {
      return args;
    }
  }
  return null;
}

function extractMatchedVarPatternTs(
  pattern: CoreTerm,
  targetVarIndex: number,
): { readonly found: boolean; readonly offset: bigint } {
  if (pattern.tag === "Var" && pattern.index === targetVarIndex) {
    return { found: true, offset: 0n };
  }
  if (pattern.tag === "Bin" && pattern.op === "+" && pattern.domainKind === "Nat") {
    if (
      pattern.left.tag === "Var" &&
      pattern.left.index === targetVarIndex &&
      pattern.right.tag === "Lit" &&
      pattern.right.lit.tag === "Nat"
    ) {
      return { found: true, offset: pattern.right.lit.value };
    }
    if (
      pattern.right.tag === "Var" &&
      pattern.right.index === targetVarIndex &&
      pattern.left.tag === "Lit" &&
      pattern.left.lit.tag === "Nat"
    ) {
      return { found: true, offset: pattern.left.lit.value };
    }
  }
  return { found: false, offset: 0n };
}

function collectTransitiveTsDeps(
  term: CoreTerm | undefined,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  reachable: Set<string>,
  visitedBodies: Set<string>,
): void {
  if (!term) return;
  switch (term.tag) {
    case "Var":
    case "Sort":
    case "PrimType":
    case "Lit":
    case "Refl":
    case "Proof":
      return;
    case "Global": {
      const entry = globals.get(term.name);
      if (entry) {
        reachable.add(entry.name);
        if (entry.tag === "Fn" && !visitedBodies.has(entry.name)) {
          visitedBodies.add(entry.name);
          const fnG = entry.moduleGlobals ?? globals;
          for (const p of entry.params) {
            collectTransitiveTsDeps(p.ty, fnG, enumDefs, reachable, visitedBodies);
          }
          collectTransitiveTsDeps(entry.retType, fnG, enumDefs, reachable, visitedBodies);
          collectTransitiveTsDeps(entry.body, fnG, enumDefs, reachable, visitedBodies);
        }
      }
      return;
    }
    case "Pi":
      collectTransitiveTsDeps(term.domain, globals, enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(term.codomain, globals, enumDefs, reachable, visitedBodies);
      return;
    case "Lam":
      collectTransitiveTsDeps(term.domain, globals, enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(term.body, globals, enumDefs, reachable, visitedBodies);
      return;
    case "App":
      collectTransitiveTsDeps(term.fn, globals, enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(term.arg, globals, enumDefs, reachable, visitedBodies);
      return;
    case "Let":
      collectTransitiveTsDeps(term.ty, globals, enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(term.val, globals, enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(term.body, globals, enumDefs, reachable, visitedBodies);
      return;
    case "If":
      collectTransitiveTsDeps(term.cond, globals, enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(term.thenBranch, globals, enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(term.elseBranch, globals, enumDefs, reachable, visitedBodies);
      return;
    case "RecordType":
      for (const f of term.fields) {
        collectTransitiveTsDeps(f.ty, globals, enumDefs, reachable, visitedBodies);
      }
      return;
    case "RecordLit":
      for (const f of term.fields) {
        collectTransitiveTsDeps(f.val, globals, enumDefs, reachable, visitedBodies);
      }
      return;
    case "Field":
      collectTransitiveTsDeps(term.target, globals, enumDefs, reachable, visitedBodies);
      return;
    case "EnumType":
      for (const a of term.typeArgs ?? []) {
        collectTransitiveTsDeps(a, globals, enumDefs, reachable, visitedBodies);
      }
      return;
    case "EnumVal":
      for (const a of term.typeArgs ?? []) {
        collectTransitiveTsDeps(a, globals, enumDefs, reachable, visitedBodies);
      }
      for (const f of term.fields) {
        collectTransitiveTsDeps(f.val, globals, enumDefs, reachable, visitedBodies);
      }
      return;
    case "Match":
      collectTransitiveTsDeps(term.scrutinee, globals, enumDefs, reachable, visitedBodies);
      for (const a of term.typeArgs ?? []) {
        collectTransitiveTsDeps(a, globals, enumDefs, reachable, visitedBodies);
      }
      for (const c of term.cases) {
        collectTransitiveTsDeps(c.body, globals, enumDefs, reachable, visitedBodies);
      }
      return;
    case "Unary":
      collectTransitiveTsDeps(term.expr, globals, enumDefs, reachable, visitedBodies);
      return;
    case "Bin":
      collectTransitiveTsDeps(term.left, globals, enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(term.right, globals, enumDefs, reachable, visitedBodies);
      return;
    case "EqType":
      collectTransitiveTsDeps(term.ty, globals, enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(term.left, globals, enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(term.right, globals, enumDefs, reachable, visitedBodies);
      return;
  }
}

function isBoolTrueEqTypeTs(term: CoreTerm): CoreTerm | null {
  if (
    term.tag === "EqType" &&
    term.right.tag === "Lit" &&
    term.right.lit.tag === "Bool" &&
    term.right.lit.value === true
  ) {
    return term.left;
  }
  if (
    term.tag === "EqType" &&
    term.left.tag === "Lit" &&
    term.left.lit.tag === "Bool" &&
    term.left.lit.value === true
  ) {
    return term.right;
  }
  return null;
}

function isErasedFnReturnForTs(
  def: GlobalFnDef,
  fallbackGlobals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  const fnGlobals = def.moduleGlobals ?? fallbackGlobals;
  const env: Value[] = [];
  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    const domVal = evalCore(env, fnGlobals, p.ty);
    env.push(makeNeutralVar(i, p.name, domVal));
  }
  const retVal = evalCore(env, fnGlobals, def.retType);
  return retVal.tag === "VSort" || isErasedTsValue(retVal, enumDefs);
}

function isErasedArgCoreForTs(arg: CoreTerm): boolean {
  return (
    arg.tag === "Sort" ||
    arg.tag === "PrimType" ||
    arg.tag === "Pi" ||
    arg.tag === "RecordType" ||
    arg.tag === "EnumType" ||
    arg.tag === "EqType" ||
    arg.tag === "Refl" ||
    arg.tag === "Proof"
  );
}

function compileTsExpr(
  term: CoreTerm,
  env: ReadonlyArray<TsScopeSlot>,
  state: TsEmitState,
): string {
  const valEnv = env.map((s) => s.valType);

  switch (term.tag) {
    case "Var": {
      const idx = env.length - 1 - term.index;
      const slot = env[idx];
      if (!slot || slot.kind === "erased") {
        state.needsErased = true;
        return "_owlErased";
      }
      return slot.tsExpr;
    }

    case "Global": {
      const entry = state.globals.get(term.name);
      if (entry?.tag === "Fn") {
        if (isErasedFnReturnForTs(entry, state.globals, state.enumDefs)) {
          state.needsErased = true;
          return "_owlErased";
        }
        const callee = state.fnCallName.get(entry.name) ?? entry.name;
        if (entry.params.length === 0) {
          return `${callee}()`;
        }
        return callee;
      }
      state.needsErased = true;
      return "_owlErased";
    }

    case "Sort":
    case "PrimType":
    case "Pi":
    case "RecordType":
    case "EnumType":
    case "EqType":
    case "Refl":
      state.needsErased = true;
      return "_owlErased";

    case "Proof":
      if (term.kind === "Absurd") {
        return `(() => { throw new Error("unreachable absurd branch"); })()`;
      }
      state.needsErased = true;
      return "_owlErased";

    case "Lit":
      switch (term.lit.tag) {
        case "Nat":
        case "Int":
          return `${term.lit.value.toString()}n`;
        case "Bool":
          return term.lit.value ? "true" : "false";
        case "String":
          return JSON.stringify(term.lit.value);
        case "Unit":
          return "undefined";
      }

    case "Unary": {
      const inner = compileTsExpr(term.expr, env, state);
      return term.op === "!" ? `!(${inner})` : `-(${inner})`;
    }

    case "Bin": {
      if (term.op === "&&" || term.op === "||") {
        const l = compileTsExpr(term.left, env, state);
        const r = compileTsExpr(term.right, env, state);
        return `(${l} ${term.op} ${r})`;
      }
      const l = compileTsExpr(term.left, env, state);
      const r = compileTsExpr(term.right, env, state);
      switch (term.op) {
        case "+":
          return `(${l} + ${r})`;
        case "-":
          if (term.domainKind === "Nat") {
            state.needsNatSub = true;
            return `_owlNatSub(${l}, ${r})`;
          }
          return `(${l} - ${r})`;
        case "*":
          return `(${l} * ${r})`;
        case "/":
          if (term.domainKind === "Nat") {
            state.needsNatDiv = true;
            return `_owlNatDiv(${l}, ${r})`;
          }
          state.needsIntDiv = true;
          return `_owlIntDiv(${l}, ${r})`;
        case "%":
          if (term.domainKind === "Nat") {
            state.needsNatMod = true;
            return `_owlNatMod(${l}, ${r})`;
          }
          state.needsIntMod = true;
          return `_owlIntMod(${l}, ${r})`;
        case "<":
        case "<=":
        case ">":
        case ">=":
          return `(${l} ${term.op} ${r})`;
        case "==":
          state.needsDeepEq = true;
          return `_owlDeepEqual(${l}, ${r})`;
        case "!=":
          state.needsDeepEq = true;
          return `!_owlDeepEqual(${l}, ${r})`;
      }
    }

    case "Field": {
      const target = compileTsExpr(term.target, env, state);
      return `${target}.${term.field}`;
    }

    case "RecordLit": {
      const activeFields = term.fields.filter((f) => !f.erased);
      if (activeFields.length === 0) {
        return "{}";
      }
      const inits = activeFields.map((f) => `${f.name}: ${compileTsExpr(f.val, env, state)}`);
      return `({ ${inits.join(", ")} })`;
    }

    case "EnumVal": {
      const ed = resolveTsEnumDef(state.globals, state.enumDefs, term.enumName);
      if (ed && ed.sortLevel === 0) {
        state.needsErased = true;
        return "_owlErased";
      }
      const activeFields = term.fields.filter((f) => !f.erased);
      const props = [
        `tag: ${JSON.stringify(term.variant)} as const`,
        ...activeFields.map((f) => `${f.name}: ${compileTsExpr(f.val, env, state)}`),
      ];
      const objLiteral = `({ ${props.join(", ")} })`;
      if (ed && ed.indices.length > 0 && term.typeArgs && term.typeArgs.length > 0) {
        state.needsTypeArgs = true;
        const typeArgExprs = term.typeArgs.map((a) => compileTsExpr(a, env, state));
        return `_owlAttachTypeArgs(${objLiteral}, [${typeArgExprs.join(", ")}])`;
      }
      return objLiteral;
    }

    case "App": {
      const { head, args } = flattenAppSpineTs(term);
      if (head.tag === "Lam") {
        let cur: CoreTerm = head;
        const lamParams: Array<{ readonly name: string; readonly domain: CoreTerm }> = [];
        let validLam = true;
        while (lamParams.length < args.length) {
          if (cur.tag !== "Lam") {
            validLam = false;
            break;
          }
          lamParams.push({ name: cur.name, domain: cur.domain });
          cur = cur.body;
        }
        if (validLam && cur.tag === "EnumVal") {
          const ed = resolveTsEnumDef(state.globals, state.enumDefs, cur.enumName);
          if (ed && ed.sortLevel === 0) {
            state.needsErased = true;
            return "_owlErased";
          }
          if (!ed || ed.indices.length === 0) {
            const extEnv: TsScopeSlot[] = [...env];
            const domValEnv: Value[] = [...valEnv];
            for (let i = 0; i < args.length; i++) {
              const lp = lamParams[i]!;
              const argCore = args[i]!;
              const domVal = evalCore(domValEnv, state.globals, lp.domain);
              const nv = makeNeutralVar(env.length + i, lp.name, domVal);
              domValEnv.push(nv);
              if (
                domVal.tag === "VSort" ||
                domVal.tag === "VEqType" ||
                isErasedTsValue(domVal, state.enumDefs) ||
                isErasedArgCoreForTs(argCore)
              ) {
                extEnv.push({ kind: "erased", tsExpr: "_owlErased", valType: nv });
              } else {
                const argExpr = compileTsExpr(argCore, env, state);
                extEnv.push({ kind: "runtime", tsExpr: argExpr, valType: nv });
              }
            }
            return compileTsExpr(cur, extEnv, state);
          }
        }
      }
      if (head.tag === "Global") {
        const entry = state.globals.get(head.name);
        if (entry?.tag === "Law") {
          state.needsErased = true;
          return "_owlErased";
        }
        if (entry?.tag === "Fn") {
          if (isErasedFnReturnForTs(entry, state.globals, state.enumDefs)) {
            state.needsErased = true;
            return "_owlErased";
          }
          const fnGlobals = entry.moduleGlobals ?? state.globals;
          const classified = classifyFnParamsForTs(entry, fnGlobals, state.enumDefs);
          const calleeTsName = state.fnCallName.get(entry.name) ?? entry.name;
          const dataArgs: string[] = [];
          const pEnv: Value[] = [];
          const appliedCount = Math.min(entry.params.length, args.length);
          for (let i = 0; i < appliedCount; i++) {
            const p = entry.params[i]!;
            const argCore = args[i]!;
            const pTy = evalCore(pEnv, fnGlobals, p.ty);
            if (
              p.ty.tag === "Sort" ||
              p.isProp ||
              (p.implicit && !classified.promotedImplicits.has(i)) ||
              isErasedTsValue(pTy, state.enumDefs)
            ) {
              pEnv.push(makeNeutralVar(i, p.name, pTy));
            } else {
              dataArgs.push(compileTsExpr(argCore, env, state));
              pEnv.push(makeNeutralVar(i, p.name, pTy));
            }
          }
          if (args.length >= entry.params.length) {
            let callExpr = `${calleeTsName}(${dataArgs.join(", ")})`;
            for (let i = entry.params.length; i < args.length; i++) {
              const extraArg = args[i]!;
              if (!isErasedArgCoreForTs(extraArg)) {
                callExpr = `(${callExpr} as (...a: any[]) => any)(${compileTsExpr(extraArg, env, state)})`;
              }
            }
            return callExpr;
          }
          // Partial application: wrap remaining runtime parameters in curried arrows
          const remParams: string[] = [];
          for (let i = args.length; i < entry.params.length; i++) {
            const p = entry.params[i]!;
            const pTy = evalCore(pEnv, fnGlobals, p.ty);
            if (
              p.ty.tag === "Sort" ||
              p.isProp ||
              (p.implicit && !classified.promotedImplicits.has(i)) ||
              isErasedTsValue(pTy, state.enumDefs)
            ) {
              pEnv.push(makeNeutralVar(i, p.name, pTy));
            } else {
              const remName = makeFreshTsLocal(p.name, state.usedScopeNames);
              remParams.push(remName);
              dataArgs.push(remName);
              pEnv.push(makeNeutralVar(i, p.name, pTy));
            }
          }
          let bodyExpr = `${calleeTsName}(${dataArgs.join(", ")})`;
          for (let ri = remParams.length - 1; ri >= 0; ri--) {
            bodyExpr = `((${remParams[ri]}: any): any => ${bodyExpr})`;
          }
          return bodyExpr;
        }
      }
      let curExpr = compileTsExpr(head, env, state);
      let headPiVal: Value | null = null;
      if (head.tag === "Var") {
        const idx = env.length - 1 - head.index;
        const slot = env[idx];
        if (slot?.valType.tag === "VNeutral") {
          headPiVal = slot.valType.ty;
        } else if (slot) {
          headPiVal = slot.valType;
        }
      }
      for (const a of args) {
        let piDomainErased = false;
        if (headPiVal?.tag === "VPi") {
          const dom = headPiVal.domain;
          piDomainErased = dom.tag === "VSort" || dom.tag === "VEqType" || isErasedTsValue(dom, state.enumDefs);
          headPiVal = applyClosure(headPiVal.codomain, makeNeutralVar(env.length, headPiVal.name, dom));
        } else {
          headPiVal = null;
        }
        if (piDomainErased || isErasedArgCoreForTs(a)) {
          continue;
        }
        curExpr = `(${curExpr} as (...a: any[]) => any)(${compileTsExpr(a, env, state)})`;
      }
      return curExpr;
    }

    case "Lam": {
      const domVal = evalCore(valEnv, state.globals, term.domain);
      if (domVal.tag === "VSort" || domVal.tag === "VEqType" || isErasedTsValue(domVal, state.enumDefs)) {
        return compileTsExpr(
          term.body,
          [...env, { kind: "erased", tsExpr: "_owlErased", valType: makeNeutralVar(env.length, term.name, domVal) }],
          state,
        );
      }
      const pName = makeFreshTsLocal(term.name, state.usedScopeNames);
      const nextSlot: TsScopeSlot = {
        kind: "runtime",
        tsExpr: pName,
        valType: makeNeutralVar(env.length, term.name, domVal),
      };
      const bodyStr = compileTsExpr(term.body, [...env, nextSlot], state);
      return `((${pName}: any): any => ${bodyStr})`;
    }

    case "Let":
    case "If":
    case "Match": {
      const bodyLines = compileTsReturnLines(term, env, state, "  ");
      return `(() => {\n${bodyLines.join("\n")}\n})()`;
    }
  }
}

function compileTsReturnLines(
  term: CoreTerm,
  env: ReadonlyArray<TsScopeSlot>,
  state: TsEmitState,
  indent: string,
): string[] {
  const valEnv = env.map((s) => s.valType);

  switch (term.tag) {
    case "Let": {
      const tyVal = evalCore(valEnv, state.globals, term.ty);
      if (tyVal.tag === "VSort" || tyVal.tag === "VEqType" || isErasedTsValue(tyVal, state.enumDefs)) {
        return compileTsReturnLines(
          term.body,
          [...env, { kind: "erased", tsExpr: "_owlErased", valType: tyVal }],
          state,
          indent,
        );
      }
      const varName = makeFreshTsLocal(term.name, state.usedScopeNames);
      const rhsExpr = compileTsExpr(term.val, env, state);
      const nextSlot: TsScopeSlot = {
        kind: "runtime",
        tsExpr: varName,
        valType: makeNeutralVar(env.length, term.name, tyVal),
      };
      return [
        `${indent}const ${varName} = ${rhsExpr};`,
        ...compileTsReturnLines(term.body, [...env, nextSlot], state, indent),
      ];
    }

    case "If": {
      const condExpr = compileTsExpr(term.cond, env, state);
      const thenLines = compileTsReturnLines(term.thenBranch, env, state, `${indent}  `);
      const elseLines = compileTsReturnLines(term.elseBranch, env, state, `${indent}  `);
      return [
        `${indent}if (${condExpr}) {`,
        ...thenLines,
        `${indent}}`,
        ...elseLines.map((l) => (l.startsWith(`${indent}  `) ? indent + l.slice(indent.length + 2) : l)),
      ];
    }

    case "Match": {
      if (term.enumName === "Nat") {
        const scrutVar = makeFreshTsLocal("nScrut", state.usedScopeNames);
        const scrutExpr = compileTsExpr(term.scrutinee, env, state);
        const zeroCase = term.cases.find((c) => c.variant === "Zero");
        const succCase = term.cases.find((c) => c.variant === "Succ");
        const lines: string[] = [`${indent}const ${scrutVar} = ${scrutExpr};`];
        if (zeroCase) {
          lines.push(`${indent}if (${scrutVar} === 0n) {`);
          lines.push(...compileTsReturnLines(zeroCase.body, env, state, `${indent}  `));
          lines.push(`${indent}}`);
        }
        if (succCase) {
          const predBindRaw = succCase.bindings[0] ?? "k";
          const predVar = makeFreshTsLocal(predBindRaw, state.usedScopeNames);
          const succSlot: TsScopeSlot = {
            kind: "runtime",
            tsExpr: predVar,
            valType: makeNeutralVar(env.length, predBindRaw, { tag: "VPrimType", kind: "Nat" }),
          };
          lines.push(`${indent}const ${predVar} = ${scrutVar} - 1n;`);
          lines.push(...compileTsReturnLines(succCase.body, [...env, succSlot], state, indent));
        } else {
          lines.push(`${indent}throw new Error("unmatched Nat Succ case");`);
        }
        return lines;
      }

      const ed = resolveTsEnumDef(state.globals, state.enumDefs, term.enumName, term.enumId);
      if (ed && ed.sortLevel === 0) {
        const firstCase = term.cases[0];
        if (firstCase) {
          return compileTsReturnLines(firstCase.body, env, state, indent);
        }
      }

      const scrutVar = makeFreshTsLocal("sv", state.usedScopeNames);
      const scrutExpr = compileTsExpr(term.scrutinee, env, state);
      const rawTypeArgs = term.typeArgs ?? [];
      const lines: string[] = [
        `${indent}const ${scrutVar} = ${scrutExpr} as any;`,
        `${indent}switch (${scrutVar}.tag) {`,
      ];

      for (const c of term.cases) {
        const variantDef = ed?.variants.find((vr) => vr.name === c.variant);
        const taVals = rawTypeArgs.map((a) => evalCore(valEnv, state.globals, a));
        const fEnv = ed ? taVals.slice(0, ed.params.length) : [];
        const caseSlots: TsScopeSlot[] = [];
        const bindingsPrelude: string[] = [];

        if (variantDef) {
          for (let fi = 0; fi < variantDef.fields.length; fi++) {
            const f = variantDef.fields[fi]!;
            const fVal = evalCore(fEnv, state.globals, f.ty);
            const isPropOrSort = f.isProp || fVal.tag === "VEqType" || fVal.tag === "VSort";
            let recovered: { readonly explicitField: string; readonly argIndex: number; readonly offset: bigint } | null = null;
            if (f.implicit && !isPropOrSort) {
              for (let fj = fi + 1; fj < variantDef.fields.length; fj++) {
                const ef = variantDef.fields[fj]!;
                if (ef.implicit || ef.isProp) continue;
                const eArgs = unwrapEnumTypeArgsTs(ef.ty);
                if (!eArgs) continue;
                const targetIdx = fj - fi - 1;
                for (let ai = 0; ai < eArgs.length; ai++) {
                  const m = extractMatchedVarPatternTs(eArgs[ai]!, targetIdx);
                  if (m.found) {
                    recovered = { explicitField: ef.name, argIndex: ai, offset: m.offset };
                    break;
                  }
                }
                if (recovered) break;
              }
            }

            if (isPropOrSort || (f.implicit && !recovered)) {
              const erasedSlot: TsScopeSlot = {
                kind: "erased",
                tsExpr: "_owlErased",
                valType: makeNeutralVar(env.length + fi, f.name, fVal),
              };
              caseSlots.push(erasedSlot);
              fEnv.push(erasedSlot.valType);
            } else if (recovered) {
              state.needsTypeArgs = true;
              const bindName = c.bindings[fi] ?? f.name;
              const localVar = makeFreshTsLocal(bindName, state.usedScopeNames);
              const rawVal = `((_owlGetTypeArgs(${scrutVar}.${recovered.explicitField})?.[${recovered.argIndex}] ?? 0n) as bigint)`;
              const expr = recovered.offset > 0n ? `(${rawVal} - ${recovered.offset}n)` : rawVal;
              bindingsPrelude.push(`${indent}    const ${localVar} = ${expr};`);
              const runtimeSlot: TsScopeSlot = {
                kind: "runtime",
                tsExpr: localVar,
                valType: makeNeutralVar(env.length + fi, bindName, fVal),
              };
              caseSlots.push(runtimeSlot);
              fEnv.push(runtimeSlot.valType);
            } else {
              const bindName = c.bindings[fi] ?? f.name;
              const localVar = makeFreshTsLocal(bindName, state.usedScopeNames);
              bindingsPrelude.push(`${indent}    const ${localVar} = ${scrutVar}.${f.name};`);
              const runtimeSlot: TsScopeSlot = {
                kind: "runtime",
                tsExpr: localVar,
                valType: makeNeutralVar(env.length + fi, bindName, fVal),
              };
              caseSlots.push(runtimeSlot);
              fEnv.push(runtimeSlot.valType);
            }
          }
        } else {
          for (let bi = 0; bi < c.bindings.length; bi++) {
            caseSlots.push({
              kind: "erased",
              tsExpr: "_owlErased",
              valType: makeNeutralVar(env.length + bi, c.bindings[bi]!, { tag: "VSort", level: 1 }),
            });
          }
        }

        lines.push(`${indent}  case ${JSON.stringify(c.variant)}: {`);
        lines.push(...bindingsPrelude);
        lines.push(...compileTsReturnLines(c.body, [...env, ...caseSlots], state, `${indent}    `));
        lines.push(`${indent}  }`);
      }

      lines.push(`${indent}  default:`);
      lines.push(`${indent}    throw new Error(\`Runtime error: unmatched enum variant '\${String(${scrutVar}.tag)}'\`);`);
      lines.push(`${indent}}`);
      return lines;
    }

    case "Proof":
      if (term.kind === "Absurd") {
        return [`${indent}throw new Error("unreachable absurd branch");`];
      }
      state.needsErased = true;
      return [`${indent}return _owlErased;`];

    default: {
      const expr = compileTsExpr(term, env, state);
      return [`${indent}return ${expr};`];
    }
  }
}

interface TsFnParamClassification {
  readonly explicitDataIndices: ReadonlyArray<number>;
  readonly recoveredImplicits: ReadonlyMap<
    number,
    { readonly sourceParamIdx: number; readonly argIndex: number; readonly offset: bigint }
  >;
  readonly promotedImplicits: ReadonlySet<number>;
}

function classifyFnParamsForTs(
  def: GlobalFnDef,
  fnGlobals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): TsFnParamClassification {
  const innerBody = unwrapLamBodyTs(def.body, def.params.length);
  const explicitDataIndices: number[] = [];
  const env: Value[] = [];
  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    const domVal = evalCore(env, fnGlobals, p.ty);
    if (p.ty.tag !== "Sort" && !p.isProp && !p.implicit && !isErasedTsValue(domVal, enumDefs)) {
      explicitDataIndices.push(i);
    }
    env.push(makeNeutralVar(i, p.name, domVal));
  }

  const recoveredImplicits = new Map<
    number,
    { readonly sourceParamIdx: number; readonly argIndex: number; readonly offset: bigint }
  >();
  const promotedImplicits = new Set<number>();

  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    if (!p.implicit || p.ty.tag === "Sort" || p.isProp) continue;
    const bodyVarIdx = def.params.length - 1 - i;
    const usedInBody = mentionsVarIndexTs(innerBody, bodyVarIdx);
    const usedInProp = def.params.some(
      (other, j) => j > i && other.isProp && mentionsVarIndexTs(other.ty, j - 1 - i),
    );
    if (!usedInBody && !usedInProp) continue;

    for (const pPos of explicitDataIndices) {
      if (pPos <= i) continue;
      const dp = def.params[pPos]!;
      const eArgs = unwrapEnumTypeArgsTs(dp.ty);
      if (!eArgs) continue;
      const targetIdx = pPos - 1 - i;
      for (let ai = 0; ai < eArgs.length; ai++) {
        const m = extractMatchedVarPatternTs(eArgs[ai]!, targetIdx);
        if (m.found) {
          recoveredImplicits.set(i, { sourceParamIdx: pPos, argIndex: ai, offset: m.offset });
          break;
        }
      }
      if (recoveredImplicits.has(i)) break;
    }

    if (!recoveredImplicits.has(i)) {
      promotedImplicits.add(i);
    }
  }

  return { explicitDataIndices, recoveredImplicits, promotedImplicits };
}

function lowerPropToTsBool(
  propTerm: CoreTerm,
  slots: ReadonlyArray<TsScopeSlot>,
  state: TsEmitState,
): string | null {
  try {
    const unwrapped = isBoolTrueEqTypeTs(propTerm);
    if (unwrapped) {
      return compileTsExpr(unwrapped, slots, state);
    }
    if (propTerm.tag === "EqType") {
      const tyVal = evalCore(
        slots.map((s) => s.valType),
        state.globals,
        propTerm.ty,
      );
      if (tyVal.tag === "VSort" || tyVal.tag === "VEqType") {
        return null;
      }
      state.needsDeepEq = true;
      const l = compileTsExpr(propTerm.left, slots, state);
      const r = compileTsExpr(propTerm.right, slots, state);
      return `_owlDeepEqual(${l}, ${r})`;
    }
    const propTy = evalCore(
      slots.map((s) => s.valType),
      state.globals,
      propTerm,
    );
    if (propTy.tag === "VPrimType" && propTy.kind === "Bool") {
      return compileTsExpr(propTerm, slots, state);
    }
    return null;
  } catch {
    return null;
  }
}

export function generateHooTs(meta: OwlModuleMeta, hooFilePath: string): string {
  const { checked } = meta;
  const indexImport = findOwlTypesImport(hooFilePath);
  const { exportedSet, namedEnumTypes, helperEnums } = collectModuleEnumTypes(checked);
  const namedAliasIdents = new Map<string, string>();
  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (entry?.tag === "TypeAlias") {
      namedAliasIdents.set(name, name);
      if (entry.declId !== undefined) namedAliasIdents.set(entry.declId, name);
    }
  }
  const forbiddenTpNames = new Set<string>([
    ...checked.declOrder,
    "$Types",
    "$types",
    "__owlMeta",
    "_default",
  ]);

  const reachable = new Set<string>();
  const visitedBodies = new Set<string>();
  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (!entry || entry.tag === "Law") continue;
    reachable.add(entry.name);
    if (entry.tag === "Fn") {
      const fnG = entry.moduleGlobals ?? checked.globals;
      for (const p of entry.params) {
        collectTransitiveTsDeps(p.ty, fnG, checked.enumDefs, reachable, visitedBodies);
      }
      collectTransitiveTsDeps(entry.retType, fnG, checked.enumDefs, reachable, visitedBodies);
      collectTransitiveTsDeps(entry.body, fnG, checked.enumDefs, reachable, visitedBodies);
    }
  }

  const importedFns: GlobalFnDef[] = [];
  const fnCallName = new Map<string, string>();
  const usedInternalNames = new Set<string>(checked.declOrder);

  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (entry?.tag === "Fn") {
      const hasProps = entry.params.some((p) => p.isProp);
      fnCallName.set(entry.name, hasProps ? `_owl_${name}` : name);
    }
  }

  for (const canon of reachable) {
    if (exportedSet.has(canon)) continue;
    const entry = checked.globals.get(canon);
    if (entry?.tag === "Fn") {
      const base = `_owl_imp_${entry.name.replace(/[^A-Za-z0-9_]+/g, "_")}`;
      let unique = base;
      let i = 1;
      while (usedInternalNames.has(unique)) {
        unique = `${base}_${i}`;
        i += 1;
      }
      usedInternalNames.add(unique);
      fnCallName.set(entry.name, unique);
      importedFns.push(entry);
    }
  }

  const flags: TsSharedFlags = {
    needsErased: false,
    needsDeepEq: false,
    needsNatSub: false,
    needsNatDiv: false,
    needsNatMod: false,
    needsIntDiv: false,
    needsIntMod: false,
    needsTypeArgs: false,
    needsProofRuntime: false,
    needsProofImport: false,
  };

  const declChunks: string[] = [];
  const typeEntries: string[] = [];
  const valueExportNames: string[] = [];

  for (const { tsName, def } of helperEnums) {
    const rendered = renderEnumTypeAliasDef(
      tsName,
      def,
      namedAliasIdents,
      namedEnumTypes,
      forbiddenTpNames,
      checked.globals,
      checked.enumDefs,
    );
    declChunks.push(rendered.unionDef, "");
  }

  const emitFunction = (
    fnDef: GlobalFnDef,
    exportName: string | null,
  ): void => {
    const fnGlobals = fnDef.moduleGlobals ?? checked.globals;
    const classified = classifyFnParamsForTs(fnDef, fnGlobals, checked.enumDefs);
    const usedScopeNames = new Set<string>(usedInternalNames);
    const env: Value[] = [];
    const localTypeNames = new Map<number, string>();
    const typeParams: string[] = [];
    const paramSlots: TsScopeSlot[] = [];
    const dataParams: Array<{
      readonly origName: string;
      readonly tsParam: string;
      readonly tsTy: string;
    }> = [];
    const propParams: Array<{ readonly index: number; readonly ty: CoreTerm }> = [];
    const paramIndexToTsName = new Map<number, string>();
    const recoveredImplicits: Array<{
      readonly tsLocal: string;
      readonly sourceParamIdx: number;
      readonly argIndex: number;
      readonly offset: bigint;
    }> = [];

    for (let i = 0; i < fnDef.params.length; i++) {
      const p = fnDef.params[i]!;
      const domVal = evalCore(env, fnGlobals, p.ty);
      if (p.ty.tag === "Sort") {
        const tpName = `T${typeParams.length}`;
        typeParams.push(tpName);
        localTypeNames.set(i, tpName);
        const nv = makeNeutralVar(i, tpName, domVal);
        env.push(nv);
        paramSlots.push({ kind: "erased", tsExpr: "_owlErased", valType: nv });
      } else if (p.isProp) {
        propParams.push({ index: i, ty: p.ty });
        const nv = makeNeutralVar(i, p.name, domVal);
        env.push(nv);
        paramSlots.push({ kind: "erased", tsExpr: "_owlErased", valType: nv });
      } else if (p.implicit && classified.recoveredImplicits.has(i)) {
        const rec = classified.recoveredImplicits.get(i)!;
        const tsLocal = makeFreshTsLocal(p.name, usedScopeNames);
        const nv = makeNeutralVar(i, p.name, domVal);
        env.push(nv);
        paramSlots.push({ kind: "runtime", tsExpr: tsLocal, valType: nv });
        recoveredImplicits.push({
          tsLocal,
          sourceParamIdx: rec.sourceParamIdx,
          argIndex: rec.argIndex,
          offset: rec.offset,
        });
      } else if ((p.implicit && !classified.promotedImplicits.has(i)) || isErasedTsValue(domVal, checked.enumDefs)) {
        const nv = makeNeutralVar(i, p.name, domVal);
        env.push(nv);
        paramSlots.push({ kind: "erased", tsExpr: "_owlErased", valType: nv });
      } else {
        const tsParam = makeFreshTsLocal(p.name, usedScopeNames);
        const tsTy = exportName
          ? renderCoreType(p.ty, env, localTypeNames, namedAliasIdents, namedEnumTypes, fnGlobals, checked.enumDefs)
          : "any";
        const nv = makeNeutralVar(i, p.name, domVal);
        env.push(nv);
        paramSlots.push({ kind: "runtime", tsExpr: tsParam, valType: nv });
        paramIndexToTsName.set(i, tsParam);
        dataParams.push({ origName: p.name, tsParam, tsTy });
      }
    }

    const retVal = evalCore(env, fnGlobals, fnDef.retType);
    if (retVal.tag === "VSort" || isErasedTsValue(retVal, checked.enumDefs)) {
      if (exportName) {
        flags.needsErased = true;
        declChunks.push(`export const ${exportName}: unknown = _owlErased;`, "");
      } else {
        const internalName = fnCallName.get(fnDef.name) ?? fnDef.name;
        flags.needsErased = true;
        declChunks.push(`function ${internalName}(..._args: unknown[]): unknown { return _owlErased; }`, "");
      }
      return;
    }

    const retTs = exportName
      ? renderCoreType(fnDef.retType, env, localTypeNames, namedAliasIdents, namedEnumTypes, fnGlobals, checked.enumDefs)
      : "any";
    const tpClause = typeParams.length > 0 ? `<${typeParams.join(", ")}>` : "";
    const arrowTpClause = typeParams.length > 0 ? `<${typeParams.join(", ")},>` : "";

    const fnState: TsEmitState = {
      ...flags,
      globals: fnGlobals,
      enumDefs: checked.enumDefs,
      fnCallName,
      usedScopeNames,
    };

    const recoveredLines: string[] = [];
    for (const ri of recoveredImplicits) {
      fnState.needsTypeArgs = true;
      const srcName = paramIndexToTsName.get(ri.sourceParamIdx)!;
      const rawVal = `((_owlGetTypeArgs(${srcName})?.[${ri.argIndex}] ?? 0n) as bigint)`;
      const expr = ri.offset > 0n ? `(${rawVal} - ${ri.offset}n)` : rawVal;
      recoveredLines.push(`  const ${ri.tsLocal} = ${expr};`);
    }

    const innerBody = unwrapLamBodyTs(fnDef.body, fnDef.params.length);
    const bodyLines = compileTsReturnLines(innerBody, paramSlots, fnState, "  ");
    const argSig = dataParams.map((d) => `${d.tsParam}: ${d.tsTy}`).join(", ");
    const implName =
      exportName === null
        ? (fnCallName.get(fnDef.name) ?? fnDef.name)
        : propParams.length > 0
          ? `_owl_${exportName}`
          : exportName;
    const exportKw = exportName !== null && propParams.length === 0 ? "export " : "";

    declChunks.push(`${exportKw}function ${implName}${tpClause}(${argSig}): ${retTs} {`);
    declChunks.push(...recoveredLines, ...bodyLines);
    declChunks.push("}");

    if (exportName !== null && propParams.length > 0) {
      flags.needsProofRuntime = true;
      flags.needsProofImport = true;
      const boolChecks: string[] = [];
      let allDecidable = true;
      for (const pp of propParams) {
        const lowered = lowerPropToTsBool(pp.ty, paramSlots.slice(0, pp.index), fnState);
        if (!lowered) {
          allDecidable = false;
          break;
        }
        boolChecks.push(lowered);
      }

      const proofType = `OwlProof<${JSON.stringify(exportName)}>`;
      const callArgsSig = [...dataParams.map((d) => `${d.tsParam}: ${d.tsTy}`), `prf: ${proofType}`].join(", ");
      const checkArgsSig = dataParams.map((d) => `${d.tsParam}: ${d.tsTy}`).join(", ");
      const keyName = `_owlKey_${exportName}`;

      declChunks.push(`const ${keyName} = Symbol(${JSON.stringify(exportName)});`);
      declChunks.push(`export const ${exportName}: (`);
      declChunks.push(`  (${tpClause}(${callArgsSig}) => ${retTs}) & {`);
      declChunks.push(`    readonly check: ${tpClause}(${checkArgsSig}) => ${proofType} | null;`);
      declChunks.push(`    readonly try: ${tpClause}(${checkArgsSig}) => ${retTs} | null;`);
      declChunks.push(`  }`);
      declChunks.push(`) = (() => {`);

      if (allDecidable) {
        const checkBodyLines = [...recoveredLines.map((l) => `  ${l}`)];
        const condExpr = boolChecks.length > 0 ? boolChecks.join(" && ") : "true";
        declChunks.push(`  const _check = ${arrowTpClause}(${argSig}): ${proofType} | null => {`);
        declChunks.push(...checkBodyLines);
        if (boolChecks.length > 0) {
          declChunks.push(`    if (!(${condExpr})) return null;`);
        }
        declChunks.push(`    return _owlMintProof(${keyName}, [${dataParams.map((d) => d.tsParam).join(", ")}]) as ${proofType};`);
        declChunks.push(`  };`);
        declChunks.push(`  const _main = ${arrowTpClause}(${argSig ? `${argSig}, ` : ""}prf: ${proofType}): ${retTs} => {`);
        declChunks.push(...checkBodyLines);
        const tokenBad = `!_owlIsValidProof(prf, ${keyName}, [${dataParams.map((d) => d.tsParam).join(", ")}])`;
        const predBad = boolChecks.length > 0 ? ` || !(${condExpr})` : "";
        declChunks.push(`    if (${tokenBad}${predBad}) {`);
        declChunks.push(
          `      throw new Error(${JSON.stringify(`[Owl Runtime Guard] Invalid or missing proof token for '${exportName}'. Call '${exportName}.check(...)' or '${exportName}.try(...)' first.`)});`,
        );
        declChunks.push(`    }`);
        declChunks.push(`    return ${implName}${tpClause}(${dataParams.map((d) => d.tsParam).join(", ")});`);
        declChunks.push(`  };`);
      } else {
        declChunks.push(`  const _check = ${arrowTpClause}(${argSig}): ${proofType} | null => {`);
        declChunks.push(
          `    throw new Error(${JSON.stringify(`Runtime proof check is not decidable for '${exportName}'`)});`,
        );
        declChunks.push(`  };`);
        declChunks.push(`  const _main = ${arrowTpClause}(${argSig ? `${argSig}, ` : ""}prf: ${proofType}): ${retTs} => {`);
        declChunks.push(
          `    if (!_owlIsValidProof(prf, ${keyName}, [${dataParams.map((d) => d.tsParam).join(", ")}])) {`,
        );
        declChunks.push(
          `      throw new Error(${JSON.stringify(`[Owl Runtime Guard] Invalid or missing proof token for '${exportName}'.`)});`,
        );
        declChunks.push(`    }`);
        declChunks.push(`    return ${implName}${tpClause}(${dataParams.map((d) => d.tsParam).join(", ")});`);
        declChunks.push(`  };`);
      }
      declChunks.push(`  const _try = ${arrowTpClause}(${argSig}): ${retTs} | null => {`);
      declChunks.push(`    const prf = _check${tpClause}(${dataParams.map((d) => d.tsParam).join(", ")});`);
      declChunks.push(
        `    return prf === null ? null : _main${tpClause}(${dataParams.length > 0 ? `${dataParams.map((d) => d.tsParam).join(", ")}, ` : ""}prf);`,
      );
      declChunks.push(`  };`);
      declChunks.push(`  return Object.assign(_main, { check: _check, try: _try });`);
      declChunks.push(`})();`);
    }

    declChunks.push("");
    Object.assign(flags, {
      needsErased: flags.needsErased || fnState.needsErased,
      needsDeepEq: flags.needsDeepEq || fnState.needsDeepEq,
      needsNatSub: flags.needsNatSub || fnState.needsNatSub,
      needsNatDiv: flags.needsNatDiv || fnState.needsNatDiv,
      needsNatMod: flags.needsNatMod || fnState.needsNatMod,
      needsIntDiv: flags.needsIntDiv || fnState.needsIntDiv,
      needsIntMod: flags.needsIntMod || fnState.needsIntMod,
      needsTypeArgs: flags.needsTypeArgs || fnState.needsTypeArgs,
      needsProofRuntime: flags.needsProofRuntime || fnState.needsProofRuntime,
      needsProofImport: flags.needsProofImport || fnState.needsProofImport,
    });
  };

  for (const impFn of importedFns) {
    emitFunction(impFn, null);
  }

  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (!entry) continue;

    if (entry.tag === "TypeAlias") {
      typeEntries.push(name);
      const rendered = renderValueType(entry.value, new Map(), namedEnumTypes, namedAliasIdents, checked.globals, checked.enumDefs, 0);
      declChunks.push(`export type ${name} = ${rendered};`, "");
    } else if (entry.tag === "Enum") {
      const renderedEnum = renderEnumTypeAliasDef(name, entry, namedAliasIdents, namedEnumTypes, forbiddenTpNames, checked.globals, checked.enumDefs);
      const { enumEnv, enumLocalTypeNames, enumTpNames, unionDef } = renderedEnum;
      if (enumTpNames.length === 0) {
        typeEntries.push(name);
      }
      valueExportNames.push(name);
      declChunks.push(`export ${unionDef}`);

      if (entry.sortLevel === 0) {
        flags.needsErased = true;
        const propTypes: string[] = [];
        const propImpls: string[] = [];
        for (const v of entry.variants) {
          propTypes.push(`  readonly ${v.name}: unknown;`);
          propImpls.push(`  ${v.name}: _owlErased,`);
        }
        declChunks.push(`export const ${name}: {\n${propTypes.join("\n")}\n} = {\n${propImpls.join("\n")}\n};`, "");
        continue;
      }

      const ctorTypes: string[] = [];
      const ctorImpls: string[] = [];
      for (const v of entry.variants) {
        const curEnv = [...enumEnv];
        const renderedFields: Array<{ readonly name: string; readonly tsTy: string; readonly isPropOrSort: boolean }> = [];
        for (let fi = 0; fi < v.fields.length; fi++) {
          const f = v.fields[fi]!;
          const fVal = evalCore(curEnv, checked.globals, f.ty);
          if (!f.implicit && !f.isProp && fVal.tag !== "VEqType") {
            renderedFields.push({
              name: f.name,
              tsTy: renderCoreType(f.ty, curEnv, enumLocalTypeNames, namedAliasIdents, namedEnumTypes, checked.globals, checked.enumDefs),
              isPropOrSort: false,
            });
          }
          curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
        }

        const attachVariantIndices = (objExpr: string): string => {
          if (entry.indices.length === 0 || !v.returnIndices || v.returnIndices.length === 0) {
            return `(${objExpr})`;
          }
          flags.needsTypeArgs = true;
          const ctorSlots: TsScopeSlot[] = [];
          for (let pi = 0; pi < entry.params.length; pi++) {
            ctorSlots.push({ kind: "erased", tsExpr: "undefined", valType: enumEnv[pi]! });
          }
          for (let fi = 0; fi < v.fields.length; fi++) {
            const f = v.fields[fi]!;
            if (!f.implicit && !f.isProp) {
              ctorSlots.push({ kind: "runtime", tsExpr: f.name, valType: { tag: "VSort", level: 1 } });
            } else if (f.implicit && f.ty.tag !== "Sort" && !f.isProp) {
              let recoveredExpr = "undefined";
              for (let fj = fi + 1; fj < v.fields.length; fj++) {
                const ef = v.fields[fj]!;
                if (ef.implicit || ef.isProp) continue;
                const eArgs = unwrapEnumTypeArgsTs(ef.ty);
                if (!eArgs) continue;
                const targetIdx = fj - fi - 1;
                for (let ai = 0; ai < eArgs.length; ai++) {
                  const m = extractMatchedVarPatternTs(eArgs[ai]!, targetIdx);
                  if (m.found) {
                    const rawVal = `((_owlGetTypeArgs(${ef.name})?.[${ai}] ?? 0n) as bigint)`;
                    recoveredExpr = m.offset > 0n ? `(${rawVal} - ${m.offset}n)` : rawVal;
                    break;
                  }
                }
                if (recoveredExpr !== "undefined") break;
              }
              ctorSlots.push({ kind: "runtime", tsExpr: recoveredExpr, valType: { tag: "VSort", level: 1 } });
            } else {
              ctorSlots.push({ kind: "erased", tsExpr: "undefined", valType: { tag: "VSort", level: 1 } });
            }
          }
          const idxState: TsEmitState = {
            ...flags,
            globals: checked.globals,
            enumDefs: checked.enumDefs,
            fnCallName,
            usedScopeNames: new Set(usedInternalNames),
          };
          const envPrefix = new Array<string>(entry.params.length).fill("undefined");
          const idxExprs = v.returnIndices.map((ic) => compileTsExpr(ic, ctorSlots, idxState));
          Object.assign(flags, {
            needsErased: flags.needsErased || idxState.needsErased,
            needsDeepEq: flags.needsDeepEq || idxState.needsDeepEq,
            needsNatSub: flags.needsNatSub || idxState.needsNatSub,
            needsNatDiv: flags.needsNatDiv || idxState.needsNatDiv,
            needsNatMod: flags.needsNatMod || idxState.needsNatMod,
            needsIntDiv: flags.needsIntDiv || idxState.needsIntDiv,
            needsIntMod: flags.needsIntMod || idxState.needsIntMod,
            needsTypeArgs: flags.needsTypeArgs || idxState.needsTypeArgs,
          });
          return `_owlAttachTypeArgs(${objExpr}, [${[...envPrefix, ...idxExprs].join(", ")}])`;
        };

        if (renderedFields.length === 0) {
          ctorTypes.push(`  readonly ${v.name}: { readonly tag: ${JSON.stringify(v.name)} };`);
          const zeroExpr = attachVariantIndices(`{ tag: ${JSON.stringify(v.name)} as const }`);
          ctorImpls.push(`  ${v.name}: ${zeroExpr},`);
        } else {
          const usedTps = enumTpNames.filter((tp) =>
            renderedFields.some((rf) => new RegExp(`\\b${tp}\\b`).test(rf.tsTy)),
          );
          const ctorTp = usedTps.length > 0 ? `<${usedTps.join(", ")}>` : "";
          const ctorArrowTp = usedTps.length > 0 ? `<${usedTps.join(", ")},>` : "";
          const argsStr = renderedFields.map((rf) => `${rf.name}: ${rf.tsTy}`).join(", ");
          const retStruct = `{ readonly tag: ${JSON.stringify(v.name)}; ${renderedFields.map((rf) => `readonly ${rf.name}: ${rf.tsTy}`).join("; ")} }`;
          ctorTypes.push(`  readonly ${v.name}: ${ctorTp}(${argsStr}) => ${retStruct};`);
          const objExpr = `{ tag: ${JSON.stringify(v.name)} as const, ${renderedFields.map((rf) => rf.name).join(", ")} }`;
          const wrappedExpr = attachVariantIndices(objExpr);
          ctorImpls.push(`  ${v.name}: ${ctorArrowTp}(${argsStr}): ${retStruct} => ${wrappedExpr},`);
        }
      }
      declChunks.push(`export const ${name}: {\n${ctorTypes.join("\n")}\n} = {\n${ctorImpls.join("\n")}\n};`, "");
    } else if (entry.tag === "Fn") {
      valueExportNames.push(name);
      emitFunction(entry, name);
    }
  }

  const headerLines: string[] = [
    "// Auto-generated by Owl (.hoo -> *_hoo.gen.mts). DO NOT EDIT.",
  ];
  if (flags.needsProofImport) {
    headerLines.push(`import type { OwlProof } from ${JSON.stringify(indexImport)};`);
  }
  headerLines.push("");

  const helpers: string[] = [];
  if (flags.needsErased) {
    helpers.push(`const _owlErased: (..._args: unknown[]) => unknown = () => _owlErased;`);
  }
  if (flags.needsNatSub) {
    helpers.push(`function _owlNatSub(a: bigint, b: bigint): bigint { return a >= b ? a - b : 0n; }`);
  }
  if (flags.needsNatDiv) {
    helpers.push(`function _owlNatDiv(a: bigint, b: bigint): bigint { return b === 0n ? 0n : a / b; }`);
  }
  if (flags.needsNatMod) {
    helpers.push(`function _owlNatMod(a: bigint, b: bigint): bigint { return b === 0n ? a : a % b; }`);
  }
  if (flags.needsIntMod || flags.needsIntDiv) {
    helpers.push(
      `function _owlIntMod(a: bigint, b: bigint): bigint {`,
      `  if (b === 0n) return a;`,
      `  const r = a % b;`,
      `  return r < 0n ? r + (b < 0n ? -b : b) : r;`,
      `}`,
    );
  }
  if (flags.needsIntDiv) {
    helpers.push(
      `function _owlIntDiv(a: bigint, b: bigint): bigint {`,
      `  return b === 0n ? 0n : (a - _owlIntMod(a, b)) / b;`,
      `}`,
    );
  }
  if (flags.needsTypeArgs) {
    helpers.push(
      `const _owlTypeArgsSym = Symbol("owl.typeArgs");`,
      `function _owlAttachTypeArgs<T extends Record<string, unknown>>(obj: T, args: ReadonlyArray<unknown>): T {`,
      `  Object.defineProperty(obj, _owlTypeArgsSym, { value: [...args], enumerable: false });`,
      `  return obj;`,
      `}`,
      `function _owlGetTypeArgs(val: unknown): ReadonlyArray<unknown> | undefined {`,
      `  if (typeof val !== "object" || val === null) return undefined;`,
      `  return (val as Record<PropertyKey, unknown>)[_owlTypeArgsSym] as ReadonlyArray<unknown> | undefined;`,
      `}`,
    );
  }
  if (flags.needsDeepEq || flags.needsProofRuntime) {
    helpers.push(
      `function _owlDeepEqual(a: unknown, b: unknown): boolean {`,
      `  if (Object.is(a, b)) return true;`,
      `  if (typeof a !== "object" || a === null || typeof b !== "object" || b === null) return false;`,
      `  const oa = a as Record<string, unknown>;`,
      `  const ob = b as Record<string, unknown>;`,
      `  const ka = Object.keys(oa);`,
      `  if (ka.length !== Object.keys(ob).length) return false;`,
      `  for (const k of ka) {`,
      `    if (!Object.prototype.hasOwnProperty.call(ob, k) || !_owlDeepEqual(oa[k], ob[k])) return false;`,
      `  }`,
      `  return true;`,
      `}`,
    );
  }
  if (flags.needsProofRuntime) {
    helpers.push(
      `const _owlIssuedProofs = new WeakMap<object, { readonly fnKey: symbol; readonly dataArgs: ReadonlyArray<unknown> }>();`,
      `function _owlCloneVal(val: unknown): unknown {`,
      `  if (val === null || typeof val !== "object") return val;`,
      `  if (typeof val === "function") return val;`,
      `  if (Array.isArray(val)) return val.map(_owlCloneVal);`,
      `  const out: Record<string, unknown> = {};`,
      `  for (const [k, v] of Object.entries(val as Record<string, unknown>)) out[k] = _owlCloneVal(v);`,
      `  return out;`,
      `}`,
      `function _owlMintProof(fnKey: symbol, dataArgs: ReadonlyArray<unknown>): object {`,
      `  const token = Object.freeze({ __owlProofFor: fnKey.description ?? "fn" });`,
      `  _owlIssuedProofs.set(token, { fnKey, dataArgs: dataArgs.map(_owlCloneVal) });`,
      `  return token;`,
      `}`,
      `function _owlIsValidProof(token: unknown, fnKey: symbol, dataArgs: ReadonlyArray<unknown>): boolean {`,
      `  if (typeof token !== "object" || token === null) return false;`,
      `  const entry = _owlIssuedProofs.get(token);`,
      `  if (!entry || entry.fnKey !== fnKey || entry.dataArgs.length !== dataArgs.length) return false;`,
      `  return entry.dataArgs.every((arg, i) => _owlDeepEqual(arg, dataArgs[i]));`,
      `}`,
    );
  }
  if (helpers.length > 0) {
    helpers.push("");
  }

  const typeMapFields = typeEntries.map((n) => `  readonly ${n}: ${n};`);
  const footerLines: string[] = [
    typeMapFields.length > 0
      ? `export interface $Types {\n${typeMapFields.join("\n")}\n}`
      : `export type $Types = Record<string, never>;`,
    `export const $types: $Types = undefined as unknown as $Types;`,
    "",
    `const _default: {`,
    ...valueExportNames.map((n) => `  readonly ${n}: typeof ${n};`),
    `  readonly $types: $Types;`,
    `} = {`,
    ...valueExportNames.map((n) => `  ${n},`),
    `  $types,`,
    `};`,
    `export default _default;`,
    "",
  ];

  return [...headerLines, ...helpers, ...declChunks, ...footerLines]
    .join("\n")
    .replace(/\n{3,}/g, "\n\n");
}

export function compileHooFileToTs(hooFilePath: string): HooToTsCompileResult {
  const absPath = path.resolve(hooFilePath);
  const meta = loadHooModule(absPath);
  const tsCode = generateHooTs(meta, absPath);
  return {
    tsCode,
    outPath: getHooTsOutPath(absPath),
  };
}
