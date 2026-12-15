import fs from "node:fs";
import path from "node:path";
import type { CoreTerm } from "./ast.mts";
import {
  classifyEnumUniformValueParams,
  classifyEnumVariantFields,
  enumFieldPropKey,
  mentionsVarIndex,
  unwrapVerifiedEnumTypeArgs,
  valueDomainMentionsLevel,
} from "./codegen.mts";
import type { OwlModuleMeta } from "./module.mts";
import {
  applyClosure,
  buildUnivSubst,
  dummyInstantiateRecordFields,
  evalCore,
  makeNeutralVar,
  quote,
  type GlobalEnumDef,
  type GlobalEnv,
  type GlobalFnDef,
  type GlobalTypeDef,
  type Value,
} from "./nbe.mts";
import { substLevel } from "./universe.mts";

const TS_RESERVED_WORDS = new Set([
  "break", "case", "catch", "class", "const", "continue", "debugger", "default",
  "delete", "do", "else", "enum", "export", "extends", "false", "finally", "for",
  "function", "if", "import", "in", "instanceof", "new", "null", "return", "super",
  "switch", "this", "throw", "true", "try", "typeof", "var", "void", "while",
  "with", "yield", "let", "static", "implements", "interface", "package",
  "private", "protected", "public", "await", "arguments", "eval",
]);

const TS_TYPE_KEYWORDS = new Set([
  "any", "unknown", "never", "void", "string", "number", "boolean", "bigint", "symbol",
  "object", "undefined", "null", "this", "keyof", "infer", "readonly", "unique", "asserts",
  "is", "override", "satisfies", "accessor", "intrinsic", "out", "using", "module", "namespace",
]);

function isValidTsBindingIdent(name: string): boolean {
  return /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(name) && !TS_RESERVED_WORDS.has(name);
}

function isValidTsTypeAliasIdent(name: string): boolean {
  return isValidTsBindingIdent(name) && !TS_TYPE_KEYWORDS.has(name);
}

function sanitizeTsParamName(name: string, usedNames?: Set<string>): string {
  let base: string;
  if (name === "_" || !/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(name)) {
    base = "arg";
  } else if (TS_RESERVED_WORDS.has(name)) {
    base = `_${name}`;
  } else {
    base = name;
  }
  if (!usedNames) {
    return base;
  }
  let candidate = base;
  let idx = 1;
  while (usedNames.has(candidate) || TS_RESERVED_WORDS.has(candidate)) {
    candidate = `${base}_${idx}`;
    idx += 1;
  }
  usedNames.add(candidate);
  return candidate;
}

function formatTsPropKey(name: string): string {
  return /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(name) ? name : JSON.stringify(name);
}

function allocFreshTpName(existingTps: ReadonlyArray<string>, forbiddenNames: ReadonlySet<string>): string {
  let idx = existingTps.length;
  let candidate = `T${idx}`;
  while (forbiddenNames.has(candidate) || existingTps.includes(candidate)) {
    idx += 1;
    candidate = `T${idx}`;
  }
  return candidate;
}

function wrapNullableReturnTs(tsTy: string): string {
  return tsTy.includes("=>") ? `(${tsTy}) | null` : `${tsTy} | null`;
}

function isPropEnumDefDts(ed: GlobalEnumDef | undefined): boolean {
  if (!ed) return false;
  if (ed.sortLevelExpr) {
    return ed.sortLevelExpr.tag === "Lit" && ed.sortLevelExpr.value === 0;
  }
  return ed.sortLevel === 0;
}

function isPropEnumTermDts(
  term: { readonly enumName: string; readonly enumId?: string; readonly univArgs?: ReadonlyArray<import("./universe.mts").LevelExpr> },
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  const ed = resolveEnumByIdOrName(enumDefs, term.enumName, term.enumId);
  if (!ed) return false;
  if (ed.sortLevelExpr) {
    const uSubst =
      term.univArgs && term.univArgs.length > 0 && (ed.univParams?.length ?? 0) > 0
        ? buildUnivSubst(ed.univParams, term.univArgs)
        : undefined;
    const sortLE = uSubst ? substLevel(ed.sortLevelExpr, uSubst) : ed.sortLevelExpr;
    return sortLE.tag === "Lit" && sortLE.value === 0;
  }
  return ed.sortLevel === 0;
}

function coreTermContainsIf(term: CoreTerm): boolean {
  switch (term.tag) {
    case "If":
      return true;
    case "Var":
    case "Global":
    case "Sort":
    case "PrimType":
    case "Lit":
    case "Refl":
    case "Proof":
      return false;
    case "Pi":
      return coreTermContainsIf(term.domain) || coreTermContainsIf(term.codomain);
    case "Lam":
      return coreTermContainsIf(term.domain) || coreTermContainsIf(term.body);
    case "App":
      return coreTermContainsIf(term.fn) || coreTermContainsIf(term.arg);
    case "Let":
      return coreTermContainsIf(term.ty) || coreTermContainsIf(term.val) || coreTermContainsIf(term.body);
    case "RecordType":
      return term.fields.some((f) => coreTermContainsIf(f.ty));
    case "RecordLit":
      return term.fields.some((f) => coreTermContainsIf(f.val));
    case "Field":
      return coreTermContainsIf(term.target);
    case "EnumType":
      return (term.typeArgs ?? []).some(coreTermContainsIf);
    case "EnumVal":
      return (term.typeArgs ?? []).some(coreTermContainsIf) || term.fields.some((f) => coreTermContainsIf(f.val));
    case "Match":
      return (
        (term.typeArgs ?? []).some(coreTermContainsIf) ||
        coreTermContainsIf(term.scrutinee) ||
        term.cases.some((c) => coreTermContainsIf(c.body))
      );
    case "Unary":
      return coreTermContainsIf(term.expr);
    case "Bin":
      return coreTermContainsIf(term.left) || coreTermContainsIf(term.right);
    case "EqType":
      return coreTermContainsIf(term.ty) || coreTermContainsIf(term.left) || coreTermContainsIf(term.right);
  }
}

function typeAliasHasValueParams(alias: GlobalTypeDef, globals: GlobalEnv): boolean {
  if (!alias.fullTerm) return false;
  let cur: CoreTerm = alias.fullTerm;
  const env: Value[] = [];
  let hasValueParam = false;
  while (cur.tag === "Lam") {
    const domVal =
      cur.domain.tag === "Sort"
        ? ({ tag: "VSort", level: 1 } as const)
        : evalCore(env, globals, cur.domain);
    if (cur.domain.tag !== "Sort" && domVal.tag !== "VSort") hasValueParam = true;
    env.push(makeNeutralVar(env.length, cur.name, domVal));
    cur = cur.body;
  }
  return hasValueParam && coreTermContainsIf(cur);
}

function classifyDtsValueErasure(
  val: Value,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  depth = 0,
): { readonly isTypeFamily: boolean; readonly isProp: boolean } {
  if (val.tag === "VSort") {
    return { isTypeFamily: true, isProp: false };
  }
  if (val.tag === "VEqType" || val.tag === "VProof") {
    return { isTypeFamily: false, isProp: true };
  }
  if (val.tag === "VEnumType") {
    const ed = resolveEnumByIdOrName(enumDefs, val.enumName, val.enumId);
    if (val.isProp || isPropEnumDefDts(ed)) {
      return { isTypeFamily: false, isProp: true };
    }
    return { isTypeFamily: false, isProp: false };
  }
  if (val.tag === "VPi") {
    const fresh = makeNeutralVar(depth, val.name, val.domain);
    const cod = applyClosure(val.codomain, fresh);
    const inner = classifyDtsValueErasure(cod, enumDefs, depth + 1);
    if (inner.isTypeFamily) {
      return { isTypeFamily: true, isProp: false };
    }
    if (inner.isProp) {
      return { isTypeFamily: false, isProp: true };
    }
  }
  return { isTypeFamily: false, isProp: false };
}

function isErasedFieldOrProp(val: Value, enumDefs: ReadonlyMap<string, GlobalEnumDef>, depth = 0): boolean {
  const cls = classifyDtsValueErasure(val, enumDefs, depth);
  return cls.isTypeFamily || cls.isProp;
}

function getEnumSortTypeArgIndices(ed: GlobalEnumDef, globals: GlobalEnv): {
  readonly paramSortIndices: number[];
  readonly indexSortIndices: number[];
  readonly allSortIndices: number[];
} {
  const enumGlobals = ed.moduleGlobals ?? globals;
  const paramSortIndices: number[] = [];
  const indexSortIndices: number[] = [];
  const env: Value[] = [];
  for (let i = 0; i < ed.params.length; i++) {
    const p = ed.params[i]!;
    const domVal = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(env, enumGlobals, p.ty);
    if (p.ty.tag === "Sort" || domVal.tag === "VSort") {
      paramSortIndices.push(i);
    }
    env.push(makeNeutralVar(i, p.name, domVal));
  }
  for (let j = 0; j < ed.indices.length; j++) {
    const idxB = ed.indices[j]!;
    const pos = ed.params.length + j;
    const domVal = idxB.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(env, enumGlobals, idxB.ty);
    if (idxB.ty.tag === "Sort" || domVal.tag === "VSort") {
      indexSortIndices.push(pos);
    }
    env.push(makeNeutralVar(pos, idxB.name, domVal));
  }
  return {
    paramSortIndices,
    indexSortIndices,
    allSortIndices: [...paramSortIndices, ...indexSortIndices],
  };
}

function flattenCoreAppSpine(term: CoreTerm): { readonly head: CoreTerm; readonly args: CoreTerm[] } {
  const args: CoreTerm[] = [];
  let cur: CoreTerm = term;
  while (cur.tag === "App") {
    args.push(cur.arg);
    cur = cur.fn;
  }
  args.reverse();
  return { head: cur, args };
}

function getPromotedImplicitParamIndicesDts(
  def: GlobalFnDef,
  erasedTypeMask: ReadonlyArray<boolean>,
  propMask: ReadonlyArray<boolean>,
  explicitDataIndices: ReadonlyArray<number>,
  paramDomVals: ReadonlyArray<Value>,
  paramSymEnvs: ReadonlyArray<ReadonlyArray<Value>>,
  normPropTerms: ReadonlyMap<number, CoreTerm>,
  fnGlobals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): Set<number> {
  let innerBody: CoreTerm = def.body;
  for (let i = 0; i < def.params.length; i++) {
    if (innerBody.tag === "Lam") {
      innerBody = innerBody.body;
    }
  }

  const promoted = new Set<number>();
  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    if (!p.implicit || erasedTypeMask[i] || propMask[i]) continue;
    const bodyVarIdx = def.params.length - 1 - i;
    const usedInBody = mentionsVarIndex(innerBody, bodyVarIdx);
    let usedInProp = false;
    for (const [pi, normTerm] of normPropTerms) {
      if (pi > i && mentionsVarIndex(normTerm, pi - 1 - i)) {
        usedInProp = true;
        break;
      }
    }
    const usedInDataParamDomain = explicitDataIndices.some(
      (pPos) => pPos > i && valueDomainMentionsLevel(paramDomVals[pPos]!, i, pPos, fnGlobals, enumDefs),
    );
    if (!usedInBody && !usedInProp && !usedInDataParamDomain) continue;

    let recovered = false;
    for (const pPos of explicitDataIndices) {
      if (pPos <= i) continue;
      const dp = def.params[pPos]!;
      const unwrapped = unwrapVerifiedEnumTypeArgs(dp.ty, fnGlobals, enumDefs, paramSymEnvs[pPos]);
      if (!unwrapped) continue;
      const targetIdxInDp = pPos - 1 - i;
      for (const pat of unwrapped.typeArgs) {
        if (pat.tag === "Var" && pat.index === targetIdxInDp) {
          recovered = true;
          break;
        }
        if (pat.tag === "Bin" && pat.op === "+" && pat.domainKind === "Nat") {
          const hasOffset =
            (pat.left.tag === "Var" && pat.left.index === targetIdxInDp && pat.right.tag === "Lit" && pat.right.lit.tag === "Nat") ||
            (pat.right.tag === "Var" && pat.right.index === targetIdxInDp && pat.left.tag === "Lit" && pat.left.lit.tag === "Nat");
          if (hasOffset) {
            recovered = true;
            break;
          }
        }
      }
      if (recovered) break;
    }
    if (!recovered) {
      promoted.add(i);
    }
  }
  return promoted;
}

export function findOwlTypesImport(hooFilePath: string): string {
  let dir = path.dirname(path.resolve(hooFilePath));
  for (let depth = 0; depth < 12; depth++) {
    const pkgPath = path.join(dir, "package.json");
    if (fs.existsSync(pkgPath)) {
      try {
        const pkg = JSON.parse(fs.readFileSync(pkgPath, "utf8")) as {
          readonly name?: string;
          readonly dependencies?: Readonly<Record<string, string>>;
          readonly devDependencies?: Readonly<Record<string, string>>;
        };
        if (pkg.name === "owl-lang") {
          return "owl-lang";
        }
        const deps = { ...pkg.dependencies, ...pkg.devDependencies };
        if (deps["owl-lang"] && !deps["@owl-lang/owl"]) {
          return "owl-lang";
        }
        if (pkg.name === "@owl-lang/owl" || deps["@owl-lang/owl"]) {
          return "@owl-lang/owl";
        }
      } catch {
        // ignore malformed package.json and continue walking up
      }
    }
    const parent = path.dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return "@owl-lang/owl";
}

function resolveEnumByIdOrName(
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  enumName: string,
  enumId?: string,
): GlobalEnumDef | undefined {
  if (enumId !== undefined) {
    const byId = enumDefs.get(enumId);
    if (byId) return byId;
  }
  return enumDefs.get(enumName);
}

function collectReferencedEnumsInValue(
  val: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visitedEnums: Set<string>,
  collected: Map<string, GlobalEnumDef>,
  depth = 0,
): void {
  switch (val.tag) {
    case "VLam": {
      collectReferencedEnumsInValue(val.domain, globals, enumDefs, visitedEnums, collected, depth);
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      const bodyVal = applyClosure(val.body, fresh);
      collectReferencedEnumsInValue(bodyVal, globals, enumDefs, visitedEnums, collected, depth + 1);
      return;
    }
    case "VRecordType": {
      const inst = dummyInstantiateRecordFields(val, depth);
      for (let i = 0; i < inst.length; i++) {
        if (!inst[i]!.isProp && !isErasedFieldOrProp(inst[i]!.ty, enumDefs, depth + i + 1)) {
          collectReferencedEnumsInValue(inst[i]!.ty, globals, enumDefs, visitedEnums, collected, depth + i + 1);
        }
      }
      return;
    }
    case "VEnumType": {
      const ed = resolveEnumByIdOrName(enumDefs, val.enumName, val.enumId);
      if (isPropEnumDefDts(ed)) {
        return;
      }
      const key = val.enumId ?? ed?.enumId ?? val.enumName;
      if (ed && !visitedEnums.has(key)) {
        visitedEnums.add(key);
        collected.set(key, ed);
        const edGlobals = ed.moduleGlobals ?? globals;
        const enumEnv: Value[] = [];
        for (let i = 0; i < ed.params.length; i++) {
          const p = ed.params[i]!;
          const pTy = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(enumEnv, edGlobals, p.ty);
          enumEnv.push(makeNeutralVar(i, p.name, pTy));
        }
        for (const v of ed.variants) {
          const curEnv = [...enumEnv];
          for (const f of v.fields) {
            const ft = evalCore(curEnv, edGlobals, f.ty);
            if (!f.isProp && f.ty.tag !== "Sort" && !isErasedFieldOrProp(ft, enumDefs, depth + curEnv.length)) {
              collectReferencedEnumsInValue(ft, edGlobals, enumDefs, visitedEnums, collected, depth + curEnv.length);
            }
            curEnv.push(makeNeutralVar(curEnv.length, f.name, ft));
          }
        }
      }
      for (const ta of val.typeArgs) {
        collectReferencedEnumsInValue(ta, globals, enumDefs, visitedEnums, collected, depth);
      }
      return;
    }
    case "VPi": {
      collectReferencedEnumsInValue(val.domain, globals, enumDefs, visitedEnums, collected, depth);
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      const cod = applyClosure(val.codomain, fresh);
      collectReferencedEnumsInValue(cod, globals, enumDefs, visitedEnums, collected, depth + 1);
      return;
    }
  }
}

function getTypeAliasSortParamIndices(alias: GlobalTypeDef, globals: GlobalEnv): number[] {
  if (!alias.fullTerm) return [];
  const indices: number[] = [];
  const env: Value[] = [];
  let cur: CoreTerm = alias.fullTerm;
  let idx = 0;
  while (cur.tag === "Lam") {
    const domVal = cur.domain.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(env, globals, cur.domain);
    if (cur.domain.tag === "Sort" || domVal.tag === "VSort") {
      indices.push(idx);
    }
    env.push(makeNeutralVar(idx, cur.name, domVal));
    cur = cur.body;
    idx += 1;
  }
  return indices;
}

export function renderValueType(
  val: Value,
  localTypeNames: ReadonlyMap<number, string>,
  namedEnumTypes: ReadonlyMap<string, string>,
  namedAliasIdents: ReadonlyMap<string, string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  depth = 0,
): string {
  switch (val.tag) {
    case "VPrimType":
      switch (val.kind) {
        case "Nat":
        case "Int":
          return "bigint";
        case "Bool":
          return "boolean";
        case "String":
          return "string";
        case "Unit":
          return "void";
      }
    case "VSort":
      return "unknown";
    case "VRecordType": {
      const inst = dummyInstantiateRecordFields(val, depth).filter(
        (f, idx) => !f.isProp && !isErasedFieldOrProp(f.ty, enumDefs, depth + idx + 1),
      );
      if (inst.length === 0) return "object";
      const parts = inst.map(
        (f, idx) =>
          `readonly ${formatTsPropKey(f.name)}: ${renderValueType(f.ty, localTypeNames, namedEnumTypes, namedAliasIdents, globals, enumDefs, depth + idx + 1)}`,
      );
      return `{ ${parts.join("; ")} }`;
    }
    case "VEnumType": {
      const ed = resolveEnumByIdOrName(enumDefs, val.enumName, val.enumId);
      if (val.isProp || isPropEnumDefDts(ed)) {
        return "unknown";
      }
      const enumKey = val.enumId ?? ed?.enumId ?? val.enumName;
      const mappedName = namedEnumTypes.get(enumKey) ?? namedEnumTypes.get(val.enumName);
      if (mappedName) {
        const sortIndices = ed
          ? getEnumSortTypeArgIndices(ed, globals).allSortIndices
          : val.typeArgs.map((_, i) => i);
        const tsArgs = sortIndices
          .filter((i) => i < val.typeArgs.length)
          .map((i) => renderValueType(val.typeArgs[i]!, localTypeNames, namedEnumTypes, namedAliasIdents, globals, enumDefs, depth));
        return tsArgs.length > 0 ? `${mappedName}<${tsArgs.join(", ")}>` : mappedName;
      }
      if (!ed) return "unknown";
      if (ed.variants.length === 0) return "never";
      const edGlobals = ed.moduleGlobals ?? globals;
      return ed.variants
        .map((v) => {
          const curEnv: Value[] = [...val.typeArgs.slice(0, ed.params.length)];
          const fParts: string[] = [];
          for (const f of v.fields) {
            const ft = evalCore(curEnv, edGlobals, f.ty);
            if (!f.implicit && !f.isProp && f.ty.tag !== "Sort" && !isErasedFieldOrProp(ft, enumDefs, depth + curEnv.length)) {
              fParts.push(
                `readonly ${formatTsPropKey(enumFieldPropKey(f.name))}: ${renderValueType(ft, localTypeNames, namedEnumTypes, namedAliasIdents, edGlobals, enumDefs, depth + curEnv.length)}`,
              );
            }
            curEnv.push(makeNeutralVar(curEnv.length, f.name, ft));
          }
          return fParts.length === 0
            ? `{ readonly tag: ${JSON.stringify(v.name)} }`
            : `{ readonly tag: ${JSON.stringify(v.name)}; ${fParts.join("; ")} }`;
        })
        .join(" | ");
    }
    case "VPi": {
      const domCls = classifyDtsValueErasure(val.domain, enumDefs, depth);
      const domIsProp =
        val.domain.tag === "VEqType" ||
        val.domain.tag === "VProof" ||
        domCls.isProp ||
        (val.domain.tag === "VEnumType" &&
          (val.domain.isProp ||
            isPropEnumDefDts(resolveEnumByIdOrName(enumDefs, val.domain.enumName, val.domain.enumId))));
      const dom = domIsProp
        ? "never"
        : renderValueType(val.domain, localTypeNames, namedEnumTypes, namedAliasIdents, globals, enumDefs, depth);
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      const codVal = applyClosure(val.codomain, fresh);
      const codIsProp =
        codVal.tag === "VEqType" ||
        codVal.tag === "VProof" ||
        classifyDtsValueErasure(codVal, enumDefs, depth + 1).isProp;
      const cod = codIsProp
        ? "unknown"
        : renderValueType(codVal, localTypeNames, namedEnumTypes, namedAliasIdents, globals, enumDefs, depth + 1);
      const paramName = sanitizeTsParamName(val.name);
      return `(${paramName}: ${dom}) => ${cod}`;
    }
    case "VNeutral": {
      if (val.neu.tag === "NVar") {
        const mapped = localTypeNames.get(val.neu.level);
        if (mapped) return mapped;
      }
      return "unknown";
    }
    default:
      return "unknown";
  }
}

function lookupNamedAliasIdent(
  termName: string,
  globals: GlobalEnv,
  namedAliasIdents: ReadonlyMap<string, string>,
): string | undefined {
  const entry = globals.get(termName);
  if (entry?.tag === "TypeAlias" && entry.declId !== undefined) {
    return namedAliasIdents.get(entry.declId);
  }
  return namedAliasIdents.get(termName);
}

export function renderCoreType(
  term: CoreTerm,
  env: ReadonlyArray<Value>,
  localTypeNames: ReadonlyMap<number, string>,
  namedAliasIdents: ReadonlyMap<string, string>,
  namedEnumTypes: ReadonlyMap<string, string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): string {
  if (term.tag === "Global") {
    const aliasIdent = lookupNamedAliasIdent(term.name, globals, namedAliasIdents);
    if (aliasIdent) {
      const entry = globals.get(term.name);
      if (entry?.tag === "TypeAlias" && getTypeAliasSortParamIndices(entry, globals).length === 0) {
        let cur = entry.fullTerm;
        let hasAnyBinder = false;
        while (cur?.tag === "Lam") {
          hasAnyBinder = true;
          cur = cur.body;
        }
        if (!hasAnyBinder) {
          return aliasIdent;
        }
      }
    }
  }
  if (term.tag === "App") {
    const { head, args } = flattenCoreAppSpine(term);
    if (head.tag === "Global") {
      const aliasIdent = lookupNamedAliasIdent(head.name, globals, namedAliasIdents);
      const entry = globals.get(head.name);
      if (aliasIdent && entry?.tag === "TypeAlias" && entry.fullTerm) {
        let cur: CoreTerm = entry.fullTerm;
        let arity = 0;
        while (cur.tag === "Lam") {
          arity += 1;
          cur = cur.body;
        }
        if (args.length === arity) {
          if (typeAliasHasValueParams(entry, globals)) {
            try {
              const specialized = evalCore(env, globals, term);
              return renderValueType(
                specialized,
                localTypeNames,
                namedEnumTypes,
                namedAliasIdents,
                globals,
                enumDefs,
                env.length,
              );
            } catch {
              // fall back to named alias rendering
            }
          }
          if (cur.tag === "RecordType") {
            try {
              const specialized = evalCore(env, globals, term);
              const genericEnv: Value[] = [];
              let lamCur: CoreTerm = entry.fullTerm;
              let lamIdx = 0;
              while (lamCur.tag === "Lam") {
                const domVal =
                  lamCur.domain.tag === "Sort"
                    ? ({ tag: "VSort", level: 1 } as const)
                    : evalCore(genericEnv, globals, lamCur.domain);
                genericEnv.push(makeNeutralVar(lamIdx, lamCur.name, domVal));
                lamCur = lamCur.body;
                lamIdx += 1;
              }
              const genericVal = evalCore(genericEnv, globals, lamCur);
              if (specialized.tag === "VRecordType" && genericVal.tag === "VRecordType") {
                const visibleCount = (rec: Extract<Value, { tag: "VRecordType" }>, baseDepth: number): number =>
                  dummyInstantiateRecordFields(rec, baseDepth).filter(
                    (f, idx) => !f.isProp && !isErasedFieldOrProp(f.ty, enumDefs, baseDepth + idx + 1),
                  ).length;
                const specCount = visibleCount(specialized, env.length);
                const genCount = visibleCount(genericVal, genericEnv.length);
                if (specCount !== genCount) {
                  return renderValueType(
                    specialized,
                    localTypeNames,
                    namedEnumTypes,
                    namedAliasIdents,
                    globals,
                    enumDefs,
                    env.length,
                  );
                }
              }
            } catch {
              // fall back to named alias rendering
            }
          }
          const sortIndices = getTypeAliasSortParamIndices(entry, globals);
          const tsArgs = sortIndices
            .filter((i) => i < args.length)
            .map((i) => renderCoreType(args[i]!, env, localTypeNames, namedAliasIdents, namedEnumTypes, globals, enumDefs));
          return tsArgs.length > 0 ? `${aliasIdent}<${tsArgs.join(", ")}>` : aliasIdent;
        }
      }
    }
  }
  if (term.tag === "EnumType") {
    const ed = resolveEnumByIdOrName(enumDefs, term.enumName, term.enumId);
    if (isPropEnumTermDts(term, enumDefs)) {
      return "unknown";
    }
    const enumKey = term.enumId ?? ed?.enumId ?? term.enumName;
    const mappedName = namedEnumTypes.get(enumKey) ?? namedEnumTypes.get(term.enumName);
    if (mappedName) {
      const args = term.typeArgs ?? [];
      const sortIndices = ed
        ? getEnumSortTypeArgIndices(ed, globals).allSortIndices
        : args.map((_, i) => i);
      const tsArgs = sortIndices
        .filter((i) => i < args.length)
        .map((i) => renderCoreType(args[i]!, env, localTypeNames, namedAliasIdents, namedEnumTypes, globals, enumDefs));
      if (tsArgs.length > 0) {
        return `${mappedName}<${tsArgs.join(", ")}>`;
      }
      return mappedName;
    }
  }
  if (term.tag === "If") {
    try {
      const condVal = evalCore(env, globals, term.cond);
      if (condVal.tag === "VBool") {
        return renderCoreType(
          condVal.value ? term.thenBranch : term.elseBranch,
          env,
          localTypeNames,
          namedAliasIdents,
          namedEnumTypes,
          globals,
          enumDefs,
        );
      }
    } catch {
      // fall back to a union when the condition is stuck
    }
    const thenTy = renderCoreType(term.thenBranch, env, localTypeNames, namedAliasIdents, namedEnumTypes, globals, enumDefs);
    const elseTy = renderCoreType(term.elseBranch, env, localTypeNames, namedAliasIdents, namedEnumTypes, globals, enumDefs);
    if (thenTy === elseTy) return thenTy;
    const wrap = (text: string): string => (text.includes("=>") ? `(${text})` : text);
    return `${wrap(thenTy)} | ${wrap(elseTy)}`;
  }
  if (term.tag === "RecordType") {
    const dataFields: string[] = [];
    const curEnv = [...env];
    for (const f of term.fields) {
      const fVal = evalCore(curEnv, globals, f.ty);
      if (!f.isProp && f.ty.tag !== "Sort" && !isErasedFieldOrProp(fVal, enumDefs, curEnv.length)) {
        dataFields.push(
          `readonly ${formatTsPropKey(f.name)}: ${renderCoreType(f.ty, curEnv, localTypeNames, namedAliasIdents, namedEnumTypes, globals, enumDefs)}`,
        );
      }
      curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
    }
    if (dataFields.length === 0) return "object";
    return `{ ${dataFields.join("; ")} }`;
  }
  if (term.tag === "Var") {
    const val = env[env.length - 1 - term.index];
    if (val?.tag === "VNeutral" && val.neu.tag === "NVar") {
      const mapped = localTypeNames.get(val.neu.level);
      if (mapped) return mapped;
    }
  }
  const v = evalCore(env, globals, term);
  return renderValueType(v, localTypeNames, namedEnumTypes, namedAliasIdents, globals, enumDefs, env.length);
}

export function renderEnumTypeAliasDef(
  tsName: string,
  ed: GlobalEnumDef,
  namedAliasIdents: ReadonlyMap<string, string>,
  namedEnumTypes: ReadonlyMap<string, string>,
  forbiddenTpNames: ReadonlySet<string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  phantomTypeIdent = "OwlPhantom",
): {
  readonly tpClause: string;
  readonly unionDef: string;
  readonly enumEnv: Value[];
  readonly enumLocalTypeNames: Map<number, string>;
  readonly paramTpNames: string[];
  readonly enumTpNames: string[];
  readonly indexSortPositions: ReadonlyArray<{ readonly relIdx: number; readonly tpName: string }>;
} {
  const enumEnv: Value[] = [];
  const enumLocalTypeNames = new Map<number, string>();
  const paramTpNames: string[] = [];
  const edGlobals = ed.moduleGlobals ?? globals;
  for (let i = 0; i < ed.params.length; i++) {
    const p = ed.params[i]!;
    const pTy = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(enumEnv, edGlobals, p.ty);
    if (p.ty.tag === "Sort" || pTy.tag === "VSort") {
      const tp = allocFreshTpName(paramTpNames, forbiddenTpNames);
      paramTpNames.push(tp);
      enumLocalTypeNames.set(i, tp);
      enumEnv.push(makeNeutralVar(i, tp, { tag: "VSort", level: 1 }));
    } else {
      enumEnv.push(makeNeutralVar(i, p.name, pTy));
    }
  }

  const indexEnv: Value[] = [...enumEnv];
  const indexSortPositions: Array<{ readonly relIdx: number; readonly tpName: string }> = [];
  const allAllocatedTps = [...paramTpNames];
  for (let j = 0; j < ed.indices.length; j++) {
    const idxB = ed.indices[j]!;
    const pos = ed.params.length + j;
    const iTy = idxB.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(indexEnv, edGlobals, idxB.ty);
    if (idxB.ty.tag === "Sort" || iTy.tag === "VSort") {
      const tp = allocFreshTpName(allAllocatedTps, forbiddenTpNames);
      allAllocatedTps.push(tp);
      indexSortPositions.push({ relIdx: j, tpName: tp });
      indexEnv.push(makeNeutralVar(pos, tp, { tag: "VSort", level: 1 }));
    } else {
      indexEnv.push(makeNeutralVar(pos, idxB.name, iTy));
    }
  }

  const tpDecls = [
    ...paramTpNames,
    ...indexSortPositions.map((isp) => `${isp.tpName} = unknown`),
  ];
  const tpClause = tpDecls.length > 0 ? `<${tpDecls.join(", ")}>` : "";

  if (isPropEnumDefDts(ed) || ed.variants.length === 0) {
    return {
      tpClause,
      unionDef: `type ${tsName}${tpClause} = never;`,
      enumEnv,
      enumLocalTypeNames,
      paramTpNames,
      enumTpNames: paramTpNames,
      indexSortPositions,
    };
  }

  const phantomTpNames = indexSortPositions.map((isp) => isp.tpName);
  const unionMembers = ed.variants.map((v) => {
    const curEnv = [...enumEnv];
    const fieldCls = classifyEnumVariantFields(ed, v, edGlobals, enumDefs);
    const variantLocalTypeNames = new Map(enumLocalTypeNames);
    const fieldCount = v.fields.length;
    if (v.returnIndices && indexSortPositions.length > 0) {
      for (const isp of indexSortPositions) {
        const retIdxCore: CoreTerm | undefined = v.returnIndices[isp.relIdx];
        if (!retIdxCore || retIdxCore.tag !== "Var") continue;
        if (retIdxCore.index < 0 || retIdxCore.index >= fieldCount) continue;
        const fieldIdx = fieldCount - 1 - retIdxCore.index;
        const cls = fieldCls[fieldIdx];
        if (cls && cls.isTypeOrPropErased && !cls.isProp) {
          variantLocalTypeNames.set(enumEnv.length + fieldIdx, isp.tpName);
        }
      }
    }
    const fParts: string[] = [];
    for (const f of v.fields) {
      const fVal = evalCore(curEnv, edGlobals, f.ty);
      if (!f.implicit && !f.isProp && f.ty.tag !== "Sort" && !isErasedFieldOrProp(fVal, enumDefs, curEnv.length)) {
        const tsTy = renderCoreType(f.ty, curEnv, variantLocalTypeNames, namedAliasIdents, namedEnumTypes, edGlobals, enumDefs);
        fParts.push(`readonly ${formatTsPropKey(enumFieldPropKey(f.name))}: ${tsTy}`);
      }
      curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
    }
    const base =
      fParts.length === 0
        ? `{ readonly tag: ${JSON.stringify(v.name)} }`
        : `{ readonly tag: ${JSON.stringify(v.name)}; ${fParts.join("; ")} }`;
    const constraints: string[] = [];
    if (indexSortPositions.length > 0 && v.returnIndices) {
      for (const isp of indexSortPositions) {
        const retIdxCore: CoreTerm | undefined = v.returnIndices[isp.relIdx];
        if (!retIdxCore) continue;
        const idxTs = renderCoreType(retIdxCore, curEnv, variantLocalTypeNames, namedAliasIdents, namedEnumTypes, edGlobals, enumDefs);
        if (idxTs === isp.tpName) continue;
        constraints.push(
          `([unknown] extends [${isp.tpName}] ? ([${isp.tpName}] extends [unknown] ? unknown : never) : ([${isp.tpName}] extends [${idxTs}] ? [${idxTs}] extends [${isp.tpName}] ? unknown : never : never))`,
        );
      }
    }
    const extraParts: string[] = [];
    if (phantomTpNames.length > 0) {
      extraParts.push(`${phantomTypeIdent}<[${phantomTpNames.join(", ")}]>`);
    }
    for (const c of constraints) extraParts.push(`(${c})`);
    if (extraParts.length === 0) return base;
    return `(${base}) & ${extraParts.join(" & ")}`;
  });

  const baseUnion = unionMembers.join(" | ");

  return {
    tpClause,
    unionDef: `type ${tsName}${tpClause} = ${baseUnion};`,
    enumEnv,
    enumLocalTypeNames,
    paramTpNames,
    enumTpNames: paramTpNames,
    indexSortPositions,
  };
}

export function collectModuleEnumTypes(checked: OwlModuleMeta["checked"]): {
  readonly exportedSet: Set<string>;
  readonly namedEnumTypes: Map<string, string>;
  readonly helperEnums: ReadonlyArray<{ readonly tsName: string; readonly def: GlobalEnumDef }>;
} {
  const exportedSet = new Set(checked.declOrder);
  const namedEnumTypes = new Map<string, string>();
  const usedTsTypeNames = new Set<string>();
  for (const name of checked.declOrder) {
    usedTsTypeNames.add(name);
    const entry = checked.globals.get(name);
    if (entry?.tag === "Enum" && !isPropEnumDefDts(entry)) {
      const key = entry.enumId ?? entry.name;
      namedEnumTypes.set(key, name);
      namedEnumTypes.set(entry.name, name);
    }
  }
  const visitedEnums = new Set<string>();
  const referencedEnums = new Map<string, GlobalEnumDef>();
  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (!entry) continue;
    if (entry.tag === "TypeAlias") {
      collectReferencedEnumsInValue(entry.value, checked.globals, checked.enumDefs, visitedEnums, referencedEnums);
    } else if (entry.tag === "Enum") {
      if (isPropEnumDefDts(entry)) continue;
      visitedEnums.add(entry.enumId ?? entry.name);
      const enumEnv: Value[] = [];
      for (let i = 0; i < entry.params.length; i++) {
        const p = entry.params[i]!;
        const pTy = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(enumEnv, checked.globals, p.ty);
        enumEnv.push(makeNeutralVar(i, p.name, pTy));
      }
      for (const v of entry.variants) {
        const curEnv = [...enumEnv];
        for (const f of v.fields) {
          const ft = evalCore(curEnv, checked.globals, f.ty);
          if (!f.isProp && f.ty.tag !== "Sort" && !isErasedFieldOrProp(ft, checked.enumDefs, curEnv.length)) {
            collectReferencedEnumsInValue(ft, checked.globals, checked.enumDefs, visitedEnums, referencedEnums);
          }
          curEnv.push(makeNeutralVar(curEnv.length, f.name, ft));
        }
      }
    } else if (entry.tag === "Fn") {
      const fnGlobals = entry.moduleGlobals ?? checked.globals;
      const env: Value[] = [];
      for (let i = 0; i < entry.params.length; i++) {
        const p = entry.params[i]!;
        const domVal = evalCore(env, fnGlobals, p.ty);
        if (!p.isProp && p.ty.tag !== "Sort" && !p.implicit && !isErasedFieldOrProp(domVal, checked.enumDefs, i)) {
          collectReferencedEnumsInValue(domVal, fnGlobals, checked.enumDefs, visitedEnums, referencedEnums);
        }
        env.push(makeNeutralVar(i, p.name, domVal));
      }
      const retVal = evalCore(env, fnGlobals, entry.retType);
      collectReferencedEnumsInValue(retVal, fnGlobals, checked.enumDefs, visitedEnums, referencedEnums);
    }
  }
  const helperEnums: Array<{ readonly tsName: string; readonly def: GlobalEnumDef }> = [];
  for (const [key, ed] of referencedEnums) {
    if (namedEnumTypes.has(key) || isPropEnumDefDts(ed)) continue;
    let candidate = `_Owl${ed.name.replace(/[^A-Za-z0-9_$]/g, "_")}`;
    let idx = 1;
    while (usedTsTypeNames.has(candidate) || !isValidTsBindingIdent(candidate)) {
      candidate = `_Owl${ed.name.replace(/[^A-Za-z0-9_$]/g, "_")}_${idx}`;
      idx += 1;
    }
    usedTsTypeNames.add(candidate);
    namedEnumTypes.set(key, candidate);
    if (!namedEnumTypes.has(ed.name)) namedEnumTypes.set(ed.name, candidate);
    helperEnums.push({ tsName: candidate, def: ed });
  }
  return { exportedSet, namedEnumTypes, helperEnums };
}

export function generateHooDts(meta: OwlModuleMeta, hooFilePath: string): string {
  const { checked } = meta;
  const indexImport = findOwlTypesImport(hooFilePath);

  const userDeclNameSet = new Set<string>(checked.declOrder);
  const usedTsTypeNames = new Set<string>(["$Types", "$types", "__owlMeta", "_default"]);
  for (const name of checked.declOrder) {
    usedTsTypeNames.add(name);
  }

  const allocSupportIdent = (base: string): string => {
    if (!userDeclNameSet.has(base) && !usedTsTypeNames.has(base)) {
      usedTsTypeNames.add(base);
      return base;
    }
    let idx = 0;
    let candidate = `__${base}`;
    while (usedTsTypeNames.has(candidate)) {
      idx += 1;
      candidate = `__${base}_${idx}`;
    }
    usedTsTypeNames.add(candidate);
    return candidate;
  };
  const owlMetaTypeIdent = allocSupportIdent("OwlModuleMeta");
  const owlProofTypeIdent = allocSupportIdent("OwlProof");
  const owlPhantomTypeIdent = allocSupportIdent("OwlPhantom");
  const owlTypeMapIdent = allocSupportIdent("OWL_TYPE_MAP");

  let reservedCounter = 0;
  const declIdentMap = new Map<string, { readonly localIdent: string; readonly needsAliasExport: boolean }>();
  const namedAliasIdents = new Map<string, string>();
  const namedEnumTypes = new Map<string, string>();

  for (const name of checked.declOrder) {
    let localIdent = name;
    let needsAliasExport = false;
    const isCallableThen = name === "then" && checked.globals.get(name)?.tag === "Fn";
    const declEntryForName = checked.globals.get(name);
    const isTypeLike = declEntryForName?.tag === "TypeAlias" || declEntryForName?.tag === "Enum";
    if (
      !isValidTsBindingIdent(name) ||
      (isTypeLike && !isValidTsTypeAliasIdent(name)) ||
      isCallableThen ||
      name === "_default" ||
      name === "$Types" ||
      name === "$types"
    ) {
      needsAliasExport = true;
      reservedCounter += 1;
      localIdent = `_owl_decl_${name.replace(/[^A-Za-z0-9_$]/g, "_")}_${reservedCounter}`;
      while (usedTsTypeNames.has(localIdent)) {
        reservedCounter += 1;
        localIdent = `_owl_decl_${name.replace(/[^A-Za-z0-9_$]/g, "_")}_${reservedCounter}`;
      }
      usedTsTypeNames.add(localIdent);
    }
    declIdentMap.set(name, { localIdent, needsAliasExport });

    const entry = checked.globals.get(name);
    if (entry?.tag === "TypeAlias") {
      namedAliasIdents.set(name, localIdent);
      if (entry.declId !== undefined) namedAliasIdents.set(entry.declId, localIdent);
    } else if (entry?.tag === "Enum" && !isPropEnumDefDts(entry)) {
      const key = entry.enumId ?? entry.name;
      namedEnumTypes.set(key, localIdent);
      namedEnumTypes.set(entry.name, localIdent);
    }
  }

  const visitedEnums = new Set<string>();
  const referencedEnums = new Map<string, GlobalEnumDef>();
  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (!entry) continue;
    if (entry.tag === "TypeAlias") {
      collectReferencedEnumsInValue(entry.value, checked.globals, checked.enumDefs, visitedEnums, referencedEnums);
    } else if (entry.tag === "Enum") {
      if (isPropEnumDefDts(entry)) continue;
      visitedEnums.add(entry.enumId ?? entry.name);
      const entryGlobals = entry.moduleGlobals ?? checked.globals;
      const enumEnv: Value[] = [];
      for (let i = 0; i < entry.params.length; i++) {
        const p = entry.params[i]!;
        const pTy = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(enumEnv, entryGlobals, p.ty);
        enumEnv.push(makeNeutralVar(i, p.name, pTy));
      }
      for (const v of entry.variants) {
        const curEnv = [...enumEnv];
        for (const f of v.fields) {
          const ft = evalCore(curEnv, entryGlobals, f.ty);
          if (!f.isProp && f.ty.tag !== "Sort" && !isErasedFieldOrProp(ft, checked.enumDefs, curEnv.length)) {
            collectReferencedEnumsInValue(ft, entryGlobals, checked.enumDefs, visitedEnums, referencedEnums);
          }
          curEnv.push(makeNeutralVar(curEnv.length, f.name, ft));
        }
      }
    } else if (entry.tag === "Fn") {
      const fnGlobals = entry.moduleGlobals ?? checked.globals;
      const env: Value[] = [];
      for (let i = 0; i < entry.params.length; i++) {
        const p = entry.params[i]!;
        const domVal = evalCore(env, fnGlobals, p.ty);
        if (!p.isProp && p.ty.tag !== "Sort" && !isErasedFieldOrProp(domVal, checked.enumDefs, i)) {
          collectReferencedEnumsInValue(domVal, fnGlobals, checked.enumDefs, visitedEnums, referencedEnums);
        }
        env.push(makeNeutralVar(i, p.name, domVal));
      }
      const retVal = evalCore(env, fnGlobals, entry.retType);
      collectReferencedEnumsInValue(retVal, fnGlobals, checked.enumDefs, visitedEnums, referencedEnums);
    }
  }

  const helperEnums: Array<{ readonly tsName: string; readonly def: GlobalEnumDef }> = [];
  for (const [key, ed] of referencedEnums) {
    if (namedEnumTypes.has(key) || isPropEnumDefDts(ed)) continue;
    let candidate = `_Owl${ed.name.replace(/[^A-Za-z0-9_$]/g, "_")}`;
    let idx = 1;
    while (usedTsTypeNames.has(candidate) || !isValidTsBindingIdent(candidate)) {
      candidate = `_Owl${ed.name.replace(/[^A-Za-z0-9_$]/g, "_")}_${idx}`;
      idx += 1;
    }
    usedTsTypeNames.add(candidate);
    namedEnumTypes.set(key, candidate);
    if (!namedEnumTypes.has(ed.name)) {
      namedEnumTypes.set(ed.name, candidate);
    }
    helperEnums.push({ tsName: candidate, def: ed });
  }

  const owlMetaImportSpec =
    owlMetaTypeIdent === "OwlModuleMeta" ? "OwlModuleMeta" : `OwlModuleMeta as ${owlMetaTypeIdent}`;
  const owlProofImportSpec =
    owlProofTypeIdent === "OwlProof" ? "OwlProof" : `OwlProof as ${owlProofTypeIdent}`;
  const owlPhantomImportSpec =
    owlPhantomTypeIdent === "OwlPhantom" ? "OwlPhantom" : `OwlPhantom as ${owlPhantomTypeIdent}`;

  const lines: string[] = [
    "// Auto-generated by Owl (.hoo -> .d.hoo.ts). Do not edit manually.",
    `import type { ${owlMetaImportSpec}, ${owlProofImportSpec}, ${owlPhantomImportSpec} } from ${JSON.stringify(indexImport)};`,
    "",
  ];

  for (const { tsName, def } of helperEnums) {
    const rendered = renderEnumTypeAliasDef(tsName, def, namedAliasIdents, namedEnumTypes, usedTsTypeNames, checked.globals, checked.enumDefs, owlPhantomTypeIdent);
    lines.push(rendered.unionDef);
    lines.push("");
  }

  const typeEntries: Array<{ readonly exportName: string; readonly localTypeName: string }> = [];
  const valueExports: Array<{ readonly exportName: string; readonly localValName: string }> = [];
  let hasProofFn = false;

  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (!entry) continue;
    const { localIdent, needsAliasExport } = declIdentMap.get(name)!;

    if (entry.tag === "TypeAlias") {
      const aliasEnv: Value[] = [];
      const aliasLocalTypeNames = new Map<number, string>();
      const aliasTpNames: string[] = [];
      let bodyCore = entry.fullTerm;
      let bIdx = 0;
      while (bodyCore && bodyCore.tag === "Lam") {
        const domVal =
          bodyCore.domain.tag === "Sort"
            ? ({ tag: "VSort", level: 1 } as const)
            : evalCore(aliasEnv, checked.globals, bodyCore.domain);
        if (bodyCore.domain.tag === "Sort" || domVal.tag === "VSort") {
          const tp = allocFreshTpName(aliasTpNames, usedTsTypeNames);
          aliasTpNames.push(tp);
          aliasLocalTypeNames.set(bIdx, tp);
          aliasEnv.push(makeNeutralVar(bIdx, tp, { tag: "VSort", level: 1 }));
        } else {
          aliasEnv.push(makeNeutralVar(bIdx, bodyCore.name, domVal));
        }
        bodyCore = bodyCore.body;
        bIdx += 1;
      }

      const tpClause = aliasTpNames.length > 0 ? `<${aliasTpNames.join(", ")}>` : "";
      const rendered = bodyCore
        ? renderCoreType(bodyCore, aliasEnv, aliasLocalTypeNames, namedAliasIdents, namedEnumTypes, checked.globals, checked.enumDefs)
        : renderValueType(entry.value, new Map(), namedEnumTypes, namedAliasIdents, checked.globals, checked.enumDefs, 0);

      if (aliasTpNames.length === 0) {
        typeEntries.push({ exportName: name, localTypeName: localIdent });
      }
      if (needsAliasExport) {
        lines.push(`type ${localIdent}${tpClause} = ${rendered};`);
        if (name !== "default") {
          lines.push(`export type { ${localIdent} as ${formatTsPropKey(name)} };`);
        }
      } else {
        lines.push(`export type ${localIdent}${tpClause} = ${rendered};`);
      }
      lines.push("");
    } else if (entry.tag === "Enum") {
      if (isPropEnumDefDts(entry)) {
        continue;
      }
      const renderedEnum = renderEnumTypeAliasDef(localIdent, entry, namedAliasIdents, namedEnumTypes, usedTsTypeNames, checked.globals, checked.enumDefs, owlPhantomTypeIdent);
      const { enumEnv, enumLocalTypeNames, paramTpNames, indexSortPositions, unionDef } = renderedEnum;
      if (paramTpNames.length === 0) {
        const typeArgs =
          indexSortPositions.length > 0
            ? `<${indexSortPositions.map(() => "any").join(", ")}>`
            : "";
        typeEntries.push({ exportName: name, localTypeName: `${localIdent}${typeArgs}` });
      }
      valueExports.push({ exportName: name, localValName: localIdent });
      if (needsAliasExport) {
        lines.push(unionDef);
      } else {
        lines.push(`export ${unionDef}`);
      }

      const entryGlobals = entry.moduleGlobals ?? checked.globals;
      const ctorProps = entry.variants.map((v) => {
        const fieldCls = classifyEnumVariantFields(entry, v, entryGlobals, checked.enumDefs);
        const uniformValParams = classifyEnumUniformValueParams(entry, v, entryGlobals, checked.enumDefs);
        const promotedUniformValParams = uniformValParams.filter((u) => !u.isRecoverableFromFields);
        const curEnv = [...enumEnv];
        const usedCtorParamNames = new Set<string>();
        const usedCtorTypeParamNames = new Set<string>([
          ...paramTpNames,
          ...usedTsTypeNames,
          owlProofTypeIdent,
          owlPhantomTypeIdent,
          owlMetaTypeIdent,
          owlTypeMapIdent,
        ]);
        const ctorLocalTypeParamNames: string[] = [];
        const ctorLocalTypeParamKeys: number[] = [];
        const variantLocalTypeNames = new Map(enumLocalTypeNames);
        const runtimeParamEntries: Array<{ readonly paramName: string; readonly tsTy: string }> = [];
        const objectPropEntries: Array<{ readonly propName: string; readonly tsTy: string }> = [];
        let variantHasProof = false;

        for (const u of promotedUniformValParams) {
          const uTsTy = renderCoreType(
            u.ty,
            enumEnv.slice(0, u.paramIdx),
            variantLocalTypeNames,
            namedAliasIdents,
            namedEnumTypes,
            entryGlobals,
            checked.enumDefs,
          );
          runtimeParamEntries.push({
            paramName: sanitizeTsParamName(u.name, usedCtorParamNames),
            tsTy: uTsTy,
          });
        }

        for (let fi = 0; fi < v.fields.length; fi++) {
          const f = v.fields[fi]!;
          const cls = fieldCls[fi]!;
          const fVal = evalCore(curEnv, entryGlobals, f.ty);
          if (cls.isProp) {
            variantHasProof = true;
          }
          if (cls.isTypeOrPropErased && !cls.isProp) {
            const baseName =
              isValidTsBindingIdent(f.name) && !TS_TYPE_KEYWORDS.has(f.name) ? f.name : `T${fi}`;
            let tpName = baseName;
            let suffix = 1;
            while (usedCtorTypeParamNames.has(tpName) || usedCtorParamNames.has(tpName)) {
              tpName = `${baseName}_${suffix}`;
              suffix += 1;
            }
            usedCtorTypeParamNames.add(tpName);
            ctorLocalTypeParamNames.push(tpName);
            ctorLocalTypeParamKeys.push(curEnv.length);
            variantLocalTypeNames.set(curEnv.length, tpName);
          }
          if (cls.isRuntimeParam) {
            const tsTy = renderCoreType(f.ty, curEnv, variantLocalTypeNames, namedAliasIdents, namedEnumTypes, entryGlobals, checked.enumDefs);
            runtimeParamEntries.push({
              paramName: sanitizeTsParamName(f.name, usedCtorParamNames),
              tsTy,
            });
            if (!f.implicit) {
              objectPropEntries.push({
                propName: enumFieldPropKey(f.name),
                tsTy,
              });
            }
          }
          curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
        }

        const baseObjStruct =
          objectPropEntries.length === 0
            ? `{ readonly tag: ${JSON.stringify(v.name)} }`
            : `{ readonly tag: ${JSON.stringify(v.name)}; ${objectPropEntries.map((op) => `readonly ${formatTsPropKey(op.propName)}: ${op.tsTy}`).join("; ")} }`;

        let phantomTs: string | undefined;
        if (indexSortPositions.length > 0) {
          const constantCtor = !variantHasProof && runtimeParamEntries.length === 0;
          const phantomLocalTypeNames = constantCtor ? new Map(variantLocalTypeNames) : variantLocalTypeNames;
          if (constantCtor) {
            for (const key of [...phantomLocalTypeNames.keys()]) {
              phantomLocalTypeNames.set(key, "any");
            }
          }
          const idxTs = indexSortPositions.map((isp) => {
            const retIdxCore = v.returnIndices?.[isp.relIdx];
            if (!retIdxCore) return "unknown";
            return renderCoreType(
              retIdxCore,
              curEnv,
              phantomLocalTypeNames,
              namedAliasIdents,
              namedEnumTypes,
              entryGlobals,
              checked.enumDefs,
            );
          });
          phantomTs = `${owlPhantomTypeIdent}<[${idxTs.join(", ")}]>`;
        }
        const retStruct = phantomTs ? `(${baseObjStruct}) & ${phantomTs}` : baseObjStruct;
        if (!variantHasProof && runtimeParamEntries.length === 0) {
          return `  readonly ${formatTsPropKey(v.name)}: ${retStruct};`;
        }

        const argsStr = runtimeParamEntries.map((rp) => `${rp.paramName}: ${rp.tsTy}`).join(", ");
        const usedTps = [...paramTpNames, ...ctorLocalTypeParamNames].filter(
          (tp) =>
            runtimeParamEntries.some((rp) => new RegExp(`\\b${tp}\\b`).test(rp.tsTy)) ||
            new RegExp(`\\b${tp}\\b`).test(retStruct),
        );
        const ctorTp = usedTps.length > 0 ? `<${usedTps.join(", ")}>` : "";

        if (variantHasProof) {
          hasProofFn = true;
          const ctorProofBrand = JSON.stringify(`${entry.name}.${v.name}`);
          const prfParam = sanitizeTsParamName("prf", usedCtorParamNames);
          const callArgs = argsStr ? `${argsStr}, ${prfParam}: ${owlProofTypeIdent}<${ctorProofBrand}>` : `${prfParam}: ${owlProofTypeIdent}<${ctorProofBrand}>`;
          return `  readonly ${formatTsPropKey(v.name)}: (${ctorTp}(${callArgs}) => ${retStruct}) & { readonly check: ${ctorTp}(${argsStr}) => ${owlProofTypeIdent}<${ctorProofBrand}> | null; readonly try: ${ctorTp}(${argsStr}) => ${wrapNullableReturnTs(retStruct)} };`;
        }

        return `  readonly ${formatTsPropKey(v.name)}: ${ctorTp}(${argsStr}) => ${retStruct};`;
      });

      if (needsAliasExport) {
        lines.push(`declare const ${localIdent}: {\n${ctorProps.join("\n")}\n};`);
        if (name !== "default") {
          lines.push(`export { ${localIdent} as ${formatTsPropKey(name)} };`);
        }
      } else {
        lines.push(`export declare const ${localIdent}: {\n${ctorProps.join("\n")}\n};`);
      }
      lines.push("");
    } else if (entry.tag === "Fn") {
      valueExports.push({ exportName: name, localValName: localIdent });
      const fnGlobals = entry.moduleGlobals ?? checked.globals;

      const preEnv: Value[] = [];
      const paramSymEnvs: Value[][] = [];
      const paramDomVals: Value[] = [];
      const erasedTypeMask: boolean[] = [];
      const propMask: boolean[] = [];
      const explicitDataIndices: number[] = [];
      const normPropTerms = new Map<number, CoreTerm>();

      for (let i = 0; i < entry.params.length; i++) {
        const p = entry.params[i]!;
        paramSymEnvs.push([...preEnv]);
        const domVal = evalCore(preEnv, fnGlobals, p.ty);
        paramDomVals.push(domVal);
        const cls = classifyDtsValueErasure(domVal, checked.enumDefs, i);
        const isSortParam = p.ty.tag === "Sort" || domVal.tag === "VSort";
        const isErasedType = isSortParam || cls.isTypeFamily;
        const isProp = !isErasedType && (p.isProp || cls.isProp);
        erasedTypeMask.push(isErasedType);
        propMask.push(isProp);
        if (isProp) {
          normPropTerms.set(i, quote(i, domVal));
        } else if (!isErasedType && !p.implicit) {
          explicitDataIndices.push(i);
        }
        preEnv.push(makeNeutralVar(i, p.name, domVal));
      }

      const promotedImplicits = getPromotedImplicitParamIndicesDts(
        entry,
        erasedTypeMask,
        propMask,
        explicitDataIndices,
        paramDomVals,
        paramSymEnvs,
        normPropTerms,
        fnGlobals,
        checked.enumDefs,
      );

      const env: Value[] = [];
      const localTypeNames = new Map<number, string>();
      const typeParams: string[] = [];
      const dataArgs: string[] = [];
      const usedParamNames = new Set<string>();
      let hasProof = false;

      for (let i = 0; i < entry.params.length; i++) {
        const p = entry.params[i]!;
        const domVal = evalCore(env, fnGlobals, p.ty);
        if (p.ty.tag === "Sort" || domVal.tag === "VSort") {
          const tpName = allocFreshTpName(typeParams, usedTsTypeNames);
          typeParams.push(tpName);
          localTypeNames.set(i, tpName);
          env.push(makeNeutralVar(i, tpName, domVal));
        } else if (erasedTypeMask[i]) {
          env.push(makeNeutralVar(i, p.name, domVal));
        } else if (propMask[i]) {
          hasProof = true;
          env.push(makeNeutralVar(i, p.name, domVal));
        } else if (p.implicit && !promotedImplicits.has(i)) {
          env.push(makeNeutralVar(i, p.name, domVal));
        } else {
          const tsTy = renderCoreType(p.ty, env, localTypeNames, namedAliasIdents, namedEnumTypes, fnGlobals, checked.enumDefs);
          const safeParam = sanitizeTsParamName(p.name, usedParamNames);
          dataArgs.push(`${safeParam}: ${tsTy}`);
          env.push(makeNeutralVar(i, p.name, domVal));
        }
      }

      const retTs = renderCoreType(entry.retType, env, localTypeNames, namedAliasIdents, namedEnumTypes, fnGlobals, checked.enumDefs);
      const tpClause = typeParams.length > 0 ? `<${typeParams.join(", ")}>` : "";

      if (hasProof) {
        hasProofFn = true;
        const prfParam = sanitizeTsParamName("prf", usedParamNames);
        const callArgs = [...dataArgs, `${prfParam}: ${owlProofTypeIdent}<${JSON.stringify(name)}>`].join(", ");
        const checkArgs = dataArgs.join(", ");
        const declHead = needsAliasExport ? `declare const ${localIdent}: (` : `export declare const ${localIdent}: (`;
        lines.push(declHead);
        lines.push(`  (${tpClause}(${callArgs}) => ${retTs}) & {`);
        lines.push(`    readonly check: ${tpClause}(${checkArgs}) => ${owlProofTypeIdent}<${JSON.stringify(name)}> | null;`);
        lines.push(`    readonly try: ${tpClause}(${checkArgs}) => ${wrapNullableReturnTs(retTs)};`);
        lines.push(`  }`);
        lines.push(`);`);
        if (needsAliasExport && name !== "default" && name !== "then") {
          lines.push(`export { ${localIdent} as ${formatTsPropKey(name)} };`);
        }
      } else {
        if (needsAliasExport) {
          lines.push(`declare function ${localIdent}${tpClause}(${dataArgs.join(", ")}): ${retTs};`);
          if (name !== "default" && name !== "then") {
            lines.push(`export { ${localIdent} as ${formatTsPropKey(name)} };`);
          }
        } else {
          lines.push(`export declare function ${localIdent}${tpClause}(${dataArgs.join(", ")}): ${retTs};`);
        }
      }
      lines.push("");
    }
  }

  if (!hasProofFn) {
    lines[1] = `import type { ${owlMetaImportSpec}, ${owlPhantomImportSpec} } from ${JSON.stringify(indexImport)};`;
  }

  const typeMapFields = typeEntries.map((t) => `  readonly ${formatTsPropKey(t.exportName)}: ${t.localTypeName};`);
  lines.push(
    typeMapFields.length > 0
      ? `export interface $Types {\n${typeMapFields.join("\n")}\n}`
      : `export type $Types = { readonly [key: string]: never };`,
  );
  if (!valueExports.some((v) => v.exportName === "__owlMeta")) {
    lines.push(`export declare const __owlMeta: ${owlMetaTypeIdent};`);
  }
  lines.push("");

  const defaultProps = [
    ...valueExports.map((v) => `  readonly ${formatTsPropKey(v.exportName)}: typeof ${v.localValName};`),
    `  readonly [${owlTypeMapIdent}]?: $Types;`,
  ];
  lines.push(`declare const _default: {\n${defaultProps.join("\n")}\n};`);
  lines.push("export default _default;");
  lines.push("");

  // Import the opaque type-map phantom key (used only in declaration types).
  const outLines = lines.slice();
  const typeMapImportSpec =
    owlTypeMapIdent === "OWL_TYPE_MAP"
      ? "OWL_TYPE_MAP"
      : `OWL_TYPE_MAP as ${owlTypeMapIdent}`;
  const importLine = `import { ${typeMapImportSpec} } from ${JSON.stringify(indexImport)};`;
  // Insert after the existing import line if present, else right before declarations.
  const firstImportIdx = outLines.findIndex((l) => l.startsWith("import "));
  if (firstImportIdx >= 0) outLines.splice(firstImportIdx + 1, 0, importLine);
  else outLines.unshift(importLine);

  return outLines.join("\n");
}
