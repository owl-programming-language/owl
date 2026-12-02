import fs from "node:fs";
import path from "node:path";
import { analyzeHoo } from "./analysis.mts";
import type { CoreMatchCase, CoreTerm } from "./ast.mts";
import { checkProgram, type CheckOptions, type CheckedProgram, type ImportedModuleInfo } from "./check.mts";
import { OwlError } from "./errors.mts";
import { extractHooRegions, type HooRegion } from "./lsp/regions.mts";
import { loadHooModule, metaToImportedInfo, type OwlModuleMeta } from "./module.mts";
import {
  applyClosure,
  evalCore,
  makeNeutralVar,
  prettyCore,
  type GlobalEntry,
  type GlobalEnumDef,
  type GlobalEnumVariant,
  type GlobalEnv,
  type GlobalFnDef,
  type GlobalTypeDef,
  type Value,
} from "./nbe.mts";
import { parseProgram } from "./parser.mts";

const GO_KEYWORDS = new Set([
  "break",
  "case",
  "chan",
  "const",
  "continue",
  "default",
  "defer",
  "else",
  "fallthrough",
  "for",
  "func",
  "go",
  "goto",
  "if",
  "import",
  "interface",
  "map",
  "package",
  "range",
  "return",
  "select",
  "struct",
  "switch",
  "type",
  "var",
  "true",
  "false",
  "iota",
  "nil",
  "any",
  "bool",
  "byte",
  "complex64",
  "complex128",
  "error",
  "float32",
  "float64",
  "int",
  "int8",
  "int16",
  "int32",
  "int64",
  "rune",
  "string",
  "uint",
  "uint8",
  "uint16",
  "uint32",
  "uint64",
  "uintptr",
  "append",
  "cap",
  "clear",
  "close",
  "complex",
  "copy",
  "delete",
  "imag",
  "len",
  "make",
  "max",
  "min",
  "new",
  "panic",
  "print",
  "println",
  "real",
  "recover",
]);

export type GoIntMode = "fixed" | "big";

export interface GoSymbolOrigin {
  readonly declLabel: string;
  readonly sourceName?: string;
}

export interface GenerateGoOptions {
  readonly packageName?: string;
  readonly sourceName?: string;
  readonly fileSlug?: string;
  readonly externalSamePkgNames?: ReadonlySet<string>;
  readonly externalSamePkgGoSymbols?: ReadonlyMap<string, GoSymbolOrigin>;
  readonly intMode?: GoIntMode;
}

export interface GoInlineCompileResult {
  readonly goCode: string;
  readonly outPath: string;
  readonly packageName: string;
  readonly regionCount: number;
  readonly needsInlineStub: boolean;
  readonly inlineStubCode?: string;
  readonly inlineStubPath?: string;
}

export interface HooToGoCompileResult {
  readonly goCode: string;
  readonly outPath: string;
  readonly packageName: string;
}

function stripGoComments(source: string): string {
  return source
    .replace(/\/\*[\s\S]*?\*\//g, "")
    .replace(/\/\/[^\n]*/g, "");
}

export function extractGoPackageDecl(goSource: string): string | null {
  const stripped = stripGoComments(goSource);
  const m = /^\s*package\s+([A-Za-z_][A-Za-z0-9_]*)\b/m.exec(stripped);
  return m?.[1] ?? null;
}

export function extractHooGoPackageDirective(hooSource: string): string | null {
  const m = /^\s*\/\/\s*(?:go:package|@go-package)\s+([A-Za-z_][A-Za-z0-9_]*)\b/m.exec(hooSource);
  return m?.[1] ?? null;
}

export function resolveGoIntMode(sourceText: string, override?: GoIntMode): GoIntMode {
  if (override !== undefined) {
    return override;
  }
  if (/^\s*\/\/\s*(?:go:bigint|@go-bigint|go:int\s+big|@go-int\s+big)\b/m.test(sourceText)) {
    return "big";
  }
  return "fixed";
}

function sanitizeGoPackageIdent(raw: string): string {
  let clean = raw.toLowerCase().replace(/[^a-z0-9_]+/g, "_").replace(/^_+|_+$/g, "");
  if (!clean) {
    clean = "owlgen";
  }
  if (/^[0-9]/.test(clean)) {
    clean = `pkg_${clean}`;
  }
  if (GO_KEYWORDS.has(clean)) {
    clean = `${clean}_pkg`;
  }
  return clean;
}

function sanitizeFileSlug(filePath: string): string {
  const abs = path.resolve(filePath);
  const base = path.basename(abs).replace(/\.[^.]+$/, "");
  const suffix = abs.endsWith(".go") ? "_inline" : "_hoo";
  const clean = `${base}${suffix}`.replace(/[^A-Za-z0-9_]+/g, "_").replace(/^_+|_+$/g, "");
  return clean || "owl";
}

export function getHooGoOutPath(sourcePath: string): string {
  const abs = path.resolve(sourcePath);
  const dir = path.dirname(abs);
  if (abs.endsWith(".hoo")) {
    const stem = path.basename(abs, ".hoo");
    return path.join(dir, `${stem}_hoo.gen.go`);
  }
  if (abs.endsWith(".go")) {
    const stem = path.basename(abs, ".go");
    return path.join(dir, `${stem}_inline_hoo.gen.go`);
  }
  return path.join(dir, `${path.basename(abs)}_hoo.gen.go`);
}

export function shouldAutoSyncHooGo(hooFilePath: string, hooSource: string): boolean {
  if (extractHooGoPackageDirective(hooSource) !== null) {
    return true;
  }
  const abs = path.resolve(hooFilePath);
  const dir = path.dirname(abs);
  const outPath = getHooGoOutPath(abs);
  if (fs.existsSync(outPath)) {
    return true;
  }
  try {
    const entries = fs.readdirSync(dir);
    return entries.some((name) => name.endsWith(".go"));
  } catch {
    return false;
  }
}

function isGeneratedGoFilename(name: string): boolean {
  return name.endsWith("_hoo.gen.go") || name.endsWith("_inline_hoo.gen.go") || name === "hoo_inline.gen.go";
}

export function resolveGoPackageName(
  filePath: string,
  sourceText?: string,
  explicitPkg?: string,
): string {
  if (explicitPkg && explicitPkg.trim() !== "") {
    return sanitizeGoPackageIdent(explicitPkg.trim());
  }
  const abs = path.resolve(filePath);
  if (abs.endsWith(".go")) {
    const src = sourceText ?? (fs.existsSync(abs) ? fs.readFileSync(abs, "utf8") : "");
    const pkg = extractGoPackageDecl(src);
    if (pkg) return pkg;
    return "main";
  }

  const hooSrc = sourceText ?? (fs.existsSync(abs) ? fs.readFileSync(abs, "utf8") : "");
  const directive = extractHooGoPackageDirective(hooSrc);
  if (directive) {
    return sanitizeGoPackageIdent(directive);
  }

  const dir = path.dirname(abs);
  try {
    const files = fs
      .readdirSync(dir)
      .filter((f) => f.endsWith(".go") && !isGeneratedGoFilename(f))
      .sort((a, b) => {
        const aTest = a.endsWith("_test.go") ? 1 : 0;
        const bTest = b.endsWith("_test.go") ? 1 : 0;
        return aTest - bTest || a.localeCompare(b);
      });
    for (const f of files) {
      const content = fs.readFileSync(path.join(dir, f), "utf8");
      const pkg = extractGoPackageDecl(content);
      if (pkg) return pkg;
    }
  } catch {
    // Ignore directory read errors and fall back to folder name
  }

  return sanitizeGoPackageIdent(path.basename(dir));
}

function toGoExportedName(name: string): string {
  const cleaned = name.replace(/[^A-Za-z0-9_]+/g, "_");
  if (!cleaned) return "OwlItem";
  const first = cleaned[0]!;
  if (first >= "a" && first <= "z") {
    return first.toUpperCase() + cleaned.slice(1);
  }
  if (first >= "A" && first <= "Z") {
    return cleaned;
  }
  return `Owl_${cleaned}`;
}

function toGoPrivateName(name: string): string {
  const cleaned = name.replace(/[^A-Za-z0-9_]+/g, "_");
  if (!cleaned) return "v";
  const first = cleaned[0]!;
  if (first >= "A" && first <= "Z") {
    return first.toLowerCase() + cleaned.slice(1);
  }
  if ((first >= "a" && first <= "z") || first === "_") {
    return cleaned === "_" ? "v" : cleaned;
  }
  return `v_${cleaned}`;
}

function makeFreshLocal(
  preferred: string,
  usedNames: Set<string>,
  reservedGlobals: ReadonlySet<string>,
): string {
  let base = toGoPrivateName(preferred);
  if (GO_KEYWORDS.has(base) || reservedGlobals.has(base) || !/^[a-zA-Z_]/.test(base) || base === "_") {
    base = `v_${base === "_" ? "arg" : base}`;
  }
  let candidate = base;
  let n = 1;
  while (usedNames.has(candidate) || reservedGlobals.has(candidate) || GO_KEYWORDS.has(candidate)) {
    candidate = `${base}_${n}`;
    n += 1;
  }
  usedNames.add(candidate);
  return candidate;
}

function unwrapLamBody(body: CoreTerm, paramCount: number): CoreTerm {
  let cur = body;
  for (let i = 0; i < paramCount; i++) {
    if (cur.tag === "Lam") {
      cur = cur.body;
    }
  }
  return cur;
}

function isBoolTrueEqType(term: CoreTerm): CoreTerm | null {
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

interface CompileScopeSlot {
  readonly kind: "runtime" | "typeParam" | "erased";
  readonly goExpr: string;
  readonly rootLocal?: string;
  readonly valType: Value;
}

interface SharedGoFlags {
  needsReflect: boolean;
  needsBigMath: boolean;
  needsBigDeepEqual: boolean;
  needsNatAdd: boolean;
  needsNatSub: boolean;
  needsNatMul: boolean;
  needsNatDiv: boolean;
  needsNatMod: boolean;
  needsIntAdd: boolean;
  needsIntSub: boolean;
  needsIntMul: boolean;
  needsIntDiv: boolean;
  needsIntMod: boolean;
  needsIntNeg: boolean;
}

interface EmitState extends SharedGoFlags {
  readonly fileSlug: string;
  readonly intMode: GoIntMode;
  readonly globals: GlobalEnv;
  readonly enumDefs: ReadonlyMap<string, GlobalEnumDef>;
  readonly emittedDecls: ReadonlySet<string>;
  readonly reservedGlobals: ReadonlySet<string>;
  readonly usedScopeNames: Set<string>;
  readonly usedLocals: Set<string>;
}

function mergeFlags(dst: SharedGoFlags, src: SharedGoFlags): void {
  dst.needsReflect = dst.needsReflect || src.needsReflect;
  dst.needsBigMath = dst.needsBigMath || src.needsBigMath;
  dst.needsBigDeepEqual = dst.needsBigDeepEqual || src.needsBigDeepEqual;
  dst.needsNatAdd = dst.needsNatAdd || src.needsNatAdd;
  dst.needsNatSub = dst.needsNatSub || src.needsNatSub;
  dst.needsNatMul = dst.needsNatMul || src.needsNatMul;
  dst.needsNatDiv = dst.needsNatDiv || src.needsNatDiv;
  dst.needsNatMod = dst.needsNatMod || src.needsNatMod;
  dst.needsIntAdd = dst.needsIntAdd || src.needsIntAdd;
  dst.needsIntSub = dst.needsIntSub || src.needsIntSub;
  dst.needsIntMul = dst.needsIntMul || src.needsIntMul;
  dst.needsIntDiv = dst.needsIntDiv || src.needsIntDiv;
  dst.needsIntMod = dst.needsIntMod || src.needsIntMod;
  dst.needsIntNeg = dst.needsIntNeg || src.needsIntNeg;
}

function createEmptySharedFlags(): SharedGoFlags {
  return {
    needsReflect: false,
    needsBigMath: false,
    needsBigDeepEqual: false,
    needsNatAdd: false,
    needsNatSub: false,
    needsNatMul: false,
    needsNatDiv: false,
    needsNatMod: false,
    needsIntAdd: false,
    needsIntSub: false,
    needsIntMul: false,
    needsIntDiv: false,
    needsIntMod: false,
    needsIntNeg: false,
  };
}

function createEmitState(
  fileSlug: string,
  intMode: GoIntMode,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  emittedDecls: ReadonlySet<string>,
  reservedGlobals: ReadonlySet<string>,
  usedScopeNames: Set<string>,
): EmitState {
  return {
    fileSlug,
    intMode,
    globals,
    enumDefs,
    emittedDecls,
    reservedGlobals,
    usedScopeNames,
    usedLocals: new Set(),
    ...createEmptySharedFlags(),
  };
}

function resolveGoEnumDef(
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

function unwrapEnumTypeArgs(
  term: CoreTerm,
): { readonly enumName: string; readonly typeArgs: ReadonlyArray<CoreTerm> } | null {
  if (term.tag === "EnumType") {
    return { enumName: term.enumName, typeArgs: term.typeArgs ?? [] };
  }
  if (term.tag === "App") {
    const { head, args } = flattenAppSpine(term);
    if (head.tag === "Global") {
      return { enumName: head.name, typeArgs: args };
    }
  }
  return null;
}

function mentionsVarIndexGo(term: CoreTerm, varIdx: number): boolean {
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
      return mentionsVarIndexGo(term.domain, varIdx) || mentionsVarIndexGo(term.codomain, varIdx + 1);
    case "Lam":
      return mentionsVarIndexGo(term.domain, varIdx) || mentionsVarIndexGo(term.body, varIdx + 1);
    case "App":
      return mentionsVarIndexGo(term.fn, varIdx) || mentionsVarIndexGo(term.arg, varIdx);
    case "Let":
      return (
        mentionsVarIndexGo(term.ty, varIdx) ||
        mentionsVarIndexGo(term.val, varIdx) ||
        mentionsVarIndexGo(term.body, varIdx + 1)
      );
    case "If":
      return (
        mentionsVarIndexGo(term.cond, varIdx) ||
        mentionsVarIndexGo(term.thenBranch, varIdx) ||
        mentionsVarIndexGo(term.elseBranch, varIdx)
      );
    case "RecordType":
      return term.fields.some((f, j) => mentionsVarIndexGo(f.ty, varIdx + j));
    case "RecordLit":
      return term.fields.some((f) => !f.erased && mentionsVarIndexGo(f.val, varIdx));
    case "Field":
      return mentionsVarIndexGo(term.target, varIdx);
    case "EnumType":
      return term.typeArgs?.some((a) => mentionsVarIndexGo(a, varIdx)) ?? false;
    case "EnumVal":
      return term.fields.some((f) => !f.erased && mentionsVarIndexGo(f.val, varIdx));
    case "Match":
      return (
        mentionsVarIndexGo(term.scrutinee, varIdx) ||
        term.cases.some((c) => mentionsVarIndexGo(c.body, varIdx + c.bindings.length))
      );
    case "Unary":
      return mentionsVarIndexGo(term.expr, varIdx);
    case "Bin":
      return mentionsVarIndexGo(term.left, varIdx) || mentionsVarIndexGo(term.right, varIdx);
    case "EqType":
      return (
        mentionsVarIndexGo(term.ty, varIdx) ||
        mentionsVarIndexGo(term.left, varIdx) ||
        mentionsVarIndexGo(term.right, varIdx)
      );
  }
}

function isErasedValue(val: Value, enumDefs: ReadonlyMap<string, GlobalEnumDef>): boolean {
  if (val.tag === "VSort" || val.tag === "VEqType" || val.tag === "VProof") {
    return true;
  }
  if (val.tag === "VEnumType") {
    const ed = enumDefs.get(val.enumId ?? val.enumName) ?? enumDefs.get(val.enumName);
    return Boolean(val.isProp || (ed && ed.sortLevel === 0));
  }
  return false;
}

interface EnumRuntimeArgInfo {
  readonly pos: number;
  readonly name: string;
  readonly methodName: string;
  readonly goTy: string;
}

function getEnumRuntimeValueArgs(
  ed: GlobalEnumDef,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  localTypeNames: ReadonlyMap<number, string>,
  emittedDecls: ReadonlySet<string>,
  intMode: GoIntMode,
): EnumRuntimeArgInfo[] {
  const out: EnumRuntimeArgInfo[] = [];
  const env: Value[] = [];
  const allBinders = [...ed.params, ...ed.indices];
  let methodIdx = 0;
  for (let i = 0; i < allBinders.length; i++) {
    const b = allBinders[i]!;
    const domVal = evalCore(env, globals, b.ty);
    if (b.ty.tag !== "Sort" && domVal.tag !== "VSort" && !isErasedValue(domVal, enumDefs)) {
      const goTy = renderCoreToGoType(b.ty, env, localTypeNames, emittedDecls, globals, enumDefs, intMode);
      out.push({
        pos: i,
        name: b.name,
        methodName: `_owlTypeArg${methodIdx}`,
        goTy,
      });
      methodIdx += 1;
    }
    env.push(makeNeutralVar(i, b.name, domVal));
  }
  return out;
}

function markSlotUsed(slot: CompileScopeSlot | undefined, state: EmitState): void {
  if (slot?.rootLocal) {
    state.usedLocals.add(slot.rootLocal);
  }
}

function getEnumSortParamIndices(ed: GlobalEnumDef | undefined): number[] {
  if (!ed) return [];
  const indices: number[] = [];
  for (let i = 0; i < ed.params.length; i++) {
    if (ed.params[i]!.ty.tag === "Sort") {
      indices.push(i);
    }
  }
  return indices;
}

function renderValueToGoType(
  val: Value,
  localTypeNames: ReadonlyMap<number, string>,
  knownAliases: ReadonlySet<string>,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  depth = 0,
  intMode: GoIntMode = "fixed",
): string {
  switch (val.tag) {
    case "VPrimType":
      switch (val.kind) {
        case "Nat":
          return intMode === "big" ? "*big.Int" : "uint64";
        case "Int":
          return intMode === "big" ? "*big.Int" : "int64";
        case "Bool":
          return "bool";
        case "String":
          return "string";
        case "Unit":
          return "struct{}";
      }
    case "VSort":
      return "struct{}";
    case "VEqType":
      return "struct{}";
    case "VRecordType": {
      const fields: Array<{ readonly name: string; readonly ty: Value }> = [];
      const evalEnv = [...val.env];
      for (let i = 0; i < val.fields.length; i++) {
        const f = val.fields[i]!;
        const fVal = evalCore(evalEnv, val.globals, f.ty);
        if (!f.isProp && fVal.tag !== "VEqType" && fVal.tag !== "VSort") {
          fields.push({ name: f.name, ty: fVal });
        }
        evalEnv.push(makeNeutralVar(depth + i, f.name, fVal));
      }
      if (fields.length === 0) {
        return "struct{}";
      }
      const fieldStrs = fields.map(
        (f, idx) =>
          `${toGoExportedName(f.name)} ${renderValueToGoType(f.ty, localTypeNames, knownAliases, enumDefs, depth + idx + 1, intMode)}`,
      );
      return `struct { ${fieldStrs.join("; ")} }`;
    }
    case "VEnumType": {
      const ed = enumDefs.get(val.enumName);
      if (ed && ed.sortLevel === 0) {
        return "struct{}";
      }
      const goName = toGoExportedName(val.enumName);
      const sortIndices = ed ? getEnumSortParamIndices(ed) : [];
      const args = sortIndices
        .filter((idx) => idx < val.typeArgs.length)
        .map((idx) =>
          renderValueToGoType(val.typeArgs[idx]!, localTypeNames, knownAliases, enumDefs, depth, intMode),
        );
      return args.length > 0 ? `${goName}[${args.join(", ")}]` : goName;
    }
    case "VPi": {
      const isPropOrSort = val.domain.tag === "VSort" || val.domain.tag === "VEqType";
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      const codVal = applyClosure(val.codomain, fresh);
      const codGo = renderValueToGoType(codVal, localTypeNames, knownAliases, enumDefs, depth + 1, intMode);
      if (isPropOrSort) {
        return codGo;
      }
      const domGo = renderValueToGoType(val.domain, localTypeNames, knownAliases, enumDefs, depth, intMode);
      return `func(${domGo}) ${codGo}`;
    }
    case "VNeutral": {
      if (val.neu.tag === "NVar") {
        const mapped = localTypeNames.get(val.neu.level);
        if (mapped) return mapped;
      }
      if (val.neu.tag === "NGlobal" && knownAliases.has(val.neu.name)) {
        return toGoExportedName(val.neu.name);
      }
      return "any";
    }
    default:
      return "any";
  }
}

function renderCoreToGoType(
  term: CoreTerm,
  env: ReadonlyArray<Value>,
  localTypeNames: ReadonlyMap<number, string>,
  knownAliases: ReadonlySet<string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  intMode: GoIntMode = "fixed",
): string {
  if (term.tag === "Global") {
    const entry = globals.get(term.name);
    if (entry?.tag === "TypeAlias" && knownAliases.has(entry.name)) {
      return toGoExportedName(entry.name);
    }
  }
  if (term.tag === "App") {
    const { head, args } = flattenAppSpine(term);
    if (head.tag === "Global") {
      const entry = globals.get(head.name);
      if (entry?.tag === "TypeAlias" && knownAliases.has(entry.name)) {
        const goName = toGoExportedName(entry.name);
        const typeArgs = renderAliasAppTypeArgs(
          entry,
          args,
          env,
          localTypeNames,
          knownAliases,
          globals,
          enumDefs,
          intMode,
        );
        return typeArgs.length > 0 ? `${goName}[${typeArgs.join(", ")}]` : goName;
      }
    }
  }
  if (term.tag === "EnumType") {
    const ed = enumDefs.get(term.enumName);
    if (ed && ed.sortLevel === 0) {
      return "struct{}";
    }
    const goName = toGoExportedName(term.enumName);
    const args = term.typeArgs ?? [];
    const sortIndices = ed ? getEnumSortParamIndices(ed) : [];
    const renderedArgs = sortIndices
      .filter((idx) => idx < args.length)
      .map((idx) =>
        renderCoreToGoType(args[idx]!, env, localTypeNames, knownAliases, globals, enumDefs, intMode),
      );
    return renderedArgs.length > 0 ? `${goName}[${renderedArgs.join(", ")}]` : goName;
  }
  if (term.tag === "Var") {
    const val = env[env.length - 1 - term.index];
    if (val?.tag === "VNeutral" && val.neu.tag === "NVar") {
      const mapped = localTypeNames.get(val.neu.level);
      if (mapped) return mapped;
    }
  }
  const v = evalCore(env, globals, term);
  return renderValueToGoType(v, localTypeNames, knownAliases, enumDefs, env.length, intMode);
}

function flattenAppSpine(term: CoreTerm): { head: CoreTerm; args: CoreTerm[] } {
  const args: CoreTerm[] = [];
  let cur: CoreTerm = term;
  while (cur.tag === "App") {
    args.push(cur.arg);
    cur = cur.fn;
  }
  args.reverse();
  return { head: cur, args };
}

function renderAliasAppTypeArgs(
  alias: GlobalTypeDef,
  args: ReadonlyArray<CoreTerm>,
  env: ReadonlyArray<Value>,
  localTypeNames: ReadonlyMap<number, string>,
  knownAliases: ReadonlySet<string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  intMode: GoIntMode = "fixed",
): string[] {
  if (!alias.fullTerm) return [];
  const sortIndices: number[] = [];
  let cur: CoreTerm = alias.fullTerm;
  let i = 0;
  while (cur.tag === "Lam") {
    if (cur.domain.tag === "Sort") {
      sortIndices.push(i);
    }
    cur = cur.body;
    i += 1;
  }
  return sortIndices
    .filter((idx) => idx < args.length)
    .map((idx) => renderCoreToGoType(args[idx]!, env, localTypeNames, knownAliases, globals, enumDefs, intMode));
}

function isComparableValue(
  val: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  intMode: GoIntMode = "fixed",
  visited = new Set<string>(),
): boolean {
  switch (val.tag) {
    case "VPrimType":
      if (intMode === "big" && (val.kind === "Nat" || val.kind === "Int")) {
        return false;
      }
      return true;
    case "VRecordType": {
      const evalEnv = [...val.env];
      for (let i = 0; i < val.fields.length; i++) {
        const f = val.fields[i]!;
        const fVal = evalCore(evalEnv, val.globals, f.ty);
        if (!f.isProp && fVal.tag !== "VEqType" && fVal.tag !== "VSort") {
          if (!isComparableValue(fVal, val.globals, enumDefs, intMode, visited)) {
            return false;
          }
        }
        evalEnv.push(makeNeutralVar(envLengthOr(evalEnv.length), f.name, fVal));
      }
      return true;
    }
    case "VEnumType": {
      if (visited.has(val.enumName)) return true;
      const ed = enumDefs.get(val.enumName);
      if (!ed) return false;
      const sortIndices = getEnumSortParamIndices(ed);
      for (const idx of sortIndices) {
        const ta = val.typeArgs[idx];
        if (!ta || !isComparableValue(ta, globals, enumDefs, intMode, visited)) {
          return false;
        }
      }
      visited.add(val.enumName);
      for (const v of ed.variants) {
        const envSlice = val.typeArgs.slice(0, ed.params.length);
        for (const f of v.fields) {
          const fVal = evalCore(envSlice, globals, f.ty);
          if (!f.implicit && !f.isProp && fVal.tag !== "VEqType" && fVal.tag !== "VSort") {
            if (!isComparableValue(fVal, globals, enumDefs, intMode, visited)) {
              return false;
            }
          }
          envSlice.push(makeNeutralVar(envSlice.length, f.name, fVal));
        }
      }
      return true;
    }
    default:
      return false;
  }
}

function envLengthOr(len: number): number {
  return len;
}

function inferCoreValue(
  term: CoreTerm,
  env: ReadonlyArray<Value>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): Value | null {
  try {
    switch (term.tag) {
      case "Var":
        return env[env.length - 1 - term.index] ?? null;
      case "Global": {
        const g = globals.get(term.name);
        if (!g) return null;
        if (g.tag === "Fn") {
          return evalCore([], g.moduleGlobals ?? globals, g.fullType);
        }
        if (g.tag === "TypeAlias") {
          return g.ty;
        }
        return null;
      }
      case "Sort":
      case "PrimType":
      case "RecordType":
      case "EnumType":
      case "EqType":
        return { tag: "VSort", level: 1 };
      case "Lit":
        return { tag: "VPrimType", kind: term.lit.tag };
      case "If":
        return inferCoreValue(term.thenBranch, env, globals, enumDefs);
      case "Let": {
        const vTy = inferCoreValue(term.val, env, globals, enumDefs) ?? evalCore(env, globals, term.ty);
        return inferCoreValue(
          term.body,
          [...env, makeNeutralVar(env.length, term.name, vTy)],
          globals,
          enumDefs,
        );
      }
      case "Unary":
        return term.op === "!" ? { tag: "VPrimType", kind: "Bool" } : inferCoreValue(term.expr, env, globals, enumDefs);
      case "Bin":
        if (term.op === "+" || term.op === "-" || term.op === "*" || term.op === "/" || term.op === "%") {
          return {
            tag: "VPrimType",
            kind:
              term.domainKind === "Nat" || term.domainKind === "Int" || term.domainKind === "String"
                ? term.domainKind
                : "Nat",
          };
        }
        return { tag: "VPrimType", kind: "Bool" };
      case "Field": {
        const targetTy = inferCoreValue(term.target, env, globals, enumDefs);
        if (targetTy?.tag === "VRecordType") {
          const evalEnv = [...targetTy.env];
          for (let i = 0; i < targetTy.fields.length; i++) {
            const f = targetTy.fields[i]!;
            const fVal = evalCore(evalEnv, targetTy.globals, f.ty);
            if (f.name === term.field) {
              return fVal;
            }
            evalEnv.push(makeNeutralVar(evalEnv.length, f.name, fVal));
          }
        }
        return null;
      }
      case "EnumVal":
        return {
          tag: "VEnumType",
          enumName: term.enumName,
          typeArgs: (term.typeArgs ?? []).map((a) => evalCore(env, globals, a)),
        };
      case "Match": {
        for (const c of term.cases) {
          if (c.body.tag === "Proof" && c.body.kind === "Absurd") continue;
          const ed = enumDefs.get(term.enumName);
          const v = ed?.variants.find((vr) => vr.name === c.variant);
          const ext = [...env];
          if (term.enumName === "Nat" && c.variant === "Succ") {
            ext.push(makeNeutralVar(ext.length, c.bindings[0] ?? "k", { tag: "VPrimType", kind: "Nat" }));
          } else if (v) {
            const taVals = (term.typeArgs ?? []).map((a) => evalCore(env, globals, a));
            const fEnv = ed ? taVals.slice(0, ed.params.length) : [];
            for (const f of v.fields) {
              const ft = evalCore(fEnv, globals, f.ty);
              const fresh = makeNeutralVar(ext.length, f.name, ft);
              fEnv.push(fresh);
              ext.push(fresh);
            }
          }
          const res = inferCoreValue(c.body, ext, globals, enumDefs);
          if (res) return res;
        }
        return null;
      }
      case "App": {
        const { head, args } = flattenAppSpine(term);
        if (head.tag === "Global") {
          const g = globals.get(head.name);
          if (g?.tag === "Fn") {
            const fnGlobals = g.moduleGlobals ?? globals;
            const pEnv: Value[] = [];
            for (let i = 0; i < g.params.length && i < args.length; i++) {
              const p = g.params[i]!;
              if (p.ty.tag === "Sort") {
                pEnv.push(evalCore(env, globals, args[i]!));
              } else {
                const pTy = evalCore(pEnv, fnGlobals, p.ty);
                pEnv.push(makeNeutralVar(i, p.name, pTy));
              }
            }
            if (args.length === g.params.length) {
              return evalCore(pEnv, fnGlobals, g.retType);
            }
          }
        }
        return null;
      }
      case "RecordLit":
        return null;
      default:
        return null;
    }
  } catch {
    return null;
  }
}

function resolveRecordTargetAlias(
  expectedType: CoreTerm | undefined,
  env: ReadonlyArray<CompileScopeSlot>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  localTypeNames: ReadonlyMap<number, string>,
  knownAliases: ReadonlySet<string>,
  intMode: GoIntMode = "fixed",
): { readonly structExpr: string; readonly recordType: CoreTerm | null; readonly valueType: Value | null } | null {
  if (!expectedType) return null;
  const valEnv = env.map((s) => s.valType);
  if (expectedType.tag === "Global") {
    const entry = globals.get(expectedType.name);
    if (entry?.tag === "TypeAlias" && knownAliases.has(entry.name) && entry.value.tag === "VRecordType") {
      return {
        structExpr: toGoExportedName(entry.name),
        recordType: entry.fullTerm ?? null,
        valueType: entry.value,
      };
    }
  }
  if (expectedType.tag === "App") {
    const { head, args } = flattenAppSpine(expectedType);
    if (head.tag === "Global") {
      const entry = globals.get(head.name);
      if (entry?.tag === "TypeAlias" && knownAliases.has(entry.name) && entry.fullTerm) {
        const goName = toGoExportedName(entry.name);
        const typeArgs = renderAliasAppTypeArgs(
          entry,
          args,
          valEnv,
          localTypeNames,
          knownAliases,
          globals,
          enumDefs,
          intMode,
        );
        const structExpr = typeArgs.length > 0 ? `${goName}[${typeArgs.join(", ")}]` : goName;
        const appliedVal = evalCore(valEnv, globals, expectedType);
        return {
          structExpr,
          recordType: null,
          valueType: appliedVal,
        };
      }
    }
  }
  const ev = evalCore(valEnv, globals, expectedType);
  if (ev.tag === "VRecordType") {
    return {
      structExpr: renderValueToGoType(ev, localTypeNames, knownAliases, enumDefs, env.length, intMode),
      recordType: null,
      valueType: ev,
    };
  }
  return null;
}

function getRecordFieldExpectedTypes(
  valType: Value | null,
): ReadonlyMap<string, { readonly value: Value; readonly env: Value[] }> {
  const out = new Map<string, { readonly value: Value; readonly env: Value[] }>();
  if (!valType || valType.tag !== "VRecordType") {
    return out;
  }
  const evalEnv = [...valType.env];
  for (let i = 0; i < valType.fields.length; i++) {
    const f = valType.fields[i]!;
    const fVal = evalCore(evalEnv, valType.globals, f.ty);
    out.set(f.name, { value: fVal, env: [...evalEnv] });
    evalEnv.push(makeNeutralVar(evalEnv.length, f.name, fVal));
  }
  return out;
}

function compileExpr(
  term: CoreTerm,
  env: ReadonlyArray<CompileScopeSlot>,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
  expectedType?: CoreTerm,
  expectedGoType?: string,
): string {
  const valEnv = env.map((s) => s.valType);

  switch (term.tag) {
    case "Var": {
      const idx = env.length - 1 - term.index;
      const slot = env[idx];
      if (!slot || slot.kind === "erased") {
        return "struct{}{}";
      }
      markSlotUsed(slot, state);
      return slot.goExpr;
    }

    case "Global": {
      const entry = state.globals.get(term.name);
      if (entry?.tag === "Fn") {
        const canonical = entry.name;
        const hasProps = entry.params.some((p) => p.isProp);
        const goName = hasProps ? `_owl_${toGoPrivateName(canonical)}` : toGoExportedName(canonical);
        const runtimeArgCount = entry.params.filter(
          (p) => p.ty.tag !== "Sort" && !p.isProp && !p.implicit,
        ).length;
        if (entry.params.length === 0 || runtimeArgCount === 0) {
          return `${goName}()`;
        }
        return goName;
      }
      return "struct{}{}";
    }

    case "Sort":
    case "PrimType":
    case "Pi":
    case "RecordType":
    case "EnumType":
    case "EqType":
    case "Refl":
      return "struct{}{}";

    case "Proof":
      if (term.kind === "Absurd") {
        const retTy =
          expectedGoType ??
          (expectedType
            ? renderCoreToGoType(
                expectedType,
                valEnv,
                localTypeNames,
                state.emittedDecls,
                state.globals,
                state.enumDefs,
              )
            : "any");
        return `func() ${retTy} { panic("unreachable absurd branch") }()`;
      }
      return "struct{}{}";

    case "Lit":
      switch (term.lit.tag) {
        case "Nat":
        case "Int":
          if (state.intMode === "big") {
            state.needsBigMath = true;
            const v = term.lit.value;
            if (v >= -9223372036854775808n && v <= 9223372036854775807n) {
              return `big.NewInt(${v.toString()})`;
            }
            return `_owlBigLit_${state.fileSlug}(${JSON.stringify(v.toString())})`;
          }
          return term.lit.tag === "Nat"
            ? `uint64(${term.lit.value.toString()})`
            : `int64(${term.lit.value.toString()})`;
        case "Bool":
          return term.lit.value ? "true" : "false";
        case "String":
          return JSON.stringify(term.lit.value);
        case "Unit":
          return "struct{}{}";
      }

    case "Unary": {
      const inner = compileExpr(term.expr, env, state, localTypeNames);
      if (term.op === "!") {
        return `!(${inner})`;
      }
      if (state.intMode === "big") {
        state.needsBigMath = true;
        return `_owlBigNeg_${state.fileSlug}(${inner})`;
      }
      state.needsIntNeg = true;
      return `_owlIntNeg_${state.fileSlug}(${inner})`;
    }

    case "Bin": {
      const l = compileExpr(term.left, env, state, localTypeNames);
      const r = compileExpr(term.right, env, state, localTypeNames);
      if (state.intMode === "big" && term.domainKind !== "String") {
        switch (term.op) {
          case "+":
            state.needsBigMath = true;
            return `_owlBigAdd_${state.fileSlug}(${l}, ${r})`;
          case "-":
            state.needsBigMath = true;
            return term.domainKind === "Nat"
              ? `_owlBigNatSub_${state.fileSlug}(${l}, ${r})`
              : `_owlBigSub_${state.fileSlug}(${l}, ${r})`;
          case "*":
            state.needsBigMath = true;
            return `_owlBigMul_${state.fileSlug}(${l}, ${r})`;
          case "/":
            state.needsBigMath = true;
            return `_owlBigDiv_${state.fileSlug}(${l}, ${r})`;
          case "%":
            state.needsBigMath = true;
            return `_owlBigMod_${state.fileSlug}(${l}, ${r})`;
          case "<":
          case "<=":
          case ">":
          case ">=":
            state.needsBigMath = true;
            return `(_owlBigCmp_${state.fileSlug}(${l}, ${r}) ${term.op} 0)`;
        }
      }
      switch (term.op) {
        case "+":
          if (term.domainKind === "String") {
            return `(${l} + ${r})`;
          }
          if (term.domainKind === "Int") {
            state.needsIntAdd = true;
            return `_owlIntAdd_${state.fileSlug}(${l}, ${r})`;
          }
          state.needsNatAdd = true;
          return `_owlNatAdd_${state.fileSlug}(${l}, ${r})`;
        case "*":
          if (term.domainKind === "Int") {
            state.needsIntMul = true;
            return `_owlIntMul_${state.fileSlug}(${l}, ${r})`;
          }
          state.needsNatMul = true;
          return `_owlNatMul_${state.fileSlug}(${l}, ${r})`;
        case "/":
          if (term.domainKind === "Int") {
            state.needsIntDiv = true;
            return `_owlIntDiv_${state.fileSlug}(${l}, ${r})`;
          }
          state.needsNatDiv = true;
          return `_owlNatDiv_${state.fileSlug}(${l}, ${r})`;
        case "%":
          if (term.domainKind === "Int") {
            state.needsIntMod = true;
            return `_owlIntMod_${state.fileSlug}(${l}, ${r})`;
          }
          state.needsNatMod = true;
          return `_owlNatMod_${state.fileSlug}(${l}, ${r})`;
        case "<":
        case "<=":
        case ">":
        case ">=":
        case "&&":
        case "||":
          return `(${l} ${term.op} ${r})`;
        case "-":
          if (term.domainKind === "Nat") {
            state.needsNatSub = true;
            return `_owlNatSub_${state.fileSlug}(${l}, ${r})`;
          }
          state.needsIntSub = true;
          return `_owlIntSub_${state.fileSlug}(${l}, ${r})`;
        case "==":
        case "!=": {
          const lVal = inferCoreValue(term.left, valEnv, state.globals, state.enumDefs);
          if (
            state.intMode === "big" &&
            lVal?.tag === "VPrimType" &&
            (lVal.kind === "Nat" || lVal.kind === "Int")
          ) {
            state.needsBigMath = true;
            return `(_owlBigCmp_${state.fileSlug}(${l}, ${r}) ${term.op} 0)`;
          }
          const comparable = lVal !== null && isComparableValue(lVal, state.globals, state.enumDefs, state.intMode);
          if (comparable) {
            return `(${l} ${term.op} ${r})`;
          }
          if (state.intMode === "big") {
            state.needsBigDeepEqual = true;
            const eq = `_owlBigDeepEqual_${state.fileSlug}(${l}, ${r})`;
            return term.op === "==" ? eq : `!(${eq})`;
          }
          state.needsReflect = true;
          const eq = `reflect.DeepEqual(${l}, ${r})`;
          return term.op === "==" ? eq : `!(${eq})`;
        }
      }
    }

    case "Field": {
      const target = compileExpr(term.target, env, state, localTypeNames);
      return `${target}.${toGoExportedName(term.field)}`;
    }

    case "RecordLit": {
      const resolvedAlias = resolveRecordTargetAlias(
        expectedType,
        env,
        state.globals,
        state.enumDefs,
        localTypeNames,
        state.emittedDecls,
        state.intMode,
      );
      const fieldExpected = getRecordFieldExpectedTypes(resolvedAlias?.valueType ?? null);
      const activeFields = term.fields.filter((f) => !f.erased);
      if (activeFields.length === 0) {
        return resolvedAlias?.structExpr ? `${resolvedAlias.structExpr}{}` : "struct{}{}";
      }

      const structHeader =
        resolvedAlias?.structExpr ??
        (() => {
          const defs = activeFields.map((f) => {
            const fVal = inferCoreValue(f.val, valEnv, state.globals, state.enumDefs);
            const fGo = fVal
              ? renderValueToGoType(fVal, localTypeNames, state.emittedDecls, state.enumDefs, env.length, state.intMode)
              : "any";
            return `${toGoExportedName(f.name)} ${fGo}`;
          });
          return `struct { ${defs.join("; ")} }`;
        })();

      const inits = activeFields.map((f) => {
        const fInfo = fieldExpected.get(f.name);
        const fExpectedGo = fInfo
          ? renderValueToGoType(
              fInfo.value,
              localTypeNames,
              state.emittedDecls,
              state.enumDefs,
              env.length,
              state.intMode,
            )
          : undefined;
        const valExpr = compileExpr(
          f.val,
          env,
          state,
          localTypeNames,
          undefined,
          fExpectedGo,
        );
        return `${toGoExportedName(f.name)}: ${valExpr}`;
      });
      return `${structHeader}{${inits.join(", ")}}`;
    }

    case "EnumVal": {
      const ed = state.enumDefs.get(term.enumName);
      if (ed && ed.sortLevel === 0) {
        return "struct{}{}";
      }
      const goStruct = `${toGoExportedName(term.enumName)}${toGoExportedName(term.variant)}`;
      const sortIndices = getEnumSortParamIndices(ed);
      const rawTypeArgs = term.typeArgs ?? [];
      const renderedTps = sortIndices
        .filter((idx) => idx < rawTypeArgs.length)
        .map((idx) =>
          renderCoreToGoType(
            rawTypeArgs[idx]!,
            valEnv,
            localTypeNames,
            state.emittedDecls,
            state.globals,
            state.enumDefs,
            state.intMode,
          ),
        );
      const tpClause = renderedTps.length > 0 ? `[${renderedTps.join(", ")}]` : "";
      const activeFields = term.fields.filter((f) => !f.erased);
      const inits = activeFields.map((f) => {
        const valExpr = compileExpr(f.val, env, state, localTypeNames);
        return `${toGoExportedName(f.name)}: ${valExpr}`;
      });
      return `${goStruct}${tpClause}{${inits.join(", ")}}`;
    }

    case "App": {
      const { head, args } = flattenAppSpine(term);
      // Direct optimization for elaborated enum constructors: Lam(..., EnumVal(...)) applied to args
      if (head.tag === "Lam") {
        let cur: CoreTerm = head;
        const lamParams: string[] = [];
        let validLam = true;
        while (lamParams.length < args.length) {
          if (cur.tag !== "Lam") {
            validLam = false;
            break;
          }
          lamParams.push(cur.name);
          cur = cur.body;
        }
        if (validLam && cur.tag === "EnumVal") {
          const extEnv: CompileScopeSlot[] = [...env];
          for (let i = 0; i < args.length; i++) {
            const argCore = args[i]!;
            const argTy = inferCoreValue(argCore, valEnv, state.globals, state.enumDefs) ?? {
              tag: "VSort",
              level: 1,
            };
            const isErased =
              argCore.tag === "Sort" ||
              argCore.tag === "EqType" ||
              argCore.tag === "Refl" ||
              argCore.tag === "Proof" ||
              argTy.tag === "VSort" ||
              argTy.tag === "VEqType";
            if (isErased) {
              extEnv.push({
                kind: "erased",
                goExpr: "struct{}{}",
                valType: argTy,
              });
            } else {
              const argGo = compileExpr(argCore, env, state, localTypeNames);
              extEnv.push({
                kind: "runtime",
                goExpr: argGo,
                valType: argTy,
              });
            }
          }
          return compileExpr(cur, extEnv, state, localTypeNames, expectedType, expectedGoType);
        }
      }
      if (head.tag === "Global") {
        const entry = state.globals.get(head.name);
        if (entry?.tag === "Law") {
          return "struct{}{}";
        }
        if (entry?.tag === "Fn") {
          const fnGlobals = entry.moduleGlobals ?? state.globals;
          const classified = classifyFnParamsForGo(entry, fnGlobals, state.enumDefs, state.intMode);
          const hasProps = entry.params.some((p) => p.isProp);
          const calleeGoName = hasProps
            ? `_owl_${toGoPrivateName(entry.name)}`
            : toGoExportedName(entry.name);
          const sortArgs: string[] = [];
          const dataArgs: string[] = [];
          const pEnv: Value[] = [];
          for (let i = 0; i < entry.params.length && i < args.length; i++) {
            const p = entry.params[i]!;
            const argCore = args[i]!;
            if (p.ty.tag === "Sort") {
              sortArgs.push(
                renderCoreToGoType(
                  argCore,
                  valEnv,
                  localTypeNames,
                  state.emittedDecls,
                  state.globals,
                  state.enumDefs,
                  state.intMode,
                ),
              );
              pEnv.push(evalCore(valEnv, state.globals, argCore));
            } else if (
              p.isProp ||
              (p.implicit && !classified.promotedImplicits.has(i)) ||
              isErasedValue(evalCore(pEnv, fnGlobals, p.ty), state.enumDefs)
            ) {
              const pTy = evalCore(pEnv, fnGlobals, p.ty);
              pEnv.push(makeNeutralVar(i, p.name, pTy));
            } else {
              const pTy = evalCore(pEnv, fnGlobals, p.ty);
              const argGo = compileExpr(argCore, env, state, localTypeNames, p.ty);
              dataArgs.push(argGo);
              pEnv.push(makeNeutralVar(i, p.name, pTy));
            }
          }
          if (args.length === entry.params.length) {
            const tpClause = sortArgs.length > 0 ? `[${sortArgs.join(", ")}]` : "";
            return `${calleeGoName}${tpClause}(${dataArgs.join(", ")})`;
          }
        }
      }
      let curExpr = compileExpr(head, env, state, localTypeNames);
      for (const a of args) {
        if (a.tag === "Sort" || a.tag === "EqType" || a.tag === "Refl" || a.tag === "Proof") {
          continue;
        }
        const aTy = inferCoreValue(a, valEnv, state.globals, state.enumDefs);
        if (aTy && isErasedValue(aTy, state.enumDefs)) {
          continue;
        }
        curExpr = `${curExpr}(${compileExpr(a, env, state, localTypeNames)})`;
      }
      return curExpr;
    }

    case "Lam": {
      const domVal = evalCore(valEnv, state.globals, term.domain);
      const isErased = domVal.tag === "VSort" || domVal.tag === "VEqType";
      if (isErased) {
        const nextSlot: CompileScopeSlot = {
          kind: "erased",
          goExpr: "struct{}{}",
          valType: makeNeutralVar(env.length, term.name, domVal),
        };
        return compileExpr(term.body, [...env, nextSlot], state, localTypeNames, expectedType, expectedGoType);
      }
      const pName = makeFreshLocal(term.name, state.usedScopeNames, state.reservedGlobals);
      const domGo = renderValueToGoType(domVal, localTypeNames, state.emittedDecls, state.enumDefs, env.length, state.intMode);
      const nextSlot: CompileScopeSlot = {
        kind: "runtime",
        goExpr: pName,
        rootLocal: pName,
        valType: makeNeutralVar(env.length, term.name, domVal),
      };
      const bodyTy = inferCoreValue(
        term.body,
        [...valEnv, nextSlot.valType],
        state.globals,
        state.enumDefs,
      );
      const retGo = bodyTy
        ? renderValueToGoType(bodyTy, localTypeNames, state.emittedDecls, state.enumDefs, env.length + 1, state.intMode)
        : "any";
      const bodyLines = compileReturnLines(
        term.body,
        [...env, nextSlot],
        state,
        localTypeNames,
        "  ",
        undefined,
        retGo,
      );
      if (!state.usedLocals.has(pName)) {
        bodyLines.unshift(`  _ = ${pName}`);
      }
      return `func(${pName} ${domGo}) ${retGo} {\n${bodyLines.join("\n")}\n}`;
    }

    case "Let":
    case "If":
    case "Match": {
      const retTy =
        expectedGoType ??
        (expectedType
          ? renderCoreToGoType(
              expectedType,
              valEnv,
              localTypeNames,
              state.emittedDecls,
              state.globals,
              state.enumDefs,
              state.intMode,
            )
          : (() => {
              const inf = inferCoreValue(term, valEnv, state.globals, state.enumDefs);
              return inf
                ? renderValueToGoType(inf, localTypeNames, state.emittedDecls, state.enumDefs, env.length, state.intMode)
                : "any";
            })());
      const bodyLines = compileReturnLines(
        term,
        env,
        state,
        localTypeNames,
        "  ",
        expectedType,
        retTy,
      );
      return `func() ${retTy} {\n${bodyLines.join("\n")}\n}()`;
    }
  }
}

function compileReturnLines(
  term: CoreTerm,
  env: ReadonlyArray<CompileScopeSlot>,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
  indent: string,
  expectedType: CoreTerm | undefined,
  retGoType: string,
): string[] {
  const valEnv = env.map((s) => s.valType);

  switch (term.tag) {
    case "Let": {
      const tyVal = evalCore(valEnv, state.globals, term.ty);
      if (tyVal.tag === "VSort" || tyVal.tag === "VEqType") {
        const slot: CompileScopeSlot = {
          kind: "erased",
          goExpr: "struct{}{}",
          valType: tyVal,
        };
        return compileReturnLines(
          term.body,
          [...env, slot],
          state,
          localTypeNames,
          indent,
          expectedType,
          retGoType,
        );
      }
      const varName = makeFreshLocal(term.name, state.usedScopeNames, state.reservedGlobals);
      const valGoTy = renderCoreToGoType(
        term.ty,
        valEnv,
        localTypeNames,
        state.emittedDecls,
        state.globals,
        state.enumDefs,
        state.intMode,
      );
      const rhsExpr = compileExpr(term.val, env, state, localTypeNames, term.ty, valGoTy);
      const nextSlot: CompileScopeSlot = {
        kind: "runtime",
        goExpr: varName,
        rootLocal: varName,
        valType: makeNeutralVar(env.length, term.name, tyVal),
      };
      const restLines = compileReturnLines(
        term.body,
        [...env, nextSlot],
        state,
        localTypeNames,
        indent,
        expectedType,
        retGoType,
      );
      const out = [`${indent}${varName} := ${rhsExpr}`];
      if (!state.usedLocals.has(varName)) {
        out.push(`${indent}_ = ${varName}`);
      }
      out.push(...restLines);
      return out;
    }

    case "If": {
      const condExpr = compileExpr(term.cond, env, state, localTypeNames);
      const thenLines = compileReturnLines(
        term.thenBranch,
        env,
        state,
        localTypeNames,
        `${indent}  `,
        expectedType,
        retGoType,
      );
      const elseLines = compileReturnLines(
        term.elseBranch,
        env,
        state,
        localTypeNames,
        `${indent}  `,
        expectedType,
        retGoType,
      );
      return [
        `${indent}if ${condExpr} {`,
        ...thenLines,
        `${indent}}`,
        ...elseLines.map((l) => (l.startsWith(`${indent}  `) ? indent + l.slice(indent.length + 2) : l)),
      ];
    }

    case "Match": {
      if (term.enumName === "Nat") {
        const scrutVar = makeFreshLocal("nScrut", state.usedScopeNames, state.reservedGlobals);
        const scrutExpr = compileExpr(term.scrutinee, env, state, localTypeNames);
        const zeroCase = term.cases.find((c) => c.variant === "Zero");
        const succCase = term.cases.find((c) => c.variant === "Succ");
        const lines: string[] = [`${indent}${scrutVar} := ${scrutExpr}`];
        if (zeroCase) {
          if (state.intMode === "big") {
            state.needsBigMath = true;
            lines.push(`${indent}if _owlBigNorm_${state.fileSlug}(${scrutVar}).Sign() == 0 {`);
          } else {
            lines.push(`${indent}if ${scrutVar} == 0 {`);
          }
          lines.push(
            ...compileReturnLines(
              zeroCase.body,
              env,
              state,
              localTypeNames,
              `${indent}  `,
              expectedType,
              retGoType,
            ),
          );
          lines.push(`${indent}}`);
        }
        if (succCase) {
          const predBindRaw = succCase.bindings[0] ?? "k";
          const predVar = makeFreshLocal(predBindRaw, state.usedScopeNames, state.reservedGlobals);
          const succSlot: CompileScopeSlot = {
            kind: "runtime",
            goExpr: predVar,
            rootLocal: predVar,
            valType: makeNeutralVar(env.length, predBindRaw, { tag: "VPrimType", kind: "Nat" }),
          };
          const succLines = compileReturnLines(
            succCase.body,
            [...env, succSlot],
            state,
            localTypeNames,
            indent,
            expectedType,
            retGoType,
          );
          if (state.intMode === "big") {
            state.needsBigMath = true;
            lines.push(`${indent}${predVar} := _owlBigNatSub_${state.fileSlug}(${scrutVar}, big.NewInt(1))`);
          } else {
            lines.push(`${indent}${predVar} := ${scrutVar} - 1`);
          }
          if (!state.usedLocals.has(predVar)) {
            lines.push(`${indent}_ = ${predVar}`);
          }
          lines.push(...succLines);
        } else {
          lines.push(`${indent}_ = ${scrutVar}`);
          lines.push(`${indent}panic("unmatched Nat Succ case")`);
        }
        return lines;
      }

      const ed = resolveGoEnumDef(state.globals, state.enumDefs, term.enumName, term.enumId);
      if (ed && ed.sortLevel === 0) {
        const firstCase = term.cases[0];
        if (firstCase) {
          return compileReturnLines(
            firstCase.body,
            env,
            state,
            localTypeNames,
            indent,
            expectedType,
            retGoType,
          );
        }
      }

      const scrutExpr = compileExpr(term.scrutinee, env, state, localTypeNames);
      const sortIndices = getEnumSortParamIndices(ed);
      const rawTypeArgs = term.typeArgs ?? [];
      const renderedTps = sortIndices
        .filter((idx) => idx < rawTypeArgs.length)
        .map((idx) =>
          renderCoreToGoType(
            rawTypeArgs[idx]!,
            valEnv,
            localTypeNames,
            state.emittedDecls,
            state.globals,
            state.enumDefs,
            state.intMode,
          ),
        );
      const tpClause = renderedTps.length > 0 ? `[${renderedTps.join(", ")}]` : "";

      const switchVar = makeFreshLocal("sv", state.usedScopeNames, state.reservedGlobals);
      const compiledCases: Array<{ readonly variantGo: string; readonly lines: string[] }> = [];

      for (const c of term.cases) {
        const variantDef: GlobalEnumVariant | undefined = ed?.variants.find((vr) => vr.name === c.variant);
        const taVals = rawTypeArgs.map((a) => evalCore(valEnv, state.globals, a));
        const fEnv = ed ? taVals.slice(0, ed.params.length) : [];
        const caseSlots: CompileScopeSlot[] = [];
        const boundVars: Array<{ readonly localName: string; readonly rhsSuffix: string }> = [];

        if (variantDef) {
          for (let fi = 0; fi < variantDef.fields.length; fi++) {
            const f = variantDef.fields[fi]!;
            const fVal = evalCore(fEnv, state.globals, f.ty);
            const isPropOrSort = f.isProp || fVal.tag === "VEqType" || fVal.tag === "VSort";
            let implicitRecover: { readonly explicitFieldGo: string; readonly methodName: string; readonly offset: bigint } | null = null;
            if (f.implicit && !isPropOrSort) {
              for (let fj = fi + 1; fj < variantDef.fields.length; fj++) {
                const ef = variantDef.fields[fj]!;
                if (ef.implicit || ef.isProp) continue;
                const unwrapped = unwrapEnumTypeArgs(ef.ty);
                if (!unwrapped) continue;
                const targetEd = resolveGoEnumDef(state.globals, state.enumDefs, unwrapped.enumName);
                if (!targetEd) continue;
                const rtArgs = getEnumRuntimeValueArgs(targetEd, state.globals, state.enumDefs, new Map(), state.emittedDecls, state.intMode);
                const targetIdx = fj - fi - 1;
                for (const rta of rtArgs) {
                  const pat = unwrapped.typeArgs[rta.pos];
                  if (!pat) continue;
                  if (pat.tag === "Var" && pat.index === targetIdx) {
                    implicitRecover = { explicitFieldGo: toGoExportedName(ef.name), methodName: rta.methodName, offset: 0n };
                    break;
                  }
                  if (pat.tag === "Bin" && pat.op === "+" && pat.domainKind === "Nat") {
                    const off =
                      pat.left.tag === "Var" && pat.left.index === targetIdx && pat.right.tag === "Lit" && pat.right.lit.tag === "Nat"
                        ? pat.right.lit.value
                        : pat.right.tag === "Var" && pat.right.index === targetIdx && pat.left.tag === "Lit" && pat.left.lit.tag === "Nat"
                          ? pat.left.lit.value
                          : null;
                    if (off !== null) {
                      implicitRecover = { explicitFieldGo: toGoExportedName(ef.name), methodName: rta.methodName, offset: off };
                      break;
                    }
                  }
                }
                if (implicitRecover) break;
              }
            }
            if (isPropOrSort || (f.implicit && !implicitRecover)) {
              const erasedSlot: CompileScopeSlot = {
                kind: "erased",
                goExpr: "struct{}{}",
                valType: makeNeutralVar(env.length + fi, f.name, fVal),
              };
              caseSlots.push(erasedSlot);
              fEnv.push(erasedSlot.valType);
            } else if (implicitRecover) {
              const bindName = c.bindings[fi] ?? f.name;
              const localVar = makeFreshLocal(bindName, state.usedScopeNames, state.reservedGlobals);
              const baseCall = `.${implicitRecover.explicitFieldGo}.${implicitRecover.methodName}()`;
              const rhsSuffix =
                implicitRecover.offset > 0n
                  ? `__sub__${baseCall}__${implicitRecover.offset}`
                  : baseCall;
              if (implicitRecover.offset > 0n) {
                if (state.intMode === "big") state.needsBigMath = true;
                else state.needsNatSub = true;
              }
              const runtimeSlot: CompileScopeSlot = {
                kind: "runtime",
                goExpr: localVar,
                rootLocal: localVar,
                valType: makeNeutralVar(env.length + fi, bindName, fVal),
              };
              caseSlots.push(runtimeSlot);
              boundVars.push({ localName: localVar, rhsSuffix });
              fEnv.push(runtimeSlot.valType);
            } else {
              const bindName = c.bindings[fi] ?? f.name;
              const localVar = makeFreshLocal(bindName, state.usedScopeNames, state.reservedGlobals);
              const fieldGoName = toGoExportedName(f.name);
              const runtimeSlot: CompileScopeSlot = {
                kind: "runtime",
                goExpr: localVar,
                rootLocal: localVar,
                valType: makeNeutralVar(env.length + fi, bindName, fVal),
              };
              caseSlots.push(runtimeSlot);
              boundVars.push({ localName: localVar, rhsSuffix: `.${fieldGoName}` });
              fEnv.push(runtimeSlot.valType);
            }
          }
        } else {
          for (let bi = 0; bi < c.bindings.length; bi++) {
            const bName = c.bindings[bi]!;
            caseSlots.push({
              kind: "erased",
              goExpr: "struct{}{}",
              valType: makeNeutralVar(env.length + bi, bName, { tag: "VSort", level: 1 }),
            });
          }
        }

        const cLines = compileReturnLines(
          c.body,
          [...env, ...caseSlots],
          state,
          localTypeNames,
          `${indent}  `,
          expectedType,
          retGoType,
        );
        const bindingsPrelude: string[] = [];
        for (const bv of boundVars) {
          if (state.usedLocals.has(bv.localName)) {
            if (bv.rhsSuffix.startsWith("__sub__")) {
              const [, baseCall, offStr] = bv.rhsSuffix.split("__");
              if (state.intMode === "big") {
                state.needsBigMath = true;
                bindingsPrelude.push(
                  `${indent}  ${bv.localName} := _owlBigNatSub_${state.fileSlug}(${switchVar}${baseCall}, big.NewInt(${offStr}))`,
                );
              } else {
                bindingsPrelude.push(
                  `${indent}  ${bv.localName} := _owlNatSub_${state.fileSlug}(${switchVar}${baseCall}, uint64(${offStr}))`,
                );
              }
            } else {
              bindingsPrelude.push(`${indent}  ${bv.localName} := ${switchVar}${bv.rhsSuffix}`);
            }
            state.usedLocals.add(switchVar);
          }
        }
        const variantGo = `${toGoExportedName(term.enumName)}${toGoExportedName(c.variant)}${tpClause}`;
        compiledCases.push({
          variantGo,
          lines: [...bindingsPrelude, ...cLines],
        });
      }

      const usesSwitchVar = state.usedLocals.has(switchVar);
      const switchHead = usesSwitchVar
        ? `${indent}switch ${switchVar} := (${scrutExpr}).(type) {`
        : `${indent}switch (${scrutExpr}).(type) {`;
      const lines: string[] = [switchHead];
      for (const cc of compiledCases) {
        lines.push(`${indent}case ${cc.variantGo}:`);
        lines.push(...cc.lines);
      }
      lines.push(`${indent}default:`);
      lines.push(`${indent}  panic("unreachable enum variant")`);
      lines.push(`${indent}}`);
      return lines;
    }

    case "Proof":
      if (term.kind === "Absurd") {
        return [`${indent}panic("unreachable absurd branch")`];
      }
      return [`${indent}return struct{}{}`];

    default: {
      if (retGoType === "struct{}") {
        return [`${indent}return struct{}{}`];
      }
      const expr = compileExpr(term, env, state, localTypeNames, expectedType, retGoType);
      return [`${indent}return ${expr}`];
    }
  }
}

function collectTermDependencies(
  term: CoreTerm | undefined,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  outNames: Set<string>,
  visitedFnBodies: Set<string>,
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
        outNames.add(entry.name);
        if (entry.tag === "Fn" && !visitedFnBodies.has(entry.name)) {
          visitedFnBodies.add(entry.name);
          const fnG = entry.moduleGlobals ?? globals;
          for (const p of entry.params) {
            collectTermDependencies(p.ty, fnG, enumDefs, outNames, visitedFnBodies);
          }
          collectTermDependencies(entry.retType, fnG, enumDefs, outNames, visitedFnBodies);
          collectTermDependencies(entry.body, fnG, enumDefs, outNames, visitedFnBodies);
        } else if (entry.tag === "TypeAlias") {
          collectTermDependencies(entry.fullTerm, globals, enumDefs, outNames, visitedFnBodies);
        }
      }
      return;
    }
    case "Pi":
      collectTermDependencies(term.domain, globals, enumDefs, outNames, visitedFnBodies);
      collectTermDependencies(term.codomain, globals, enumDefs, outNames, visitedFnBodies);
      return;
    case "Lam":
      collectTermDependencies(term.domain, globals, enumDefs, outNames, visitedFnBodies);
      collectTermDependencies(term.body, globals, enumDefs, outNames, visitedFnBodies);
      return;
    case "App":
      collectTermDependencies(term.fn, globals, enumDefs, outNames, visitedFnBodies);
      collectTermDependencies(term.arg, globals, enumDefs, outNames, visitedFnBodies);
      return;
    case "Let":
      collectTermDependencies(term.ty, globals, enumDefs, outNames, visitedFnBodies);
      collectTermDependencies(term.val, globals, enumDefs, outNames, visitedFnBodies);
      collectTermDependencies(term.body, globals, enumDefs, outNames, visitedFnBodies);
      return;
    case "If":
      collectTermDependencies(term.cond, globals, enumDefs, outNames, visitedFnBodies);
      collectTermDependencies(term.thenBranch, globals, enumDefs, outNames, visitedFnBodies);
      collectTermDependencies(term.elseBranch, globals, enumDefs, outNames, visitedFnBodies);
      return;
    case "RecordType":
      for (const f of term.fields) {
        collectTermDependencies(f.ty, globals, enumDefs, outNames, visitedFnBodies);
      }
      return;
    case "RecordLit":
      for (const f of term.fields) {
        collectTermDependencies(f.val, globals, enumDefs, outNames, visitedFnBodies);
      }
      return;
    case "Field":
      collectTermDependencies(term.target, globals, enumDefs, outNames, visitedFnBodies);
      return;
    case "EnumType": {
      outNames.add(term.enumName);
      const ed = enumDefs.get(term.enumName);
      if (ed && !visitedFnBodies.has(`enum:${ed.name}`)) {
        visitedFnBodies.add(`enum:${ed.name}`);
        for (const p of ed.params) collectTermDependencies(p.ty, globals, enumDefs, outNames, visitedFnBodies);
        for (const v of ed.variants) {
          for (const f of v.fields) {
            collectTermDependencies(f.ty, globals, enumDefs, outNames, visitedFnBodies);
          }
        }
      }
      for (const ta of term.typeArgs ?? []) {
        collectTermDependencies(ta, globals, enumDefs, outNames, visitedFnBodies);
      }
      return;
    }
    case "EnumVal":
      outNames.add(term.enumName);
      for (const ta of term.typeArgs ?? []) {
        collectTermDependencies(ta, globals, enumDefs, outNames, visitedFnBodies);
      }
      for (const f of term.fields) {
        collectTermDependencies(f.val, globals, enumDefs, outNames, visitedFnBodies);
      }
      return;
    case "Match":
      outNames.add(term.enumName);
      for (const ta of term.typeArgs ?? []) {
        collectTermDependencies(ta, globals, enumDefs, outNames, visitedFnBodies);
      }
      collectTermDependencies(term.scrutinee, globals, enumDefs, outNames, visitedFnBodies);
      for (const c of term.cases) {
        collectTermDependencies((c as CoreMatchCase).body, globals, enumDefs, outNames, visitedFnBodies);
      }
      return;
    case "Unary":
      collectTermDependencies(term.expr, globals, enumDefs, outNames, visitedFnBodies);
      return;
    case "Bin":
      collectTermDependencies(term.left, globals, enumDefs, outNames, visitedFnBodies);
      collectTermDependencies(term.right, globals, enumDefs, outNames, visitedFnBodies);
      return;
    case "EqType":
      collectTermDependencies(term.ty, globals, enumDefs, outNames, visitedFnBodies);
      collectTermDependencies(term.left, globals, enumDefs, outNames, visitedFnBodies);
      collectTermDependencies(term.right, globals, enumDefs, outNames, visitedFnBodies);
      return;
  }
}

function describeGlobalDecl(entry: GlobalEntry): string {
  switch (entry.tag) {
    case "TypeAlias":
      return `type ${entry.name}`;
    case "Enum":
      return `enum ${entry.name}`;
    case "Fn":
      return `fn ${entry.name}`;
    case "Law":
      return `law ${entry.name}`;
  }
}

function formatGoSymbolOrigin(origin: GoSymbolOrigin): string {
  return origin.sourceName ? `'${origin.declLabel}' (${origin.sourceName})` : `'${origin.declLabel}'`;
}

function extractEmittedTopLevelGoSymbols(
  lines: ReadonlyArray<string>,
  entry: GlobalEntry,
): Array<{ readonly symbol: string; readonly declLabel: string }> {
  const out: Array<{ readonly symbol: string; readonly declLabel: string }> = [];
  const baseDeclLabel = describeGlobalDecl(entry);
  const enumGoName = entry.tag === "Enum" ? toGoExportedName(entry.name) : "";
  const variantSymbols = new Map<string, string>();
  if (entry.tag === "Enum") {
    for (const v of entry.variants) {
      const vGo = `${enumGoName}${toGoExportedName(v.name)}`;
      const vLabel = `enum ${entry.name} (variant ${v.name})`;
      if (!variantSymbols.has(vGo)) variantSymbols.set(vGo, vLabel);
      if (!variantSymbols.has(`New${vGo}`)) variantSymbols.set(`New${vGo}`, vLabel);
    }
  }

  for (const line of lines) {
    const m = /^(?:type|func)\s+([A-Za-z_][A-Za-z0-9_]*)\b/.exec(line);
    if (!m) continue;
    const symbol = m[1]!;
    let declLabel = baseDeclLabel;
    if (entry.tag === "Enum" && symbol !== enumGoName) {
      declLabel = variantSymbols.get(symbol) ?? baseDeclLabel;
    }
    out.push({ symbol, declLabel });
  }
  return out;
}

function isDeclErasedForGo(
  entry: GlobalEntry,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  if (entry.tag === "Law") {
    return true;
  }
  if (entry.tag === "Enum") {
    return entry.sortLevel === 0;
  }
  if (entry.tag === "TypeAlias") {
    const env: Value[] = [];
    let bodyCore = entry.fullTerm;
    let idx = 0;
    while (bodyCore && bodyCore.tag === "Lam") {
      if (bodyCore.domain.tag === "Sort") {
        env.push(makeNeutralVar(idx, bodyCore.name, { tag: "VSort", level: 1 }));
      } else {
        const pTy = evalCore(env, globals, bodyCore.domain);
        env.push(makeNeutralVar(idx, bodyCore.name, pTy));
      }
      bodyCore = bodyCore.body;
      idx += 1;
    }
    const val = bodyCore ? evalCore(env, globals, bodyCore) : entry.value;
    return val.tag === "VSort";
  }
  const fnGlobals = entry.moduleGlobals ?? globals;
  const env: Value[] = [];
  for (let i = 0; i < entry.params.length; i++) {
    const p = entry.params[i]!;
    const domVal = evalCore(env, fnGlobals, p.ty);
    env.push(makeNeutralVar(i, p.name, domVal));
  }
  const retVal = evalCore(env, fnGlobals, entry.retType);
  return retVal.tag === "VSort" || isErasedValue(retVal, enumDefs);
}

interface CollectedDecls {
  readonly globals: Map<string, GlobalEntry>;
  readonly enumDefs: Map<string, GlobalEnumDef>;
  readonly emitOrder: string[];
  readonly laws: Array<{ readonly name: string; readonly signature: string }>;
}

function collectMergedProgramDecls(
  programs: ReadonlyArray<CheckedProgram>,
  externalSamePkgNames: ReadonlySet<string>,
): CollectedDecls {
  const mergedGlobals = new Map<string, GlobalEntry>();
  const mergedEnums = new Map<string, GlobalEnumDef>();
  const allLocalEntries = new Map<string, { readonly entry: GlobalEntry; readonly prog: CheckedProgram }>();
  const seenCanon = new Set<string>();
  const emitOrder: string[] = [];
  const laws: Array<{ readonly name: string; readonly signature: string }> = [];

  for (const prog of programs) {
    for (const [k, v] of prog.enumDefs) {
      if (!mergedEnums.has(k)) mergedEnums.set(k, v);
    }
    for (const [k, v] of prog.globals) {
      if (!mergedGlobals.has(v.name)) {
        mergedGlobals.set(v.name, v);
      }
      if (!mergedGlobals.has(k)) {
        mergedGlobals.set(k, v);
      }
    }

    const progLocalSet = new Set<string>();
    const reachable = new Set<string>();
    const visitedBodies = new Set<string>();
    for (const name of prog.declOrder) {
      const entry = prog.globals.get(name);
      if (!entry) continue;
      if (entry.tag === "Law") {
        laws.push({
          name: entry.name,
          signature: formatLawSummary(entry),
        });
        continue;
      }
      const prevLocal = allLocalEntries.get(entry.name);
      if (prevLocal) {
        if (
          !isDeclErasedForGo(prevLocal.entry, prevLocal.prog.globals, prevLocal.prog.enumDefs) &&
          !isDeclErasedForGo(entry, prog.globals, prog.enumDefs)
        ) {
          throw new OwlError(
            "Codegen",
            `Go symbol collision: '${describeGlobalDecl(entry)}' is declared in multiple inline Owl regions of the same Go file.`,
          );
        }
      } else {
        allLocalEntries.set(entry.name, { entry, prog });
      }
      progLocalSet.add(entry.name);
      reachable.add(entry.name);
      if (entry.tag === "TypeAlias") {
        collectTermDependencies(entry.fullTerm, prog.globals, prog.enumDefs, reachable, visitedBodies);
      } else if (entry.tag === "Enum") {
        for (const p of entry.params) {
          collectTermDependencies(p.ty, prog.globals, prog.enumDefs, reachable, visitedBodies);
        }
        for (const v of entry.variants) {
          for (const f of v.fields) {
            collectTermDependencies(f.ty, prog.globals, prog.enumDefs, reachable, visitedBodies);
          }
        }
      } else if (entry.tag === "Fn") {
        const fnG = entry.moduleGlobals ?? prog.globals;
        for (const p of entry.params) {
          collectTermDependencies(p.ty, fnG, prog.enumDefs, reachable, visitedBodies);
        }
        collectTermDependencies(entry.retType, fnG, prog.enumDefs, reachable, visitedBodies);
        collectTermDependencies(entry.body, fnG, prog.enumDefs, reachable, visitedBodies);
      }
    }

    // Add transitive dependencies before local declOrder items so definitions precede uses
    const orderedCandidates: string[] = [];
    for (const r of reachable) {
      if (!prog.declOrder.includes(r)) {
        orderedCandidates.push(r);
      }
    }
    for (const name of prog.declOrder) {
      const entry = prog.globals.get(name);
      if (entry && entry.tag !== "Law") {
        orderedCandidates.push(entry.name);
      }
    }

    for (const canonName of orderedCandidates) {
      if (canonName === "Nat" || canonName === "Int" || canonName === "Bool" || canonName === "String" || canonName === "Unit") {
        continue;
      }
      if (seenCanon.has(canonName)) {
        continue;
      }
      if (!progLocalSet.has(canonName) && externalSamePkgNames.has(canonName)) {
        continue;
      }
      const entry = mergedGlobals.get(canonName);
      if (!entry || entry.tag === "Law") continue;
      seenCanon.add(canonName);
      emitOrder.push(canonName);
    }
  }

  return { globals: mergedGlobals, enumDefs: mergedEnums, emitOrder, laws };
}

function formatLawSummary(law: Extract<GlobalEntry, { tag: "Law" }>): string {
  const paramStrs: string[] = [];
  const names: string[] = [];
  for (const p of law.params) {
    paramStrs.push(`${p.name}: ${prettyCore(p.ty, names)}`);
    names.push(p.name);
  }
  const goalStr = prettyCore(law.goal, names);
  return `law ${law.name}(${paramStrs.join(", ")}): ${goalStr}`;
}

function emitTypeAliasGo(
  entry: GlobalTypeDef,
  emittedDecls: ReadonlySet<string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  reservedGlobals: ReadonlySet<string>,
  stateForRefinement: EmitState,
): string[] {
  const goName = toGoExportedName(entry.name);
  const lines: string[] = [];

  // Extract optional outer Sort lam params on parameterized type alias
  const typeParamNames: string[] = [];
  const localTypeNames = new Map<number, string>();
  const env: Value[] = [];
  let bodyCore = entry.fullTerm;
  let idx = 0;
  while (bodyCore && bodyCore.tag === "Lam") {
    if (bodyCore.domain.tag === "Sort") {
      const tp = makeFreshTypeParamName(bodyCore.name, typeParamNames);
      typeParamNames.push(tp);
      localTypeNames.set(idx, tp);
      env.push(makeNeutralVar(idx, tp, { tag: "VSort", level: 1 }));
    } else {
      const pTy = evalCore(env, globals, bodyCore.domain);
      env.push(makeNeutralVar(idx, bodyCore.name, pTy));
    }
    bodyCore = bodyCore.body;
    idx += 1;
  }

  const tpClause = typeParamNames.length > 0 ? `[${typeParamNames.map((t) => `${t} any`).join(", ")}]` : "";
  const val = bodyCore ? evalCore(env, globals, bodyCore) : entry.value;

  if (val.tag === "VRecordType") {
    const structFields: Array<{ readonly origName: string; readonly goField: string; readonly goTy: string; readonly isProp: boolean; readonly tyCore: CoreTerm }> = [];
    const seenGoFields = new Map<string, string>();
    const fEnv = [...val.env];
    for (let i = 0; i < val.fields.length; i++) {
      const f = val.fields[i]!;
      const fVal = evalCore(fEnv, val.globals, f.ty);
      if (!f.isProp && fVal.tag !== "VEqType" && fVal.tag !== "VSort") {
        const goField = toGoExportedName(f.name);
        const prevField = seenGoFields.get(goField);
        if (prevField !== undefined) {
          throw new OwlError(
            "Codegen",
            `Go struct field collision in 'type ${entry.name}': fields '${prevField}' and '${f.name}' both compile to Go field '${goField}'.`,
          );
        }
        seenGoFields.set(goField, f.name);
        structFields.push({
          origName: f.name,
          goField,
          goTy: renderValueToGoType(fVal, localTypeNames, emittedDecls, enumDefs, fEnv.length, stateForRefinement.intMode),
          isProp: false,
          tyCore: f.ty,
        });
      }
      fEnv.push(makeNeutralVar(fEnv.length, f.name, fVal));
    }

    lines.push(`type ${goName}${tpClause} struct {`);
    for (const sf of structFields) {
      lines.push(`\t${sf.goField} ${sf.goTy} \`json:${JSON.stringify(sf.origName)}\``);
    }
    lines.push("}");

    // Emit Check<TypeName> helper for 1-field refinement types `{ v: T | P(v) }`
    if (
      typeParamNames.length === 0 &&
      val.fields.length === 2 &&
      structFields.length === 1 &&
      val.fields[1]!.isProp
    ) {
      const dataField = val.fields[0]!;
      const propField = val.fields[1]!;
      const dataGoTy = structFields[0]!.goTy;
      const dataValTy = evalCore(val.env, val.globals, dataField.ty);
      const localArg = makeFreshLocal(dataField.name, new Set(), reservedGlobals);
      const predSlots: CompileScopeSlot[] = [
        {
          kind: "runtime",
          goExpr: localArg,
          rootLocal: localArg,
          valType: makeNeutralVar(0, dataField.name, dataValTy),
        },
      ];
      const predExpr = lowerPropTermToGoBool(propField.ty, predSlots, stateForRefinement, new Map());
      if (predExpr) {
        const natGuard =
          stateForRefinement.intMode === "big" && dataValTy.tag === "VPrimType" && dataValTy.kind === "Nat"
            ? `_owlBigValidNat_${stateForRefinement.fileSlug}(${localArg})`
            : null;
        if (natGuard) {
          stateForRefinement.needsBigMath = true;
        }
        const fullPred = natGuard ? `${natGuard} && (${predExpr})` : predExpr;
        const storedArg =
          stateForRefinement.intMode === "big" && dataValTy.tag === "VPrimType" && (dataValTy.kind === "Nat" || dataValTy.kind === "Int")
            ? `_owlBigClone_${stateForRefinement.fileSlug}(${localArg})`
            : localArg;
        lines.push("");
        lines.push(`func Check${goName}(${localArg} ${dataGoTy}) (${goName}, bool) {`);
        lines.push(`\tif !(${fullPred}) {`);
        lines.push(`\t\treturn ${goName}{}, false`);
        lines.push("\t}");
        lines.push(`\treturn ${goName}{${structFields[0]!.goField}: ${storedArg}}, true`);
        lines.push("}");
      }
    }
  } else if (val.tag !== "VSort") {
    const targetGo = renderValueToGoType(val, localTypeNames, emittedDecls, enumDefs, env.length, stateForRefinement.intMode);
    lines.push(`type ${goName}${tpClause} = ${targetGo}`);
  }

  return lines;
}

function makeFreshTypeParamName(raw: string, existing: ReadonlyArray<string>): string {
  const base = toGoExportedName(raw);
  let candidate = base;
  let i = 0;
  while (existing.includes(candidate)) {
    i += 1;
    candidate = `${base}${i}`;
  }
  return candidate;
}

function emitEnumGo(
  ed: GlobalEnumDef,
  emittedDecls: ReadonlySet<string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  fileSlug: string,
  intMode: GoIntMode,
  reservedGlobals: ReadonlySet<string>,
  sharedFlags: SharedGoFlags,
): string[] {
  if (ed.sortLevel === 0) {
    return [];
  }
  const goName = toGoExportedName(ed.name);
  const markerMethod = `is${goName}`;
  const enumEnv: Value[] = [];
  const localTypeNames = new Map<number, string>();
  const typeParamNames: string[] = [];

  for (let i = 0; i < ed.params.length; i++) {
    const p = ed.params[i]!;
    if (p.ty.tag === "Sort") {
      const tp = makeFreshTypeParamName(p.name, typeParamNames);
      typeParamNames.push(tp);
      localTypeNames.set(i, tp);
      enumEnv.push(makeNeutralVar(i, tp, { tag: "VSort", level: 1 }));
    } else {
      const pTy = evalCore(enumEnv, globals, p.ty);
      enumEnv.push(makeNeutralVar(i, p.name, pTy));
    }
  }

  const tpDecl = typeParamNames.length > 0 ? `[${typeParamNames.map((t) => `${t} any`).join(", ")}]` : "";
  const tpUse = typeParamNames.length > 0 ? `[${typeParamNames.join(", ")}]` : "";
  const markerParams = typeParamNames.join(", ");
  const runtimeArgs = getEnumRuntimeValueArgs(ed, globals, enumDefs, localTypeNames, emittedDecls, intMode);

  const lines: string[] = [
    `type ${goName}${tpDecl} interface {`,
    `\t${markerMethod}(${markerParams})`,
    ...runtimeArgs.map((ra) => `\t${ra.methodName}() ${ra.goTy}`),
    "}",
  ];

  for (const v of ed.variants) {
    const vGoName = `${goName}${toGoExportedName(v.name)}`;
    const curEnv = [...enumEnv];
    const runtimeFields: Array<{ readonly origName: string; readonly goField: string; readonly goParam: string; readonly goTy: string }> = [];
    const seenGoFields = new Map<string, string>();
    const usedFieldParams = new Set<string>();
    const vFieldSlots: CompileScopeSlot[] = [];

    for (let pi = 0; pi < ed.params.length; pi++) {
      const p = ed.params[pi]!;
      const pv = enumEnv[pi]!;
      if (p.ty.tag === "Sort") {
        vFieldSlots.push({ kind: "typeParam", goExpr: localTypeNames.get(pi)!, valType: pv });
      } else {
        vFieldSlots.push({ kind: "erased", goExpr: "struct{}{}", valType: pv });
      }
    }

    for (const f of v.fields) {
      const fVal = evalCore(curEnv, globals, f.ty);
      if (!f.implicit && !f.isProp && fVal.tag !== "VEqType" && fVal.tag !== "VSort") {
        const goTy = renderCoreToGoType(f.ty, curEnv, localTypeNames, emittedDecls, globals, enumDefs, intMode);
        const goField = toGoExportedName(f.name);
        const prevField = seenGoFields.get(goField);
        if (prevField !== undefined) {
          throw new OwlError(
            "Codegen",
            `Go struct field collision in 'enum ${ed.name}' variant '${v.name}': fields '${prevField}' and '${f.name}' both compile to Go field '${goField}'.`,
          );
        }
        seenGoFields.set(goField, f.name);
        const goParam = makeFreshLocal(f.name, usedFieldParams, new Set());
        runtimeFields.push({ origName: f.name, goField, goParam, goTy });
        const nv = makeNeutralVar(curEnv.length, f.name, fVal);
        curEnv.push(nv);
        vFieldSlots.push({ kind: "runtime", goExpr: `c.${goField}`, rootLocal: "c", valType: nv });
      } else {
        const nv = makeNeutralVar(curEnv.length, f.name, fVal);
        curEnv.push(nv);
        vFieldSlots.push({ kind: "erased", goExpr: "struct{}{}", valType: nv });
      }
    }

    // Recover implicit variant fields from explicit variant fields for _owlTypeArg* methods
    const implicitFieldPreludes: Array<{ readonly varName: string; readonly expr: string; readonly fieldIdx: number }> = [];
    const argSlotsCopy = [...vFieldSlots];
    for (let fi = 0; fi < v.fields.length; fi++) {
      const f = v.fields[fi]!;
      const slotIdx = ed.params.length + fi;
      if (!f.implicit || f.ty.tag === "Sort" || f.isProp) continue;
      for (let fj = fi + 1; fj < v.fields.length; fj++) {
        const ef = v.fields[fj]!;
        if (ef.implicit || ef.isProp) continue;
        const unwrapped = unwrapEnumTypeArgs(ef.ty);
        if (!unwrapped) continue;
        const targetEd = resolveGoEnumDef(globals, enumDefs, unwrapped.enumName);
        if (!targetEd) continue;
        const rtArgs = getEnumRuntimeValueArgs(targetEd, globals, enumDefs, localTypeNames, emittedDecls, intMode);
        const targetIdx = fj - fi - 1;
        for (const rta of rtArgs) {
          const pat = unwrapped.typeArgs[rta.pos];
          if (!pat) continue;
          const goField = toGoExportedName(ef.name);
          if (pat.tag === "Var" && pat.index === targetIdx) {
            const vName = makeFreshLocal(f.name, new Set(), reservedGlobals);
            implicitFieldPreludes.push({ varName: vName, expr: `c.${goField}.${rta.methodName}()`, fieldIdx: slotIdx });
            argSlotsCopy[slotIdx] = {
              kind: "runtime",
              goExpr: vName,
              rootLocal: vName,
              valType: argSlotsCopy[slotIdx]!.valType,
            };
            break;
          }
          if (pat.tag === "Bin" && pat.op === "+" && pat.domainKind === "Nat") {
            const off =
              pat.left.tag === "Var" && pat.left.index === targetIdx && pat.right.tag === "Lit" && pat.right.lit.tag === "Nat"
                ? pat.right.lit.value
                : pat.right.tag === "Var" && pat.right.index === targetIdx && pat.left.tag === "Lit" && pat.left.lit.tag === "Nat"
                  ? pat.left.lit.value
                  : null;
            if (off !== null) {
              if (intMode === "big") sharedFlags.needsBigMath = true;
              else sharedFlags.needsNatSub = true;
              const vName = makeFreshLocal(f.name, new Set(), reservedGlobals);
              implicitFieldPreludes.push({
                varName: vName,
                expr:
                  intMode === "big"
                    ? `_owlBigNatSub_${fileSlug}(c.${goField}.${rta.methodName}(), big.NewInt(${off}))`
                    : `_owlNatSub_${fileSlug}(c.${goField}.${rta.methodName}(), uint64(${off}))`,
                fieldIdx: slotIdx,
              });
              argSlotsCopy[slotIdx] = {
                kind: "runtime",
                goExpr: vName,
                rootLocal: vName,
                valType: argSlotsCopy[slotIdx]!.valType,
              };
              break;
            }
          }
        }
        if (argSlotsCopy[slotIdx]!.kind === "runtime") break;
      }
    }

    lines.push("");
    if (runtimeFields.length === 0) {
      lines.push(`type ${vGoName}${tpDecl} struct{}`);
    } else {
      lines.push(`type ${vGoName}${tpDecl} struct {`);
      for (const rf of runtimeFields) {
        lines.push(`\t${rf.goField} ${rf.goTy} \`json:${JSON.stringify(rf.origName)}\``);
      }
      lines.push("}");
    }
    lines.push(`func (${vGoName}${tpUse}) ${markerMethod}(${markerParams}) {}`);

    for (const ra of runtimeArgs) {
      const idxTerm =
        ra.pos >= ed.params.length
          ? v.returnIndices?.[ra.pos - ed.params.length]
          : undefined;
      if (idxTerm) {
        const mState = createEmitState(
          fileSlug,
          intMode,
          globals,
          enumDefs,
          emittedDecls,
          reservedGlobals,
          new Set(["c"]),
        );
        const retBody = compileReturnLines(idxTerm, argSlotsCopy, mState, localTypeNames, "\t", undefined, ra.goTy);
        mergeFlags(sharedFlags, mState);
        const usedImplicitLines = implicitFieldPreludes
          .filter((ip) => mState.usedLocals.has(ip.varName))
          .map((ip) => `\t${ip.varName} := ${ip.expr}`);
        const recv = mState.usedLocals.has("c") || usedImplicitLines.length > 0 ? `c ${vGoName}${tpUse}` : `${vGoName}${tpUse}`;
        lines.push(`func (${recv}) ${ra.methodName}() ${ra.goTy} {`);
        lines.push(...usedImplicitLines);
        lines.push(...retBody);
        lines.push("}");
      } else {
        lines.push(`func (${vGoName}${tpUse}) ${ra.methodName}() ${ra.goTy} { var zero ${ra.goTy}; return zero }`);
      }
    }

    const ctorParams = runtimeFields.map((rf) => `${rf.goParam} ${rf.goTy}`).join(", ");
    const ctorInits = runtimeFields.map((rf) => `${rf.goField}: ${rf.goParam}`).join(", ");
    lines.push(
      `func New${vGoName}${tpDecl}(${ctorParams}) ${goName}${tpUse} { return ${vGoName}${tpUse}{${ctorInits}} }`,
    );
  }

  return lines;
}

function lowerPropTermToGoBool(
  propTerm: CoreTerm,
  slots: ReadonlyArray<CompileScopeSlot>,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
): string | null {
  try {
    const unwrapped = isBoolTrueEqType(propTerm);
    if (unwrapped) {
      return compileExpr(unwrapped, slots, state, localTypeNames);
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
      const l = compileExpr(propTerm.left, slots, state, localTypeNames);
      const r = compileExpr(propTerm.right, slots, state, localTypeNames);
      if (
        state.intMode === "big" &&
        tyVal.tag === "VPrimType" &&
        (tyVal.kind === "Nat" || tyVal.kind === "Int")
      ) {
        state.needsBigMath = true;
        return `(_owlBigCmp_${state.fileSlug}(${l}, ${r}) == 0)`;
      }
      if (isComparableValue(tyVal, state.globals, state.enumDefs, state.intMode)) {
        return `(${l} == ${r})`;
      }
      if (state.intMode === "big") {
        state.needsBigDeepEqual = true;
        return `_owlBigDeepEqual_${state.fileSlug}(${l}, ${r})`;
      }
      state.needsReflect = true;
      return `reflect.DeepEqual(${l}, ${r})`;
    }
    const propTy = evalCore(
      slots.map((s) => s.valType),
      state.globals,
      propTerm,
    );
    if (propTy.tag === "VPrimType" && propTy.kind === "Bool") {
      return compileExpr(propTerm, slots, state, localTypeNames);
    }
    return null;
  } catch {
    return null;
  }
}

interface FnParamClassification {
  readonly explicitDataIndices: ReadonlyArray<number>;
  readonly recoveredImplicits: ReadonlyMap<
    number,
    { readonly sourceParamIdx: number; readonly methodName: string; readonly offset: bigint }
  >;
  readonly promotedImplicits: ReadonlySet<number>;
}

function classifyFnParamsForGo(
  def: GlobalFnDef,
  fnGlobals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  intMode: GoIntMode = "fixed",
): FnParamClassification {
  const innerBody = unwrapLamBody(def.body, def.params.length);
  const explicitDataIndices: number[] = [];
  const env: Value[] = [];
  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    const domVal = evalCore(env, fnGlobals, p.ty);
    if (p.ty.tag !== "Sort" && !p.isProp && !p.implicit && !isErasedValue(domVal, enumDefs)) {
      explicitDataIndices.push(i);
    }
    env.push(makeNeutralVar(i, p.name, domVal));
  }

  const recoveredImplicits = new Map<
    number,
    { readonly sourceParamIdx: number; readonly methodName: string; readonly offset: bigint }
  >();
  const promotedImplicits = new Set<number>();

  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    if (!p.implicit || p.ty.tag === "Sort" || p.isProp) continue;
    const bodyVarIdx = def.params.length - 1 - i;
    const usedInBody = mentionsVarIndexGo(innerBody, bodyVarIdx);
    const usedInProp = def.params.some(
      (other, j) => j > i && other.isProp && mentionsVarIndexGo(other.ty, j - 1 - i),
    );
    if (!usedInBody && !usedInProp) continue;

    for (const pPos of explicitDataIndices) {
      if (pPos <= i) continue;
      const dp = def.params[pPos]!;
      const unwrapped = unwrapEnumTypeArgs(dp.ty);
      if (!unwrapped) continue;
      const targetEd = resolveGoEnumDef(fnGlobals, enumDefs, unwrapped.enumName);
      if (!targetEd) continue;
      const rtArgs = getEnumRuntimeValueArgs(targetEd, fnGlobals, enumDefs, new Map(), new Set(), intMode);
      const targetIdxInDp = pPos - 1 - i;
      for (const rta of rtArgs) {
        const pat = unwrapped.typeArgs[rta.pos];
        if (!pat) continue;
        if (pat.tag === "Var" && pat.index === targetIdxInDp) {
          recoveredImplicits.set(i, { sourceParamIdx: pPos, methodName: rta.methodName, offset: 0n });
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
            recoveredImplicits.set(i, { sourceParamIdx: pPos, methodName: rta.methodName, offset });
            break;
          }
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

function emitFnGo(
  def: GlobalFnDef,
  emittedDecls: ReadonlySet<string>,
  reservedGlobals: ReadonlySet<string>,
  globalEnumDefs: ReadonlyMap<string, GlobalEnumDef>,
  fileSlug: string,
  intMode: GoIntMode,
  sharedStateFlags: SharedGoFlags,
): string[] {
  const fnGlobals = def.moduleGlobals ?? new Map<string, GlobalEntry>();
  const env: Value[] = [];
  const localTypeNames = new Map<number, string>();
  const typeParamNames: string[] = [];
  const usedScopeNames = new Set<string>();
  const classified = classifyFnParamsForGo(def, fnGlobals, globalEnumDefs, intMode);

  const paramSlots: CompileScopeSlot[] = [];
  const dataParams: Array<{
    readonly index: number;
    readonly origName: string;
    readonly goParam: string;
    readonly proofField: string;
    readonly goTy: string;
    readonly valTy: Value;
    readonly coreTy: CoreTerm;
  }> = [];
  const propParams: Array<{ readonly index: number; readonly ty: CoreTerm }> = [];
  const paramIndexToGoName = new Map<number, string>();
  const recoveredImplicits: Array<{
    readonly paramIdx: number;
    readonly goLocal: string;
    readonly sourceParamIdx: number;
    readonly methodName: string;
    readonly offset: bigint;
  }> = [];

  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    const domVal = evalCore(env, fnGlobals, p.ty);
    if (p.ty.tag === "Sort") {
      const tp = makeFreshTypeParamName(p.name, typeParamNames);
      typeParamNames.push(tp);
      localTypeNames.set(i, tp);
      const nv = makeNeutralVar(i, tp, domVal);
      env.push(nv);
      paramSlots.push({ kind: "typeParam", goExpr: tp, valType: nv });
    } else if (p.isProp) {
      propParams.push({ index: i, ty: p.ty });
      const nv = makeNeutralVar(i, p.name, domVal);
      env.push(nv);
      paramSlots.push({ kind: "erased", goExpr: "struct{}{}", valType: nv });
    } else if (p.implicit && classified.recoveredImplicits.has(i)) {
      const rec = classified.recoveredImplicits.get(i)!;
      const goLocal = makeFreshLocal(p.name, usedScopeNames, reservedGlobals);
      const nv = makeNeutralVar(i, p.name, domVal);
      env.push(nv);
      paramSlots.push({ kind: "runtime", goExpr: goLocal, rootLocal: goLocal, valType: nv });
      recoveredImplicits.push({
        paramIdx: i,
        goLocal,
        sourceParamIdx: rec.sourceParamIdx,
        methodName: rec.methodName,
        offset: rec.offset,
      });
    } else if ((p.implicit && !classified.promotedImplicits.has(i)) || isErasedValue(domVal, globalEnumDefs)) {
      const nv = makeNeutralVar(i, p.name, domVal);
      env.push(nv);
      paramSlots.push({ kind: "erased", goExpr: "struct{}{}", valType: nv });
    } else {
      const goParam = makeFreshLocal(p.name, usedScopeNames, reservedGlobals);
      const goTy = renderCoreToGoType(
        p.ty,
        env,
        localTypeNames,
        emittedDecls,
        fnGlobals,
        globalEnumDefs,
        intMode,
      );
      const nv = makeNeutralVar(i, p.name, domVal);
      env.push(nv);
      paramSlots.push({
        kind: "runtime",
        goExpr: goParam,
        rootLocal: goParam,
        valType: nv,
      });
      paramIndexToGoName.set(i, goParam);
      dataParams.push({
        index: i,
        origName: p.name,
        goParam,
        proofField: `_arg${dataParams.length}`,
        goTy,
        valTy: domVal,
        coreTy: p.ty,
      });
    }
  }

  const retVal = evalCore(env, fnGlobals, def.retType);
  if (retVal.tag === "VSort" || isErasedValue(retVal, globalEnumDefs)) {
    return [];
  }

  const retGo = renderCoreToGoType(
    def.retType,
    env,
    localTypeNames,
    emittedDecls,
    fnGlobals,
    globalEnumDefs,
    intMode,
  );
  const goName = toGoExportedName(def.name);
  const internalName = `_owl_${toGoPrivateName(def.name)}`;
  const tpDecl = typeParamNames.length > 0 ? `[${typeParamNames.map((t) => `${t} any`).join(", ")}]` : "";
  const tpUse = typeParamNames.length > 0 ? `[${typeParamNames.join(", ")}]` : "";

  const emitState = createEmitState(
    fileSlug,
    intMode,
    fnGlobals,
    globalEnumDefs,
    emittedDecls,
    reservedGlobals,
    usedScopeNames,
  );

  const innerBody = unwrapLamBody(def.body, def.params.length);
  const bodyLines = compileReturnLines(
    innerBody,
    paramSlots,
    emitState,
    localTypeNames,
    "\t",
    def.retType,
    retGo,
  );

  const recoveredPrelude: string[] = [];
  for (const ri of recoveredImplicits) {
    if (!emitState.usedLocals.has(ri.goLocal)) continue;
    const srcGo = paramIndexToGoName.get(ri.sourceParamIdx)!;
    emitState.usedLocals.add(srcGo);
    if (ri.offset > 0n) {
      if (intMode === "big") {
        emitState.needsBigMath = true;
        recoveredPrelude.push(
          `\t${ri.goLocal} := _owlBigNatSub_${fileSlug}(${srcGo}.${ri.methodName}(), big.NewInt(${ri.offset}))`,
        );
      } else {
        emitState.needsNatSub = true;
        recoveredPrelude.push(
          `\t${ri.goLocal} := _owlNatSub_${fileSlug}(${srcGo}.${ri.methodName}(), uint64(${ri.offset}))`,
        );
      }
    } else {
      recoveredPrelude.push(`\t${ri.goLocal} := ${srcGo}.${ri.methodName}()`);
    }
  }
  const finalBodyLines = [...recoveredPrelude, ...bodyLines];
  for (const dp of dataParams) {
    if (!emitState.usedLocals.has(dp.goParam)) {
      finalBodyLines.unshift(`\t_ = ${dp.goParam}`);
    }
  }

  const paramSig = dataParams.map((dp) => `${dp.goParam} ${dp.goTy}`).join(", ");
  const lines: string[] = [];

  if (propParams.length === 0) {
    lines.push(`func ${goName}${tpDecl}(${paramSig}) ${retGo} {`);
    lines.push(...finalBodyLines);
    lines.push("}");
  } else {
    // 1. Unexported verified kernel implementation (called directly between verified Owl functions)
    lines.push(`func ${internalName}${tpDecl}(${paramSig}) ${retGo} {`);
    lines.push(...finalBodyLines);
    lines.push("}");
    lines.push("");

    // 2. Argument-bound zero-forgery proof token struct with unexported snapshot fields
    const proofName = `${goName}Proof`;
    lines.push(`type ${proofName}${tpDecl} struct {`);
    lines.push("\t_owlVerifiedByKernel bool");
    for (const dp of dataParams) {
      lines.push(`\t${dp.proofField} ${dp.goTy}`);
    }
    lines.push("}");
    lines.push("");

    // Compile decidable Prop checks for both Check<Fn> and runtime defense-in-depth inside <Fn>
    const propState: EmitState = {
      ...emitState,
      usedScopeNames: new Set(usedScopeNames),
      usedLocals: new Set(),
    };
    const boolChecks: string[] = [];
    let allDecidable = true;
    for (const pp of propParams) {
      const lowered = lowerPropTermToGoBool(
        pp.ty,
        paramSlots.slice(0, pp.index),
        propState,
        localTypeNames,
      );
      if (!lowered) {
        allDecidable = false;
        break;
      }
      boolChecks.push(lowered);
    }

    const propRecoveredPrelude: string[] = [];
    for (const ri of recoveredImplicits) {
      if (!propState.usedLocals.has(ri.goLocal)) continue;
      const srcGo = paramIndexToGoName.get(ri.sourceParamIdx)!;
      propState.usedLocals.add(srcGo);
      if (ri.offset > 0n) {
        if (intMode === "big") {
          propState.needsBigMath = true;
          propRecoveredPrelude.push(
            `\t${ri.goLocal} := _owlBigNatSub_${fileSlug}(${srcGo}.${ri.methodName}(), big.NewInt(${ri.offset}))`,
          );
        } else {
          propState.needsNatSub = true;
          propRecoveredPrelude.push(
            `\t${ri.goLocal} := _owlNatSub_${fileSlug}(${srcGo}.${ri.methodName}(), uint64(${ri.offset}))`,
          );
        }
      } else {
        propRecoveredPrelude.push(`\t${ri.goLocal} := ${srcGo}.${ri.methodName}()`);
      }
    }

    // 3. Proof-gated public entrypoint (verifies unexported proof token + re-checks decidable preconditions)
    const prfParam = makeFreshLocal("prf", new Set(dataParams.map((d) => d.goParam)), reservedGlobals);
    const gatedParams = paramSig ? `${paramSig}, ${prfParam} ${proofName}${tpUse}` : `${prfParam} ${proofName}${tpUse}`;
    lines.push(`func ${goName}${tpDecl}(${gatedParams}) ${retGo} {`);
    const mismatchConds: string[] = [`!${prfParam}._owlVerifiedByKernel`];
    const natValidConds: string[] = [];
    for (const dp of dataParams) {
      if (intMode === "big" && dp.valTy.tag === "VPrimType" && dp.valTy.kind === "Nat") {
        emitState.needsBigMath = true;
        propState.needsBigMath = true;
        natValidConds.push(`_owlBigValidNat_${fileSlug}(${dp.goParam})`);
        mismatchConds.push(`!_owlBigValidNat_${fileSlug}(${dp.goParam})`);
      }
      if (
        intMode === "big" &&
        dp.valTy.tag === "VPrimType" &&
        (dp.valTy.kind === "Nat" || dp.valTy.kind === "Int")
      ) {
        emitState.needsBigMath = true;
        mismatchConds.push(`_owlBigCmp_${fileSlug}(${prfParam}.${dp.proofField}, ${dp.goParam}) != 0`);
      } else if (isComparableValue(dp.valTy, fnGlobals, globalEnumDefs, intMode)) {
        mismatchConds.push(`${prfParam}.${dp.proofField} != ${dp.goParam}`);
      } else if (intMode === "big") {
        emitState.needsBigDeepEqual = true;
        mismatchConds.push(`!_owlBigDeepEqual_${fileSlug}(${prfParam}.${dp.proofField}, ${dp.goParam})`);
      } else {
        emitState.needsReflect = true;
        mismatchConds.push(`!reflect.DeepEqual(${prfParam}.${dp.proofField}, ${dp.goParam})`);
      }
    }
    if (allDecidable && boolChecks.length > 0) {
      lines.push(...propRecoveredPrelude);
      mismatchConds.push(`!(${boolChecks.join(" && ")})`);
    }
    lines.push(`\tif ${mismatchConds.join(" || ")} {`);
    lines.push(
      `\t\tpanic(${JSON.stringify(
        `[Owl Runtime Guard] invalid or mismatched ${proofName}; call Check${goName} or Try${goName}`,
      )})`,
    );
    lines.push("\t}");
    lines.push(`\treturn ${internalName}${tpUse}(${dataParams.map((d) => d.goParam).join(", ")})`);
    lines.push("}");

    if (allDecidable) {
      mergeFlags(emitState, propState);

      lines.push("");
      lines.push(`func Check${goName}${tpDecl}(${paramSig}) (${proofName}${tpUse}, bool) {`);
      lines.push(...propRecoveredPrelude);
      for (const dp of dataParams) {
        if (!propState.usedLocals.has(dp.goParam)) {
          lines.push(`\t_ = ${dp.goParam}`);
        }
      }
      const allCheckConds = [...natValidConds, ...boolChecks];
      if (allCheckConds.length > 0) {
        lines.push(`\tif !(${allCheckConds.join(" && ")}) {`);
        lines.push(`\t\treturn ${proofName}${tpUse}{}, false`);
        lines.push("\t}");
      }
      const fieldInits = [
        "_owlVerifiedByKernel: true",
        ...dataParams.map((d) => {
          if (
            intMode === "big" &&
            d.valTy.tag === "VPrimType" &&
            (d.valTy.kind === "Nat" || d.valTy.kind === "Int")
          ) {
            emitState.needsBigMath = true;
            return `${d.proofField}: _owlBigClone_${fileSlug}(${d.goParam})`;
          }
          if (intMode === "big" && !isComparableValue(d.valTy, fnGlobals, globalEnumDefs, intMode)) {
            emitState.needsBigDeepEqual = true;
            return `${d.proofField}: _owlBigCloneAny_${fileSlug}(${d.goParam})`;
          }
          return `${d.proofField}: ${d.goParam}`;
        }),
      ];
      lines.push(`\treturn ${proofName}${tpUse}{${fieldInits.join(", ")}}, true`);
      lines.push("}");

      lines.push("");
      lines.push(`func Try${goName}${tpDecl}(${paramSig}) (${retGo}, bool) {`);
      const callArgs = dataParams.map((d) => d.goParam).join(", ");
      lines.push(`\tprf, ok := Check${goName}${tpUse}(${callArgs})`);
      lines.push("\tif !ok {");
      lines.push(`\t\tvar zero ${retGo}`);
      lines.push("\t\treturn zero, false");
      lines.push("\t}");
      lines.push(`\treturn ${goName}${tpUse}(${callArgs ? `${callArgs}, prf` : "prf"}), true`);
      lines.push("}");
    }
  }

  mergeFlags(sharedStateFlags, emitState);
  return lines;
}

export function generateGoFromPrograms(
  programs: ReadonlyArray<CheckedProgram>,
  options?: GenerateGoOptions,
): string {
  const pkgName = sanitizeGoPackageIdent(options?.packageName ?? "owlgen");
  const intMode: GoIntMode = options?.intMode ?? "fixed";
  const fileSlug = (options?.fileSlug ?? sanitizeFileSlug(options?.sourceName ?? "owl")).replace(
    /[^A-Za-z0-9_]/g,
    "_",
  );
  const externalSamePkgNames = options?.externalSamePkgNames ?? new Set<string>();
  const collected = collectMergedProgramDecls(programs, externalSamePkgNames);

  const emittedDecls = new Set<string>(collected.emitOrder);
  for (const ext of externalSamePkgNames) {
    emittedDecls.add(ext);
  }

  const reservedGlobals = new Set<string>();
  for (const name of emittedDecls) {
    const g = collected.globals.get(name);
    reservedGlobals.add(toGoExportedName(name));
    if (g?.tag === "Fn") {
      reservedGlobals.add(`_owl_${toGoPrivateName(name)}`);
      reservedGlobals.add(`Check${toGoExportedName(name)}`);
      reservedGlobals.add(`Try${toGoExportedName(name)}`);
      reservedGlobals.add(`${toGoExportedName(name)}Proof`);
    } else if (g?.tag === "Enum") {
      for (const v of g.variants) {
        const vn = `${toGoExportedName(name)}${toGoExportedName(v.name)}`;
        reservedGlobals.add(vn);
        reservedGlobals.add(`New${vn}`);
      }
    }
  }

  const sharedFlags = createEmptySharedFlags();
  const refCheckState = createEmitState(
    fileSlug,
    intMode,
    collected.globals,
    collected.enumDefs,
    emittedDecls,
    reservedGlobals,
    new Set(),
  );

  const claimedGoSymbols = new Map<string, GoSymbolOrigin>(options?.externalSamePkgGoSymbols);
  const declChunks: string[][] = [];
  for (const canonName of collected.emitOrder) {
    const entry = collected.globals.get(canonName);
    if (!entry) continue;
    let lines: string[] = [];
    if (entry.tag === "TypeAlias") {
      lines = emitTypeAliasGo(
        entry,
        emittedDecls,
        collected.globals,
        collected.enumDefs,
        reservedGlobals,
        refCheckState,
      );
    } else if (entry.tag === "Enum") {
      lines = emitEnumGo(
        entry,
        emittedDecls,
        collected.globals,
        collected.enumDefs,
        fileSlug,
        intMode,
        reservedGlobals,
        sharedFlags,
      );
    } else if (entry.tag === "Fn") {
      lines = emitFnGo(
        entry,
        emittedDecls,
        reservedGlobals,
        collected.enumDefs,
        fileSlug,
        intMode,
        sharedFlags,
      );
    }
    if (lines.length === 0) continue;
    for (const { symbol, declLabel } of extractEmittedTopLevelGoSymbols(lines, entry)) {
      const currentOrigin: GoSymbolOrigin = {
        declLabel,
        ...(options?.sourceName ? { sourceName: options.sourceName } : {}),
      };
      const existing = claimedGoSymbols.get(symbol);
      if (existing) {
        throw new OwlError(
          "Codegen",
          `Go symbol collision in package '${pkgName}': Go identifier '${symbol}' is generated by both ${formatGoSymbolOrigin(existing)} and ${formatGoSymbolOrigin(currentOrigin)}. Rename one of the declarations before casting to Go.`,
        );
      }
      claimedGoSymbols.set(symbol, currentOrigin);
    }
    declChunks.push(lines);
  }

  mergeFlags(sharedFlags, refCheckState);

  const headerLines: string[] = [
    "// Code generated by Owl (hoo -> go). DO NOT EDIT.",
  ];
  if (options?.sourceName) {
    headerLines.push(`// Source: ${options.sourceName}`);
  }
  if (collected.laws.length > 0) {
    headerLines.push("//");
    headerLines.push("// Verified Owl Laws:");
    for (const l of collected.laws) {
      headerLines.push(`//   - ${l.signature}`);
    }
  }
  headerLines.push("");
  headerLines.push(`package ${pkgName}`);

  const imports: string[] = [];
  if (sharedFlags.needsBigMath || sharedFlags.needsBigDeepEqual) {
    imports.push('"math/big"');
  }
  if (sharedFlags.needsNatAdd || sharedFlags.needsNatMul) {
    imports.push('"math/bits"');
  }
  if (sharedFlags.needsReflect || sharedFlags.needsBigDeepEqual) {
    imports.push('"reflect"');
  }
  if (imports.length === 1) {
    headerLines.push("");
    headerLines.push(`import ${imports[0]}`);
  } else if (imports.length > 1) {
    headerLines.push("");
    headerLines.push("import (");
    for (const imp of imports) {
      headerLines.push(`\t${imp}`);
    }
    headerLines.push(")");
  }

  if (sharedFlags.needsBigMath || sharedFlags.needsBigDeepEqual) {
    headerLines.push("");
    headerLines.push(
      `func _owlBigNorm_${fileSlug}(x *big.Int) *big.Int {`,
      "\tif x == nil {",
      "\t\treturn new(big.Int)",
      "\t}",
      "\treturn x",
      "}",
      "",
      `func _owlBigClone_${fileSlug}(x *big.Int) *big.Int {`,
      "\tif x == nil {",
      "\t\treturn new(big.Int)",
      "\t}",
      "\treturn new(big.Int).Set(x)",
      "}",
      "",
      `func _owlBigValidNat_${fileSlug}(x *big.Int) bool {`,
      "\treturn x != nil && x.Sign() >= 0",
      "}",
      "",
      `func _owlBigLit_${fileSlug}(s string) *big.Int {`,
      "\tv, ok := new(big.Int).SetString(s, 10)",
      "\tif !ok {",
      '\t\tpanic("[Owl Arithmetic Error] invalid big.Int literal")',
      "\t}",
      "\treturn v",
      "}",
      "",
      `func _owlBigCmp_${fileSlug}(a, b *big.Int) int {`,
      `\treturn _owlBigNorm_${fileSlug}(a).Cmp(_owlBigNorm_${fileSlug}(b))`,
      "}",
      "",
      `func _owlBigAdd_${fileSlug}(a, b *big.Int) *big.Int {`,
      `\treturn new(big.Int).Add(_owlBigNorm_${fileSlug}(a), _owlBigNorm_${fileSlug}(b))`,
      "}",
      "",
      `func _owlBigSub_${fileSlug}(a, b *big.Int) *big.Int {`,
      `\treturn new(big.Int).Sub(_owlBigNorm_${fileSlug}(a), _owlBigNorm_${fileSlug}(b))`,
      "}",
      "",
      `func _owlBigNatSub_${fileSlug}(a, b *big.Int) *big.Int {`,
      `\tan := _owlBigNorm_${fileSlug}(a)`,
      `\tbn := _owlBigNorm_${fileSlug}(b)`,
      "\tif an.Cmp(bn) <= 0 {",
      "\t\treturn new(big.Int)",
      "\t}",
      "\treturn new(big.Int).Sub(an, bn)",
      "}",
      "",
      `func _owlBigMul_${fileSlug}(a, b *big.Int) *big.Int {`,
      `\treturn new(big.Int).Mul(_owlBigNorm_${fileSlug}(a), _owlBigNorm_${fileSlug}(b))`,
      "}",
      "",
      `func _owlBigNeg_${fileSlug}(a *big.Int) *big.Int {`,
      `\treturn new(big.Int).Neg(_owlBigNorm_${fileSlug}(a))`,
      "}",
      "",
      `func _owlBigDiv_${fileSlug}(a, b *big.Int) *big.Int {`,
      `\tbn := _owlBigNorm_${fileSlug}(b)`,
      "\tif bn.Sign() == 0 {",
      "\t\treturn new(big.Int)",
      "\t}",
      `\treturn new(big.Int).Div(_owlBigNorm_${fileSlug}(a), bn)`,
      "}",
      "",
      `func _owlBigMod_${fileSlug}(a, b *big.Int) *big.Int {`,
      `\tan := _owlBigNorm_${fileSlug}(a)`,
      `\tbn := _owlBigNorm_${fileSlug}(b)`,
      "\tif bn.Sign() == 0 {",
      "\t\treturn new(big.Int).Set(an)",
      "\t}",
      "\treturn new(big.Int).Mod(an, bn)",
      "}",
    );
  }
  if (sharedFlags.needsBigDeepEqual) {
    headerLines.push("");
    headerLines.push(
      `var _owlBigIntType_${fileSlug} = reflect.TypeOf((*big.Int)(nil))`,
      "",
      `func _owlBigDeepEqual_${fileSlug}(a, b any) bool {`,
      `\treturn _owlBigDeepEqualVal_${fileSlug}(reflect.ValueOf(a), reflect.ValueOf(b))`,
      "}",
      "",
      `func _owlBigDeepEqualVal_${fileSlug}(va, vb reflect.Value) bool {`,
      "\tif !va.IsValid() || !vb.IsValid() {",
      "\t\treturn va.IsValid() == vb.IsValid()",
      "\t}",
      "\tfor va.Kind() == reflect.Interface {",
      "\t\tif va.IsNil() { va = reflect.Value{}; break }",
      "\t\tva = va.Elem()",
      "\t}",
      "\tfor vb.Kind() == reflect.Interface {",
      "\t\tif vb.IsNil() { vb = reflect.Value{}; break }",
      "\t\tvb = vb.Elem()",
      "\t}",
      "\tif !va.IsValid() || !vb.IsValid() {",
      "\t\treturn va.IsValid() == vb.IsValid()",
      "\t}",
      "\tif va.Type() != vb.Type() {",
      "\t\treturn false",
      "\t}",
      `\tif va.Type() == _owlBigIntType_${fileSlug} {`,
      `\t\treturn _owlBigCmp_${fileSlug}(va.Interface().(*big.Int), vb.Interface().(*big.Int)) == 0`,
      "\t}",
      "\tswitch va.Kind() {",
      "\tcase reflect.Ptr:",
      "\t\tif va.IsNil() || vb.IsNil() {",
      "\t\t\treturn va.IsNil() == vb.IsNil()",
      "\t\t}",
      `\t\treturn _owlBigDeepEqualVal_${fileSlug}(va.Elem(), vb.Elem())`,
      "\tcase reflect.Struct:",
      "\t\tfor i := 0; i < va.NumField(); i++ {",
      `\t\t\tif !_owlBigDeepEqualVal_${fileSlug}(va.Field(i), vb.Field(i)) {`,
      "\t\t\t\treturn false",
      "\t\t\t}",
      "\t\t}",
      "\t\treturn true",
      "\tcase reflect.Slice, reflect.Array:",
      "\t\tif va.Len() != vb.Len() {",
      "\t\t\treturn false",
      "\t\t}",
      "\t\tfor i := 0; i < va.Len(); i++ {",
      `\t\t\tif !_owlBigDeepEqualVal_${fileSlug}(va.Index(i), vb.Index(i)) {`,
      "\t\t\t\treturn false",
      "\t\t\t}",
      "\t\t}",
      "\t\treturn true",
      "\tdefault:",
      "\t\tif va.CanInterface() && vb.CanInterface() {",
      "\t\t\treturn reflect.DeepEqual(va.Interface(), vb.Interface())",
      "\t\t}",
      "\t\treturn reflect.DeepEqual(va, vb)",
      "\t}",
      "}",
      "",
      `func _owlBigCloneAny_${fileSlug}[T any](v T) T {`,
      `\tcloned := _owlBigCloneVal_${fileSlug}(reflect.ValueOf(v))`,
      "\tif !cloned.IsValid() {",
      "\t\tvar zero T",
      "\t\treturn zero",
      "\t}",
      "\treturn cloned.Interface().(T)",
      "}",
      "",
      `func _owlBigCloneVal_${fileSlug}(v reflect.Value) reflect.Value {`,
      "\tif !v.IsValid() {",
      "\t\treturn v",
      "\t}",
      `\tif v.Type() == _owlBigIntType_${fileSlug} {`,
      `\t\treturn reflect.ValueOf(_owlBigClone_${fileSlug}(v.Interface().(*big.Int)))`,
      "\t}",
      "\tswitch v.Kind() {",
      "\tcase reflect.Interface:",
      "\t\tif v.IsNil() { return v }",
      `\t\tinner := _owlBigCloneVal_${fileSlug}(v.Elem())`,
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tout.Set(inner)",
      "\t\treturn out",
      "\tcase reflect.Ptr:",
      "\t\tif v.IsNil() { return v }",
      "\t\tout := reflect.New(v.Type().Elem())",
      `\t\tout.Elem().Set(_owlBigCloneVal_${fileSlug}(v.Elem()))`,
      "\t\treturn out",
      "\tcase reflect.Struct:",
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tfor i := 0; i < v.NumField(); i++ {",
      "\t\t\tif out.Field(i).CanSet() {",
      `\t\t\t\tout.Field(i).Set(_owlBigCloneVal_${fileSlug}(v.Field(i)))`,
      "\t\t\t}",
      "\t\t}",
      "\t\treturn out",
      "\tcase reflect.Slice:",
      "\t\tif v.IsNil() { return v }",
      "\t\tout := reflect.MakeSlice(v.Type(), v.Len(), v.Len())",
      "\t\tfor i := 0; i < v.Len(); i++ {",
      `\t\t\tout.Index(i).Set(_owlBigCloneVal_${fileSlug}(v.Index(i)))`,
      "\t\t}",
      "\t\treturn out",
      "\tdefault:",
      "\t\treturn v",
      "\t}",
      "}",
    );
  }
  if (sharedFlags.needsNatAdd) {
    headerLines.push("");
    headerLines.push(
      `func _owlNatAdd_${fileSlug}(a, b uint64) uint64 {`,
      "\tsum, carry := bits.Add64(a, b, 0)",
      "\tif carry != 0 {",
      '\t\tpanic("[Owl Arithmetic Overflow] uint64 addition overflow")',
      "\t}",
      "\treturn sum",
      "}",
    );
  }
  if (sharedFlags.needsNatSub) {
    headerLines.push("");
    headerLines.push(
      `func _owlNatSub_${fileSlug}(a, b uint64) uint64 {`,
      "\tif a > b {",
      "\t\treturn a - b",
      "\t}",
      "\treturn 0",
      "}",
    );
  }
  if (sharedFlags.needsNatMul) {
    headerLines.push("");
    headerLines.push(
      `func _owlNatMul_${fileSlug}(a, b uint64) uint64 {`,
      "\thi, lo := bits.Mul64(a, b)",
      "\tif hi != 0 {",
      '\t\tpanic("[Owl Arithmetic Overflow] uint64 multiplication overflow")',
      "\t}",
      "\treturn lo",
      "}",
    );
  }
  if (sharedFlags.needsNatDiv) {
    headerLines.push("");
    headerLines.push(
      `func _owlNatDiv_${fileSlug}(a, b uint64) uint64 {`,
      "\tif b == 0 {",
      "\t\treturn 0",
      "\t}",
      "\treturn a / b",
      "}",
    );
  }
  if (sharedFlags.needsNatMod) {
    headerLines.push("");
    headerLines.push(
      `func _owlNatMod_${fileSlug}(a, b uint64) uint64 {`,
      "\tif b == 0 {",
      "\t\treturn a",
      "\t}",
      "\treturn a % b",
      "}",
    );
  }
  if (sharedFlags.needsIntAdd) {
    headerLines.push("");
    headerLines.push(
      `func _owlIntAdd_${fileSlug}(a, b int64) int64 {`,
      "\tif (b > 0 && a > (1<<63-1)-b) || (b < 0 && a < (-1<<63)-b) {",
      '\t\tpanic("[Owl Arithmetic Overflow] int64 addition overflow")',
      "\t}",
      "\treturn a + b",
      "}",
    );
  }
  if (sharedFlags.needsIntSub) {
    headerLines.push("");
    headerLines.push(
      `func _owlIntSub_${fileSlug}(a, b int64) int64 {`,
      "\tif (b < 0 && a > (1<<63-1)+b) || (b > 0 && a < (-1<<63)+b) {",
      '\t\tpanic("[Owl Arithmetic Overflow] int64 subtraction overflow")',
      "\t}",
      "\treturn a - b",
      "}",
    );
  }
  if (sharedFlags.needsIntNeg) {
    headerLines.push("");
    headerLines.push(
      `func _owlIntNeg_${fileSlug}(a int64) int64 {`,
      "\tif a == -1<<63 {",
      '\t\tpanic("[Owl Arithmetic Overflow] int64 negation overflow")',
      "\t}",
      "\treturn -a",
      "}",
    );
  }
  if (sharedFlags.needsIntMul) {
    headerLines.push("");
    headerLines.push(
      `func _owlIntMul_${fileSlug}(a, b int64) int64 {`,
      "\tif a == 0 || b == 0 {",
      "\t\treturn 0",
      "\t}",
      "\tres := a * b",
      "\tif (a == -1 && b == -1<<63) || (b == -1 && a == -1<<63) || res/b != a {",
      '\t\tpanic("[Owl Arithmetic Overflow] int64 multiplication overflow")',
      "\t}",
      "\treturn res",
      "}",
    );
  }
  if (sharedFlags.needsIntDiv) {
    headerLines.push("");
    headerLines.push(
      `func _owlIntDiv_${fileSlug}(a, b int64) int64 {`,
      "\tif b == 0 {",
      "\t\treturn 0",
      "\t}",
      "\tif a == -1<<63 && b == -1 {",
      '\t\tpanic("[Owl Arithmetic Overflow] int64 division overflow")',
      "\t}",
      "\tq := a / b",
      "\tr := a % b",
      "\tif r < 0 {",
      "\t\tif b > 0 {",
      "\t\t\treturn q - 1",
      "\t\t}",
      "\t\treturn q + 1",
      "\t}",
      "\treturn q",
      "}",
    );
  }
  if (sharedFlags.needsIntMod) {
    headerLines.push("");
    headerLines.push(
      `func _owlIntMod_${fileSlug}(a, b int64) int64 {`,
      "\tif b == 0 {",
      "\t\treturn a",
      "\t}",
      "\tif a == -1<<63 && b == -1 {",
      "\t\treturn 0",
      "\t}",
      "\tr := a % b",
      "\tif r < 0 {",
      "\t\tif b < 0 {",
      "\t\t\treturn r - b",
      "\t\t}",
      "\t\treturn r + b",
      "\t}",
      "\treturn r",
      "}",
    );
  }

  const parts: string[] = [headerLines.join("\n")];
  for (const chunk of declChunks) {
    parts.push(chunk.join("\n"));
  }
  parts.push("");

  return parts.join("\n\n").replace(/\n{3,}/g, "\n\n").trimEnd() + "\n";
}

export function generateHooGo(meta: OwlModuleMeta, options?: GenerateGoOptions): string {
  return generateGoFromPrograms([meta.checked], {
    ...options,
    sourceName: options?.sourceName ?? path.basename(meta.filePath),
    fileSlug: options?.fileSlug ?? sanitizeFileSlug(meta.filePath),
  });
}

interface SiblingHooPackageInfo {
  readonly owlNames: Set<string>;
  readonly goSymbols: Map<string, GoSymbolOrigin>;
}

function collectLocalProgramGoSymbols(
  prog: CheckedProgram,
  sourceName: string,
  fileSlug: string,
  intMode: GoIntMode,
): Map<string, GoSymbolOrigin> {
  const out = new Map<string, GoSymbolOrigin>();
  const emittedDecls = new Set<string>();
  for (const v of prog.globals.values()) {
    if (v.tag !== "Law") {
      emittedDecls.add(v.name);
    }
  }
  const reservedGlobals = new Set<string>();
  const sharedFlags = createEmptySharedFlags();
  const refCheckState = createEmitState(
    fileSlug,
    intMode,
    prog.globals,
    prog.enumDefs,
    emittedDecls,
    reservedGlobals,
    new Set(),
  );

  for (const name of prog.declOrder) {
    const entry = prog.globals.get(name);
    if (!entry || entry.tag === "Law") continue;
    let lines: string[] = [];
    if (entry.tag === "TypeAlias") {
      lines = emitTypeAliasGo(
        entry,
        emittedDecls,
        prog.globals,
        prog.enumDefs,
        reservedGlobals,
        refCheckState,
      );
    } else if (entry.tag === "Enum") {
      lines = emitEnumGo(
        entry,
        emittedDecls,
        prog.globals,
        prog.enumDefs,
        fileSlug,
        intMode,
        reservedGlobals,
        sharedFlags,
      );
    } else if (entry.tag === "Fn") {
      lines = emitFnGo(
        entry,
        emittedDecls,
        reservedGlobals,
        prog.enumDefs,
        fileSlug,
        intMode,
        sharedFlags,
      );
    }
    if (lines.length === 0) continue;
    for (const { symbol, declLabel } of extractEmittedTopLevelGoSymbols(lines, entry)) {
      if (!out.has(symbol)) {
        out.set(symbol, { declLabel, sourceName });
      }
    }
  }

  return out;
}

function collectSiblingHooPackageInfo(
  dir: string,
  excludeAbsPath: string | null,
  targetPkgName: string,
  options?: {
    readonly sourceOverrides?: ReadonlyMap<string, string>;
    readonly explicitPackageName?: string;
    readonly intModeOverride?: GoIntMode;
    readonly siblingHooFiles?: ReadonlyArray<string>;
  },
): SiblingHooPackageInfo {
  const owlNames = new Set<string>();
  const goSymbols = new Map<string, GoSymbolOrigin>();
  const resolvedDir = path.resolve(dir);
  const resolvedExclude = excludeAbsPath ? path.resolve(excludeAbsPath) : null;
  const explicitSiblingSet = new Set(
    (options?.siblingHooFiles ?? []).map((p) => path.resolve(p)),
  );
  const candidateFiles = new Set<string>();
  try {
    for (const f of fs.readdirSync(resolvedDir)) {
      if (f.endsWith(".hoo")) {
        candidateFiles.add(path.resolve(resolvedDir, f));
      }
    }
  } catch {
    if (explicitSiblingSet.size === 0) {
      return { owlNames, goSymbols };
    }
  }
  for (const abs of explicitSiblingSet) {
    if (path.dirname(abs) === resolvedDir && abs.endsWith(".hoo")) {
      candidateFiles.add(abs);
    }
  }

  for (const abs of [...candidateFiles].sort()) {
    if (resolvedExclude && abs === resolvedExclude) {
      continue;
    }
    let src: string;
    try {
      src = options?.sourceOverrides?.get(abs) ?? fs.readFileSync(abs, "utf8");
    } catch {
      continue;
    }
    if (!explicitSiblingSet.has(abs) && !shouldAutoSyncHooGo(abs, src)) {
      continue;
    }
    const siblingPkg = resolveGoPackageName(abs, src, options?.explicitPackageName);
    if (siblingPkg !== targetPkgName) {
      continue;
    }
    try {
      const meta = loadHooModule(
        abs,
        options?.sourceOverrides ? { sourceOverrides: options.sourceOverrides } : undefined,
      );
      for (const name of meta.checked.declOrder) {
        const entry = meta.checked.globals.get(name);
        if (entry && entry.tag !== "Law") {
          owlNames.add(entry.name);
        }
      }
      const siblingIntMode = resolveGoIntMode(src, options?.intModeOverride);
      const localGoSyms = collectLocalProgramGoSymbols(
        meta.checked,
        path.basename(abs),
        sanitizeFileSlug(abs),
        siblingIntMode,
      );
      for (const [sym, origin] of localGoSyms) {
        if (!goSymbols.has(sym)) {
          goSymbols.set(sym, origin);
        }
      }
    } catch {
      // Ignore broken sibling during partial edit
    }
  }
  return { owlNames, goSymbols };
}

export function compileHooFileToGo(
  hooFilePath: string,
  options?: {
    readonly packageName?: string;
    readonly sourceOverrides?: ReadonlyMap<string, string>;
    readonly intMode?: GoIntMode;
    readonly siblingHooFiles?: ReadonlyArray<string>;
  },
): HooToGoCompileResult {
  const absPath = path.resolve(hooFilePath);
  const sourceText = options?.sourceOverrides?.get(absPath) ?? fs.readFileSync(absPath, "utf8");
  const pkgName = resolveGoPackageName(absPath, sourceText, options?.packageName);
  const intMode = resolveGoIntMode(sourceText, options?.intMode);
  const meta = loadHooModule(
    absPath,
    options?.sourceOverrides ? { sourceOverrides: options.sourceOverrides } : undefined,
  );
  const siblingInfo = collectSiblingHooPackageInfo(path.dirname(absPath), absPath, pkgName, {
    ...(options?.sourceOverrides ? { sourceOverrides: options.sourceOverrides } : {}),
    ...(options?.packageName !== undefined ? { explicitPackageName: options.packageName } : {}),
    ...(options?.intMode !== undefined ? { intModeOverride: options.intMode } : {}),
    ...(options?.siblingHooFiles ? { siblingHooFiles: options.siblingHooFiles } : {}),
  });
  const goCode = generateHooGo(meta, {
    packageName: pkgName,
    sourceName: path.basename(absPath),
    fileSlug: sanitizeFileSlug(absPath),
    externalSamePkgNames: siblingInfo.owlNames,
    externalSamePkgGoSymbols: siblingInfo.goSymbols,
    intMode,
  });
  return {
    goCode,
    outPath: getHooGoOutPath(absPath),
    packageName: pkgName,
  };
}

function buildInlineImportResolver(
  baseDir: string,
  sourceOverrides?: ReadonlyMap<string, string>,
): NonNullable<CheckOptions["importResolver"]> {
  return (specifier, span) => {
    const targetPath = path.resolve(baseDir, specifier);
    try {
      const childMeta = loadHooModule(
        targetPath,
        sourceOverrides ? { sourceOverrides } : undefined,
      );
      return metaToImportedInfo(childMeta);
    } catch (err) {
      if (err instanceof OwlError) {
        throw err;
      }
      const msg = err instanceof Error ? err.message : String(err);
      throw new OwlError("Module", `Failed to import '${specifier}': ${msg}`, undefined, span);
    }
  };
}

function hasCustomHooInlineDecl(dir: string): boolean {
  try {
    const files = fs
      .readdirSync(dir)
      .filter((f) => f.endsWith(".go") && !isGeneratedGoFilename(f));
    for (const f of files) {
      const text = stripGoComments(fs.readFileSync(path.join(dir, f), "utf8"));
      if (/\bfunc\s+hooInline\s*\(/.test(text)) {
        return true;
      }
    }
  } catch {
    // Ignore errors
  }
  return false;
}

export function generateGoInlineStub(packageName: string): string {
  return [
    "// Code generated by Owl (hoo -> go). DO NOT EDIT.",
    "",
    `package ${sanitizeGoPackageIdent(packageName)}`,
    "",
    "func hooInline(string) struct{} { return struct{}{} }",
    "",
  ].join("\n");
}

export function analyzeGoInlineRegions(
  goFilePath: string,
  goSource: string,
  sourceOverrides?: ReadonlyMap<string, string>,
): {
  readonly regions: ReadonlyArray<HooRegion>;
  readonly programs: ReadonlyArray<CheckedProgram>;
} {
  const absPath = path.resolve(goFilePath);
  const baseDir = path.dirname(absPath);
  const regions = extractHooRegions(goSource, { language: "go" });
  const priorModules = new Map<string, ImportedModuleInfo>();
  const programs: CheckedProgram[] = [];
  const importResolver = buildInlineImportResolver(baseDir, sourceOverrides);

  for (const region of regions) {
    const modules = new Map<string, ImportedModuleInfo>();
    for (const dep of region.deps) {
      const mod = priorModules.get(dep.sourceIdent);
      if (mod) {
        modules.set(dep.alias, mod);
      }
    }
    const checkOptions: CheckOptions = {
      moduleId: absPath,
      ...(modules.size > 0 ? { modules } : {}),
      importResolver,
    };
    const analysis = analyzeHoo(region.code, checkOptions);
    if (analysis.diagnostics.length > 0) {
      const first = analysis.diagnostics[0]!;
      throw new OwlError(first.phase, first.message, region.code, first.span);
    }
    const checked = checkProgram(parseProgram(region.code), region.code, undefined, checkOptions);
    programs.push(checked);
    if (region.bindingName) {
      priorModules.set(region.bindingName, analysis.moduleInfo);
    }
  }

  return { regions, programs };
}

export function compileGoInlineFileToGo(
  goFilePath: string,
  options?: {
    readonly packageName?: string;
    readonly sourceOverrides?: ReadonlyMap<string, string>;
    readonly intMode?: GoIntMode;
    readonly siblingHooFiles?: ReadonlyArray<string>;
  },
): GoInlineCompileResult {
  const absPath = path.resolve(goFilePath);
  const baseDir = path.dirname(absPath);
  const goSource = options?.sourceOverrides?.get(absPath) ?? fs.readFileSync(absPath, "utf8");
  const pkgName = resolveGoPackageName(absPath, goSource, options?.packageName);
  const { regions, programs } = analyzeGoInlineRegions(absPath, goSource, options?.sourceOverrides);
  const intMode = resolveGoIntMode(
    `${regions.map((r) => r.code).join("\n")}\n${goSource}`,
    options?.intMode,
  );
  const siblingInfo = collectSiblingHooPackageInfo(baseDir, null, pkgName, {
    ...(options?.sourceOverrides ? { sourceOverrides: options.sourceOverrides } : {}),
    ...(options?.packageName !== undefined ? { explicitPackageName: options.packageName } : {}),
    ...(options?.intMode !== undefined ? { intModeOverride: options.intMode } : {}),
    ...(options?.siblingHooFiles ? { siblingHooFiles: options.siblingHooFiles } : {}),
  });

  const goCode = generateGoFromPrograms(programs, {
    packageName: pkgName,
    sourceName: path.basename(absPath),
    fileSlug: sanitizeFileSlug(absPath),
    externalSamePkgNames: siblingInfo.owlNames,
    externalSamePkgGoSymbols: siblingInfo.goSymbols,
    intMode,
  });

  const usesHooInline = regions.some((r) => r.callee === "hooInline");
  const needsInlineStub = usesHooInline && !hasCustomHooInlineDecl(baseDir);

  return {
    goCode,
    outPath: getHooGoOutPath(absPath),
    packageName: pkgName,
    regionCount: regions.length,
    needsInlineStub,
    ...(needsInlineStub
      ? {
          inlineStubCode: generateGoInlineStub(pkgName),
          inlineStubPath: path.join(baseDir, "hoo_inline.gen.go"),
        }
      : {}),
  };
}
