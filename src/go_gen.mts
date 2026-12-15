import fs from "node:fs";
import path from "node:path";
import { analyzeHoo } from "./analysis.mts";
import type { CoreMatchCase, CoreTerm } from "./ast.mts";
import { checkProgram, type CheckOptions, type CheckedProgram, type ImportedModuleInfo } from "./check.mts";
import {
  classifyEnumUniformValueParams,
  classifyEnumVariantFields,
  valueDomainMentionsLevel,
} from "./codegen.mts";
import { OwlError } from "./errors.mts";
import { extractHooRegions, type HooRegion } from "./lsp/regions.mts";
import { loadHooModule, metaToImportedInfo, type OwlModuleMeta } from "./module.mts";
import {
  applyClosure,
  areDefinitelyDisjoint,
  buildUnivSubst,
  conv,
  evalCore,
  makeNeutralVar,
  prettyCore,
  projectField,
  quote,
  resolveGlobalTerm,
  type GlobalEntry,
  type GlobalEnumDef,
  type GlobalEnumVariant,
  type GlobalEnv,
  type GlobalFnDef,
  type GlobalTypeDef,
  type Value,
} from "./nbe.mts";
import { parseProgram } from "./parser.mts";
import { levelOfSort, normalizeLevel, substLevel } from "./universe.mts";

const GO_LANGUAGE_KEYWORDS = new Set([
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
]);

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

export interface GoNameBinding {
  readonly goName: string;
  readonly internalName?: string;
  readonly variantNames?: ReadonlyMap<string, string>;
}

export interface GoSymbolSink {
  names: Set<string>;
  entries: Map<string, GoNameBinding>;
}

export interface GenerateGoOptions {
  readonly packageName?: string;
  readonly sourceName?: string;
  readonly fileSlug?: string;
  readonly buildConstraints?: ReadonlyArray<string>;
  readonly externalSamePkgNames?: ReadonlySet<string>;
  readonly reservedSamePkgNames?: ReadonlySet<string>;
  readonly externalSamePkgGoNames?: ReadonlyMap<string, GoNameBinding>;
  readonly externalSamePkgGoSymbols?: ReadonlyMap<string, GoSymbolOrigin>;
  readonly symbolSink?: GoSymbolSink;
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
  readonly emittedSymbols?: ReadonlySet<string>;
  readonly generatedGoNames?: ReadonlySet<string>;
  readonly generatedGoEntries?: ReadonlyMap<string, GoNameBinding>;
}

export interface HooToGoCompileResult {
  readonly goCode: string;
  readonly outPath: string;
  readonly packageName: string;
  readonly emittedSymbols?: ReadonlySet<string>;
  readonly generatedGoNames?: ReadonlySet<string>;
  readonly generatedGoEntries?: ReadonlyMap<string, GoNameBinding>;
}

function stripGoComments(source: string): string {
  let out = "";
  let i = 0;
  while (i < source.length) {
    const ch = source[i]!;
    if (ch === "/" && source[i + 1] === "/") {
      out += " ";
      i += 2;
      while (i < source.length && source[i] !== "\n" && source[i] !== "\r") {
        out += " ";
        i += 1;
      }
      continue;
    }
    if (ch === "/" && source[i + 1] === "*") {
      out += " ";
      i += 2;
      while (i < source.length && !(source[i] === "*" && source[i + 1] === "/")) {
        out += source[i] === "\n" ? "\n" : " ";
        i += 1;
      }
      if (i < source.length) {
        out += " ";
        i += 2;
      }
      continue;
    }
    out += ch;
    i += 1;
  }
  return out;
}

function stripGoCommentsAndStringLiterals(source: string): string {
  let out = "";
  let i = 0;
  while (i < source.length) {
    const ch = source[i]!;
    if (ch === "/" && source[i + 1] === "/") {
      out += "  ";
      i += 2;
      while (i < source.length && source[i] !== "\n") { out += " "; i += 1; }
      continue;
    }
    if (ch === "/" && source[i + 1] === "*") {
      out += "  ";
      i += 2;
      while (i < source.length && !(source[i] === "*" && source[i + 1] === "/")) {
        out += source[i] === "\n" ? "\n" : " ";
        i += 1;
      }
      if (i < source.length) { out += "  "; i += 2; }
      continue;
    }
    if (ch === '"' || ch === "'" || ch === "`") {
      const q = ch;
      out += " ";
      i += 1;
      while (i < source.length) {
        if (q !== "`" && source[i] === "\\") {
          out += "  ";
          i += 2;
          continue;
        }
        if (source[i] === q) { out += " "; i += 1; break; }
        out += source[i] === "\n" ? "\n" : " ";
        i += 1;
      }
      continue;
    }
    out += ch;
    i += 1;
  }
  return out;
}

const GO_IDENT_RE = /^[\p{L}_][\p{L}\p{N}_]*$/u;

function isLegalGoPackageIdent(name: string): boolean {
  return GO_IDENT_RE.test(name) && name !== "_" && !GO_LANGUAGE_KEYWORDS.has(name);
}

export function extractGoPackageDecl(goSource: string): string | null {
  const stripped = stripGoComments(goSource);
  const m = /^\s*package\s+([\p{L}_][\p{L}\p{N}_]*)(?![\p{L}\p{N}_])/mu.exec(stripped);
  return m?.[1] ?? null;
}

export function extractHooGoPackageDirective(hooSource: string): string | null {
  const m = /^\s*\/\/\s*(?:go:package|@go-package)\s+([\p{L}_][\p{L}\p{N}_]*)(?![\p{L}\p{N}_])/mu.exec(hooSource);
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
  const trimmed = raw.trim();
  if (isLegalGoPackageIdent(trimmed)) {
    return trimmed;
  }
  let clean = trimmed
    .replace(/[^\p{L}\p{N}_]+/gu, "_")
    .replace(/^_+/, "")
    .replace(/_+$/, "");
  if (!clean) clean = "owlgen";
  if (!/^[\p{L}_]/u.test(clean)) {
    clean = `pkg_${clean}`;
  }
  if (!isLegalGoPackageIdent(clean)) {
    clean = `${clean}_pkg`;
  }
  return clean;
}

function sanitizeFileSlug(filePath: string): string {
  const abs = path.resolve(filePath);
  const base = path.basename(abs).replace(/\.[^.]+$/, "");
  const suffix = abs.endsWith(".go") ? "_inline" : "_hoo";
  const raw = `${base}${suffix}`;
  const clean = raw.replace(/[^A-Za-z0-9_]+/g, "_").replace(/^_+|_+$/g, "") || "owl";
  if (/^[A-Za-z0-9_]+$/.test(raw)) {
    return clean;
  }
  let hash = 2166136261;
  for (let i = 0; i < raw.length; i++) {
    hash ^= raw.charCodeAt(i);
    hash = Math.imul(hash, 16777619) >>> 0;
  }
  return `${clean}_${hash.toString(36)}`;
}

const GO_OS_TOKENS = new Set([
  "aix", "android", "darwin", "dragonfly", "freebsd", "hurd", "illumos", "ios",
  "js", "linux", "nacl", "netbsd", "openbsd", "plan9", "solaris", "wasip1", "windows",
]);
const GO_ARCH_TOKENS = new Set([
  "386", "amd64", "amd64p32", "arm", "armbe", "arm64", "arm64be", "loong64",
  "mips", "mipsle", "mips64", "mips64le", "mips64p32", "mips64p32le", "ppc", "ppc64",
  "ppc64le", "riscv", "riscv64", "s390", "s390x", "sparc", "sparc64", "wasm",
]);

function extractGoPreambleBuildLines(source: string): string[] {
  const constraints: string[] = [];
  let inBlockComment = false;
  for (const rawLine of source.split(/\r?\n/)) {
    const startsInBlock = inBlockComment;
    let visible = "";
    let i = 0;
    while (i < rawLine.length) {
      if (inBlockComment) {
        const end = rawLine.indexOf("*/", i);
        if (end < 0) {
          i = rawLine.length;
          break;
        }
        inBlockComment = false;
        i = end + 2;
        visible += " ";
        continue;
      }
      if (rawLine.startsWith("//", i)) {
        visible += " ";
        break;
      }
      if (rawLine.startsWith("/*", i)) {
        inBlockComment = true;
        i += 2;
        visible += " ";
        continue;
      }
      visible += rawLine[i]!;
      i += 1;
    }
    const trimmedRaw = rawLine.trim();
    if (
      !startsInBlock &&
      (/^\/\/go:build\b/.test(trimmedRaw) || /^\/\/\s*\+build\b/.test(trimmedRaw))
    ) {
      constraints.push(rawLine.replace(/\r$/, ""));
    }
    if (/^package\b/.test(visible.trim())) break;
  }
  return constraints;
}

function extractGoBuildConstraints(source: string): string[] {
  return extractGoPreambleBuildLines(source);
}

function splitGoPlatformSuffix(stem: string): { readonly core: string; readonly platform: string } {
  const parts = stem.split("_");
  if (parts.length >= 3) {
    const a = parts[parts.length - 2]!;
    const b = parts[parts.length - 1]!;
    if (GO_OS_TOKENS.has(a) && GO_ARCH_TOKENS.has(b)) {
      const core = parts.slice(0, -2).join("_");
      if (core) return { core, platform: `${a}_${b}` };
    }
  }
  if (parts.length >= 2) {
    const last = parts[parts.length - 1]!;
    if (GO_OS_TOKENS.has(last) || GO_ARCH_TOKENS.has(last)) {
      const core = parts.slice(0, -1).join("_");
      if (core) return { core, platform: last };
    }
  }
  return { core: stem, platform: "" };
}

export function getHooGoOutPath(sourcePath: string): string {
  const abs = path.resolve(sourcePath);
  const dir = path.dirname(abs);
  if (abs.endsWith(".hoo")) {
    const stem = path.basename(abs, ".hoo");
    return path.join(dir, `${stem}_hoo.gen.go`);
  }
  if (abs.endsWith(".go")) {
    const isTest = abs.endsWith("_test.go");
    const stem = path.basename(abs, ".go");
    const testless = isTest ? stem.slice(0, -"_test".length) : stem;
    const { core, platform } = splitGoPlatformSuffix(testless);
    const platformPart = platform ? `_${platform}` : "";
    if (isTest) {
      let candidate = path.join(dir, `${core}_inline_hoo${platformPart}.gen_test.go`);
      if (fs.existsSync(path.join(dir, `${core}_inline.hoo`))) {
        candidate = path.join(dir, `${core}_go_inline_hoo${platformPart}.gen_test.go`);
      }
      return candidate;
    }
    let candidate = path.join(dir, `${core}_inline_hoo${platformPart}.gen.go`);
    // Avoid colliding with a standalone `<stem>_inline.hoo` which uses the same default suffix.
    if (fs.existsSync(path.join(dir, `${core}_inline.hoo`))) {
      candidate = path.join(dir, `${core}_go_inline_hoo${platformPart}.gen.go`);
    }
    return candidate;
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
    return entries.some((name) => name.endsWith(".go") && !isGeneratedGoFilename(name));
  } catch {
    return false;
  }
}

function isGeneratedGoFilename(name: string): boolean {
  return (
    /_hoo\.gen(?:_[A-Za-z0-9_]+)*\.go$/.test(name) ||
    /_inline_hoo(?:_[A-Za-z0-9_]+)*\.gen(?:_[A-Za-z0-9_]+)*\.go$/.test(name) ||
    name === "hoo_inline.gen.go" ||
    /^hoo_inline(?:_.+)?\.gen_test\.go$/.test(name)
  );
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
  readonly nbeVal: Value;
  readonly varType: Value;
  readonly refinedValue?: Value;
}

interface GoSymbolMap {
  readonly declGoNames: ReadonlyMap<GlobalEntry, string>;
  readonly declGoNamesByCanonKey: ReadonlyMap<string, string>;
  readonly fnInternalNames: ReadonlyMap<GlobalFnDef, string>;
  readonly fnInternalNamesByCanonKey: ReadonlyMap<string, string>;
  readonly enumGoNamesById: ReadonlyMap<string, string>;
  readonly variantFallbackIdxFields: ReadonlyMap<string, ReadonlyMap<number, string>>;
  readonly variantGoNames: ReadonlyMap<string, string>;
  readonly externalReservedNames: ReadonlySet<string>;
  readonly emittedEntries: ReadonlySet<GlobalEntry>;
  readonly recordAliasNames: ReadonlySet<string>;
}

const EMPTY_SYMBOL_MAP: GoSymbolMap = {
  declGoNames: new Map(),
  declGoNamesByCanonKey: new Map(),
  fnInternalNames: new Map(),
  fnInternalNamesByCanonKey: new Map(),
  enumGoNamesById: new Map(),
  variantFallbackIdxFields: new Map(),
  variantGoNames: new Map(),
  externalReservedNames: new Set(),
  emittedEntries: new Set(),
  recordAliasNames: new Set(),
};

function entryCanonicalKey(entry: GlobalEntry): string {
  if (entry.tag === "Enum" && entry.enumId) {
    return entry.enumId;
  }
  if ((entry.tag === "Fn" || entry.tag === "TypeAlias") && entry.declId) {
    return entry.declId;
  }
  return entry.name;
}

function getDeclGoName(entry: GlobalEntry, symMap: GoSymbolMap): string {
  return (
    symMap.declGoNames.get(entry) ??
    symMap.declGoNamesByCanonKey.get(entryCanonicalKey(entry)) ??
    toGoExportedName(entry.name)
  );
}

function getFnInternalGoName(def: GlobalFnDef, symMap: GoSymbolMap): string {
  return (
    symMap.fnInternalNames.get(def) ??
    symMap.fnInternalNamesByCanonKey.get(entryCanonicalKey(def)) ??
    `_owl_${toGoPrivateName(def.name)}`
  );
}

function allocGoStructFieldNames(
  names: ReadonlyArray<string>,
  reserved: ReadonlySet<string> = new Set(),
): Map<string, string> {
  const used = new Set<string>(reserved);
  const out = new Map<string, string>();
  for (const name of names) {
    const base = toGoExportedName(name);
    let candidate = base;
    let idx = 1;
    while (used.has(candidate) || GO_KEYWORDS.has(candidate)) {
      candidate = `${base}_${idx}`;
      idx += 1;
    }
    used.add(candidate);
    out.set(name, candidate);
  }
  return out;
}

function allocGoVariantFieldNames(
  variant: GlobalEnumVariant,
  fieldCls?: ReadonlyArray<{ readonly isRuntimeParam: boolean; readonly isPromotedImplicitData: boolean }>,
): Map<number, string> {
  const used = new Set<string>();
  const out = new Map<number, string>();
  for (let fi = 0; fi < variant.fields.length; fi++) {
    const f = variant.fields[fi]!;
    const cls = fieldCls?.[fi];
    if (cls && !cls.isRuntimeParam) continue;
    const base = cls?.isPromotedImplicitData ? `_owlImpl_${toGoExportedName(f.name)}` : toGoExportedName(f.name);
    let candidate = base;
    let idx = 1;
    while (used.has(candidate) || GO_KEYWORDS.has(candidate)) {
      candidate = `${base}_${idx}`;
      idx += 1;
    }
    used.add(candidate);
    out.set(fi, candidate);
  }
  return out;
}

function findRecordFieldNamesByGoName(
  goName: string,
  globals: GlobalEnv | undefined,
  knownAliases: ReadonlySet<string>,
  symMap: GoSymbolMap,
): ReadonlyArray<string> | null {
  if (!globals) return null;
  for (const entry of globals.values()) {
    if (entry.tag !== "TypeAlias" || entry.value.tag !== "VRecordType") continue;
    if (!isKnownAliasEntry(entry, knownAliases, symMap)) continue;
    if (getDeclGoName(entry, symMap) === goName) {
      return entry.value.fields.map((f) => f.name);
    }
  }
  return null;
}

function valuesMatchSimpleGo(
  a: Value,
  b: Value,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  depth = 0,
  visited = new Set<string>(),
): boolean {
  if (a.tag !== b.tag) return false;
  switch (a.tag) {
    case "VPrimType":
      return a.kind === (b as Extract<Value, { tag: "VPrimType" }>).kind;
    case "VSort":
      return true;
    case "VProof":
      return true;
    case "VEqType":
      return valuesMatchSimpleGo(a.ty, (b as Extract<Value, { tag: "VEqType" }>).ty, enumDefs, depth, visited);
    case "VEnumType": {
      const bb = b as Extract<Value, { tag: "VEnumType" }>;
      if (a.enumId && bb.enumId) {
        if (a.enumId !== bb.enumId) return false;
      } else if (a.enumName !== bb.enumName) {
        return false;
      }
      if (a.typeArgs.length !== bb.typeArgs.length) return false;
      return a.typeArgs.every((ta, i) => valuesMatchSimpleGo(ta, bb.typeArgs[i]!, enumDefs, depth, visited));
    }
    case "VNeutral": {
      const bb = b as Extract<Value, { tag: "VNeutral" }>;
      if (a.neu.tag === "NVar" && bb.neu.tag === "NVar") {
        return a.neu.level - depth === bb.neu.level - depth;
      }
      if (a.neu.tag === "NGlobal" && bb.neu.tag === "NGlobal") {
        return a.neu.name === bb.neu.name;
      }
      return false;
    }
    case "VRecordType": {
      const bb = b as Extract<Value, { tag: "VRecordType" }>;
      if (visited.has(`rec:${depth}`)) return true;
      return recordValuesStructurallyMatch(a, bb, enumDefs, depth, visited);
    }
    default:
      return false;
  }
}

function recordValuesStructurallyMatch(
  a: Extract<Value, { tag: "VRecordType" }>,
  b: Extract<Value, { tag: "VRecordType" }>,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  depth = 0,
  visited = new Set<string>(),
): boolean {
  if (a.fields.length !== b.fields.length) return false;
  const envA = [...a.env];
  const envB = [...b.env];
  for (let i = 0; i < a.fields.length; i++) {
    const fa = a.fields[i]!;
    const fb = b.fields[i]!;
    if (fa.name !== fb.name || Boolean(fa.isProp) !== Boolean(fb.isProp)) return false;
    const va = evalCore(envA, a.globals, fa.ty);
    const vb = evalCore(envB, b.globals, fb.ty);
    if (!valuesMatchSimpleGo(va, vb, enumDefs, depth + i, visited)) return false;
    envA.push(makeNeutralVar(envA.length, fa.name, va));
    envB.push(makeNeutralVar(envB.length, fb.name, vb));
  }
  return true;
}

function findMatchingRecordAliasGo(
  val: Extract<Value, { tag: "VRecordType" }>,
  globals: GlobalEnv | undefined,
  knownAliases: ReadonlySet<string>,
  symMap: GoSymbolMap,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): string | null {
  if (!globals || val.fields.length === 0) return null;
  for (const entry of globals.values()) {
    if (entry.tag !== "TypeAlias") continue;
    if (!isKnownAliasEntry(entry, knownAliases, symMap)) continue;
    if (entry.value.tag !== "VRecordType") continue;
    let cur = entry.fullTerm;
    let isGeneric = false;
    while (cur && cur.tag === "Lam") {
      isGeneric = true;
      cur = cur.body;
    }
    if (isGeneric) continue;
    if (entry.value.fields.length === 0) continue;
    if (recordValuesStructurallyMatch(val, entry.value, enumDefs, 0, new Set())) {
      return getDeclGoName(entry, symMap);
    }
  }
  return null;
}

function getEnumGoName(
  ed: GlobalEnumDef | undefined,
  fallbackName: string,
  enumId: string | undefined,
  symMap: GoSymbolMap,
): string {
  if (enumId !== undefined) {
    const byId = symMap.enumGoNamesById.get(enumId);
    if (byId) return byId;
  }
  if (ed?.enumId !== undefined) {
    const byEdId = symMap.enumGoNamesById.get(ed.enumId);
    if (byEdId) return byEdId;
  }
  if (ed) {
    const byEntry = symMap.declGoNames.get(ed);
    if (byEntry) return byEntry;
  }
  return toGoExportedName(ed?.name ?? fallbackName);
}

function getVariantGoName(
  ed: GlobalEnumDef | undefined,
  fallbackEnumName: string,
  enumId: string | undefined,
  variantName: string,
  symMap: GoSymbolMap,
): string {
  const keys: string[] = [];
  if (ed) keys.push(`${ed.enumId ?? ed.name}::${variantName}`);
  if (enumId) keys.push(`${enumId}::${variantName}`);
  keys.push(`${fallbackEnumName}::${variantName}`);
  for (const key of keys) {
    const hit = symMap.variantGoNames.get(key);
    if (hit) return hit;
  }
  return `${getEnumGoName(ed, fallbackEnumName, enumId, symMap)}${toGoExportedName(variantName)}`;
}

function isKnownAliasEntry(
  entry: GlobalTypeDef,
  knownAliases: ReadonlySet<string>,
  symMap: GoSymbolMap,
): boolean {
  return symMap.emittedEntries.has(entry) || knownAliases.has(entry.name);
}

interface SharedGoFlags {
  needsReflect: boolean;
  needsFuncSafeEqual: boolean;
  needsDecidableEq: boolean;
  needsArgClone: boolean;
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
  readonly globals: GlobalEnv;
  readonly enumDefs: ReadonlyMap<string, GlobalEnumDef>;
  readonly emittedDecls: ReadonlySet<string>;
  readonly symMap: GoSymbolMap;
  readonly reservedGlobals: ReadonlySet<string>;
  readonly usedScopeNames: Set<string>;
  readonly usedLocals: Set<string>;
}

function makeEmptyFlags(): SharedGoFlags {
  return {
    needsReflect: false,
    needsFuncSafeEqual: false,
    needsDecidableEq: false,
    needsArgClone: false,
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

function mergeFlags(dst: SharedGoFlags, src: SharedGoFlags): void {
  dst.needsReflect = dst.needsReflect || src.needsReflect;
  dst.needsFuncSafeEqual = dst.needsFuncSafeEqual || src.needsFuncSafeEqual;
  dst.needsDecidableEq = dst.needsDecidableEq || src.needsDecidableEq;
  dst.needsArgClone = dst.needsArgClone || src.needsArgClone;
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

let activeGoFileSlug = "owl";
let activeGoIntMode: GoIntMode = "fixed";

const GO_HELPER_PREFIXES = [
  "_owlSort",
  "_owlNatAdd",
  "_owlNatSub",
  "_owlNatMul",
  "_owlIntAdd",
  "_owlIntSub",
  "_owlIntMul",
  "_owlIntNeg",
  "_owlCloneKey",
  "_owlCloneVal",
  "_owlClone",
  "_owlErasedMarker",
  "_owlUndecidableKey",
  "_owlHasUndecidable",
  "_owlDecidableEq",
  "_owlValEqual",
  "_owlEqual",
] as const;

function goSortTypeName(): string {
  return `_owlSort_${activeGoFileSlug}`;
}

function goSortEmptyValue(): string {
  return `${goSortTypeName()}{}`;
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
    const gById = globals.get(enumId);
    if (gById?.tag === "Enum") return gById;
  }
  const gEnum = globals.get(enumName);
  if (gEnum?.tag === "Enum") {
    return gEnum;
  }
  return enumDefs.get(enumName);
}

function isPropEnumDefGo(ed: GlobalEnumDef | undefined): boolean {
  if (!ed) return false;
  if (ed.sortLevelExpr) {
    return ed.sortLevelExpr.tag === "Lit" && ed.sortLevelExpr.value === 0;
  }
  return ed.sortLevel === 0;
}

function isPropEnumTermGo(
  term: { readonly enumName: string; readonly enumId?: string; readonly univArgs?: ReadonlyArray<import("./universe.mts").LevelExpr> },
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  const ed = resolveGoEnumDef(globals, enumDefs, term.enumName, term.enumId);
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

function substAliasCore(term: CoreTerm, replacements: ReadonlyArray<CoreTerm>, depth = 0): CoreTerm {
  const n = replacements.length;
  switch (term.tag) {
    case "Var": {
      if (term.index < depth) return term;
      const k = term.index - depth;
      if (k < n) {
        return shiftCoreTerm(replacements[k]!, depth, 0)!;
      }
      return { ...term, index: term.index - n };
    }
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
        domain: substAliasCore(term.domain, replacements, depth),
        codomain: substAliasCore(term.codomain, replacements, depth + 1),
      };
    case "Lam":
      return {
        ...term,
        domain: substAliasCore(term.domain, replacements, depth),
        body: substAliasCore(term.body, replacements, depth + 1),
      };
    case "App":
      return {
        ...term,
        fn: substAliasCore(term.fn, replacements, depth),
        arg: substAliasCore(term.arg, replacements, depth),
      };
    case "Let":
      return {
        ...term,
        ty: substAliasCore(term.ty, replacements, depth),
        val: substAliasCore(term.val, replacements, depth),
        body: substAliasCore(term.body, replacements, depth + 1),
      };
    case "If":
      return {
        ...term,
        cond: substAliasCore(term.cond, replacements, depth),
        thenBranch: substAliasCore(term.thenBranch, replacements, depth),
        elseBranch: substAliasCore(term.elseBranch, replacements, depth),
      };
    case "RecordType":
      return {
        ...term,
        fields: term.fields.map((f, j) => ({
          ...f,
          ty: substAliasCore(f.ty, replacements, depth + j),
        })),
      };
    case "RecordLit":
      return {
        ...term,
        fields: term.fields.map((f) => ({
          ...f,
          val: substAliasCore(f.val, replacements, depth),
        })),
      };
    case "Field":
      return { ...term, target: substAliasCore(term.target, replacements, depth) };
    case "EnumType":
      return {
        ...term,
        ...(term.typeArgs ? { typeArgs: term.typeArgs.map((a) => substAliasCore(a, replacements, depth)) } : {}),
      };
    case "EnumVal":
      return {
        ...term,
        ...(term.typeArgs ? { typeArgs: term.typeArgs.map((a) => substAliasCore(a, replacements, depth)) } : {}),
        fields: term.fields.map((f) => ({
          ...f,
          val: substAliasCore(f.val, replacements, depth),
        })),
      };
    case "Match":
      return {
        ...term,
        ...(term.typeArgs ? { typeArgs: term.typeArgs.map((a) => substAliasCore(a, replacements, depth)) } : {}),
        scrutinee: substAliasCore(term.scrutinee, replacements, depth),
        cases: term.cases.map((c) => ({
          ...c,
          body: substAliasCore(c.body, replacements, depth + c.bindings.length),
        })),
      };
    case "Unary":
      return { ...term, expr: substAliasCore(term.expr, replacements, depth) };
    case "Bin":
      return {
        ...term,
        left: substAliasCore(term.left, replacements, depth),
        right: substAliasCore(term.right, replacements, depth),
      };
    case "EqType":
      return {
        ...term,
        ty: substAliasCore(term.ty, replacements, depth),
        left: substAliasCore(term.left, replacements, depth),
        right: substAliasCore(term.right, replacements, depth),
      };
  }
}

function betaReduceAliasEntry(entry: GlobalTypeDef, args: ReadonlyArray<CoreTerm>): CoreTerm | null {
  let cur: CoreTerm | null | undefined = entry.fullTerm;
  if (!cur) return null;
  let arity = 0;
  while (cur.tag === "Lam") {
    arity += 1;
    cur = cur.body;
  }
  if (arity === 0) return cur;
  if (args.length < arity) return null;
  const replacements: CoreTerm[] = [];
  for (let k = 0; k < arity; k++) {
    replacements.push(args[arity - 1 - k]!);
  }
  return substAliasCore(cur, replacements, 0);
}

function resolveEnumTypeCore(
  term: CoreTerm,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visited: Set<string>,
): { readonly enumName: string; readonly enumId?: string; readonly typeArgs: ReadonlyArray<CoreTerm> } | null {
  if (term.tag === "EnumType") {
    const ed = resolveGoEnumDef(globals, enumDefs, term.enumName, term.enumId);
    return {
      enumName: ed?.name ?? term.enumName,
      ...(ed?.enumId !== undefined ? { enumId: ed.enumId } : term.enumId !== undefined ? { enumId: term.enumId } : {}),
      typeArgs: term.typeArgs ?? [],
    };
  }
  if (term.tag === "Global") {
    const entry = resolveGlobalTerm(globals, term);
    if (entry?.tag === "Enum") {
      return { enumName: entry.name, ...(entry.enumId !== undefined ? { enumId: entry.enumId } : {}), typeArgs: [] };
    }
    if (entry?.tag === "TypeAlias") {
      const key = entry.declId ?? entry.name;
      if (visited.has(key)) return null;
      const nextVisited = new Set(visited);
      nextVisited.add(key);
      const expanded = betaReduceAliasEntry(entry, []);
      return expanded
        ? resolveEnumTypeCore(expanded, entry.moduleGlobals ?? globals, enumDefs, nextVisited)
        : null;
    }
    return null;
  }
  if (term.tag === "App") {
    const { head, args } = flattenAppSpine(term);
    if (head.tag === "Global") {
      const entry = resolveGlobalTerm(globals, head);
      if (entry?.tag === "Enum") {
        return { enumName: entry.name, ...(entry.enumId !== undefined ? { enumId: entry.enumId } : {}), typeArgs: args };
      }
      if (entry?.tag === "TypeAlias") {
        const key = entry.declId ?? entry.name;
        if (visited.has(key)) return null;
        const nextVisited = new Set(visited);
        nextVisited.add(key);
        const expanded = betaReduceAliasEntry(entry, args);
        return expanded
          ? resolveEnumTypeCore(expanded, entry.moduleGlobals ?? globals, enumDefs, nextVisited)
          : null;
      }
    }
  }
  return null;
}

function unwrapEnumTypeArgs(
  term: CoreTerm,
  globals?: GlobalEnv,
  enumDefs?: ReadonlyMap<string, GlobalEnumDef>,
): { readonly enumName: string; readonly enumId?: string; readonly typeArgs: ReadonlyArray<CoreTerm> } | null {
  if (globals && enumDefs) {
    const resolved = resolveEnumTypeCore(term, globals, enumDefs, new Set());
    if (resolved) return resolved;
  }
  if (term.tag === "EnumType") {
    return {
      enumName: term.enumName,
      ...(term.enumId !== undefined ? { enumId: term.enumId } : {}),
      typeArgs: term.typeArgs ?? [],
    };
  }
  if (term.tag === "App") {
    const { head, args } = flattenAppSpine(term);
    if (head.tag === "Global") {
      return { enumName: head.name, typeArgs: args };
    }
  }
  return null;
}

function isTransparentGenericAliasGo(entry: GlobalTypeDef): boolean {
  if (!entry.fullTerm) return false;
  let cur: CoreTerm = entry.fullTerm;
  let hasTypeParam = false;
  while (cur.tag === "Lam") {
    if (cur.domain.tag === "Sort") hasTypeParam = true;
    cur = cur.body;
  }
  return hasTypeParam && entry.value.tag !== "VRecordType";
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
      return (
        (term.typeArgs?.some((a) => mentionsVarIndexGo(a, varIdx)) ?? false) ||
        term.fields.some((f) => mentionsVarIndexGo(f.val, varIdx))
      );
    case "Match":
      return (
        (term.typeArgs?.some((a) => mentionsVarIndexGo(a, varIdx)) ?? false) ||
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

function shiftCoreTerm(term: CoreTerm | undefined, delta: number, cutoff = 0): CoreTerm | undefined {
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
        domain: shiftCoreTerm(term.domain, delta, cutoff)!,
        codomain: shiftCoreTerm(term.codomain, delta, cutoff + 1)!,
      };
    case "Lam":
      return {
        ...term,
        domain: shiftCoreTerm(term.domain, delta, cutoff)!,
        body: shiftCoreTerm(term.body, delta, cutoff + 1)!,
      };
    case "App":
      return {
        ...term,
        fn: shiftCoreTerm(term.fn, delta, cutoff)!,
        arg: shiftCoreTerm(term.arg, delta, cutoff)!,
      };
    case "Let":
      return {
        ...term,
        ty: shiftCoreTerm(term.ty, delta, cutoff)!,
        val: shiftCoreTerm(term.val, delta, cutoff)!,
        body: shiftCoreTerm(term.body, delta, cutoff + 1)!,
      };
    case "If":
      return {
        ...term,
        cond: shiftCoreTerm(term.cond, delta, cutoff)!,
        thenBranch: shiftCoreTerm(term.thenBranch, delta, cutoff)!,
        elseBranch: shiftCoreTerm(term.elseBranch, delta, cutoff)!,
      };
    case "RecordType":
      return {
        ...term,
        fields: term.fields.map((f, j) => ({
          ...f,
          ty: shiftCoreTerm(f.ty, delta, cutoff + j)!,
        })),
      };
    case "RecordLit":
      return {
        ...term,
        fields: term.fields.map((f) => ({
          ...f,
          val: shiftCoreTerm(f.val, delta, cutoff)!,
        })),
      };
    case "Field":
      return { ...term, target: shiftCoreTerm(term.target, delta, cutoff)! };
    case "EnumType":
      return {
        ...term,
        ...(term.typeArgs ? { typeArgs: term.typeArgs.map((a) => shiftCoreTerm(a, delta, cutoff)!) } : {}),
      };
    case "EnumVal":
      return {
        ...term,
        ...(term.typeArgs ? { typeArgs: term.typeArgs.map((a) => shiftCoreTerm(a, delta, cutoff)!) } : {}),
        fields: term.fields.map((f) => ({
          ...f,
          val: shiftCoreTerm(f.val, delta, cutoff)!,
        })),
      };
    case "Match":
      return {
        ...term,
        ...(term.typeArgs ? { typeArgs: term.typeArgs.map((a) => shiftCoreTerm(a, delta, cutoff)!) } : {}),
        scrutinee: shiftCoreTerm(term.scrutinee, delta, cutoff)!,
        cases: term.cases.map((c) => ({
          ...c,
          body: shiftCoreTerm(c.body, delta, cutoff + c.bindings.length)!,
        })),
      };
    case "Unary":
      return { ...term, expr: shiftCoreTerm(term.expr, delta, cutoff)! };
    case "Bin":
      return {
        ...term,
        left: shiftCoreTerm(term.left, delta, cutoff)!,
        right: shiftCoreTerm(term.right, delta, cutoff)!,
      };
    case "EqType":
      return {
        ...term,
        ty: shiftCoreTerm(term.ty, delta, cutoff)!,
        left: shiftCoreTerm(term.left, delta, cutoff)!,
        right: shiftCoreTerm(term.right, delta, cutoff)!,
      };
  }
}

function typeContainsNeutralValueGo(
  val: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visited = new Set<string>(),
  depth = 0,
): boolean {
  if (val.tag === "VNeutral") {
    if (val.neu.tag === "NVar") return true;
    if (val.ty) return typeContainsNeutralValueGo(val.ty, globals, enumDefs, visited, depth);
    return false;
  }
  if (val.tag === "VRecordType") {
    const evalEnv = [...val.env];
    for (let i = 0; i < val.fields.length; i++) {
      const f = val.fields[i]!;
      const fVal = evalCore(evalEnv, val.globals, f.ty);
      if (!f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, enumDefs, evalEnv.length)) {
        if (typeContainsNeutralValueGo(fVal, val.globals, enumDefs, visited, evalEnv.length)) return true;
      }
      evalEnv.push(makeNeutralVar(evalEnv.length, f.name, fVal));
    }
    return false;
  }
  if (val.tag === "VEnumType") {
    const ed = resolveGoEnumDef(globals, enumDefs, val.enumName, val.enumId);
    if (!ed || isPropEnumDefGo(ed)) return false;
    const key = ed.enumId ?? ed.name;
    if (visited.has(key)) return false;
    const next = new Set(visited);
    next.add(key);
    for (const ta of val.typeArgs) {
      if (typeContainsNeutralValueGo(ta, globals, enumDefs, next, depth)) return true;
    }
    for (const v of ed.variants) {
      const curEnv: Value[] = [];
      for (let i = 0; i < ed.params.length; i++) {
        const p = ed.params[i]!;
        const pDom = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(curEnv, globals, p.ty);
        curEnv.push(val.typeArgs[i] ?? makeNeutralVar(depth + i, p.name, pDom));
      }
      for (const f of v.fields) {
        const fVal = evalCore(curEnv, globals, f.ty);
        if (!f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, enumDefs, curEnv.length)) {
          if (typeContainsNeutralValueGo(fVal, globals, enumDefs, next, curEnv.length)) return true;
        }
        curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
      }
    }
    return false;
  }
  if (val.tag === "VPi") {
    if (typeContainsNeutralValueGo(val.domain, globals, enumDefs, visited, depth)) return true;
    const fresh = makeNeutralVar(depth, val.name, val.domain);
    const cod = applyClosure(val.codomain, fresh);
    return typeContainsNeutralValueGo(cod, globals, enumDefs, visited, depth + 1);
  }
  return false;
}

function valueContainsFuncGo(
  val: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visited = new Set<string>(),
  depth = 0,
): boolean {
  if (val.tag === "VPi") {
    return !isErasedValue(val, enumDefs, depth);
  }
  if (val.tag === "VSort" || val.tag === "VProof" || val.tag === "VEqType") {
    return true;
  }
  if (val.tag === "VRecordType") {
    const evalEnv = [...val.env];
    for (let i = 0; i < val.fields.length; i++) {
      const f = val.fields[i]!;
      const fVal = evalCore(evalEnv, val.globals, f.ty);
      if (!f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, enumDefs, evalEnv.length)) {
        if (valueContainsFuncGo(fVal, val.globals, enumDefs, visited, evalEnv.length)) return true;
      }
      evalEnv.push(makeNeutralVar(evalEnv.length, f.name, fVal));
    }
    return false;
  }
  if (val.tag === "VEnumType") {
    const ed = resolveGoEnumDef(globals, enumDefs, val.enumName, val.enumId);
    if (!ed || isPropEnumDefGo(ed)) return false;
    const edGlobals = ed.moduleGlobals ?? globals;
    const key = ed.enumId ?? ed.name;
    if (visited.has(key)) return false;
    const next = new Set(visited);
    next.add(key);
    for (const ta of val.typeArgs) {
      if (valueContainsFuncGo(ta, globals, enumDefs, next, depth)) return true;
    }
    for (const v of ed.variants) {
      const curEnv = [...val.typeArgs.slice(0, ed.params.length)];
      while (curEnv.length < ed.params.length) {
        curEnv.push(makeNeutralVar(curEnv.length, "_", { tag: "VSort", level: 1 }));
      }
      for (const f of v.fields) {
        const fVal = evalCore(curEnv, edGlobals, f.ty);
        if (!f.implicit && !f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, enumDefs, curEnv.length)) {
          if (valueContainsFuncGo(fVal, edGlobals, enumDefs, next, curEnv.length)) return true;
        }
        curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
      }
    }
    return false;
  }
  if (val.tag === "VNeutral") {
    if (val.ty === null) return true;
    if (val.ty.tag === "VNeutral" && val.ty.neu.tag === "NVar") return true;
    return valueContainsFuncGo(val.ty, globals, enumDefs, visited, depth);
  }
  return false;
}

function containsRuntimeCallbackGo(
  val: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visited = new Set<string>(),
  depth = 0,
): boolean {
  if (depth > 64) return false;
  if (val.tag === "VPi") {
    return !isErasedValue(val, enumDefs, depth);
  }
  if (val.tag === "VRecordType") {
    const evalEnv = [...val.env];
    for (let i = 0; i < val.fields.length; i++) {
      const f = val.fields[i]!;
      const fVal = evalCore(evalEnv, val.globals, f.ty);
      if (!f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, enumDefs, evalEnv.length)) {
        if (containsRuntimeCallbackGo(fVal, val.globals, enumDefs, visited, evalEnv.length)) return true;
      }
      evalEnv.push(makeNeutralVar(evalEnv.length, f.name, fVal));
    }
    return false;
  }
  if (val.tag === "VEnumType") {
    const ed = resolveGoEnumDef(globals, enumDefs, val.enumName, val.enumId);
    if (!ed || isPropEnumDefGo(ed)) return false;
    const key = ed.enumId ?? ed.name;
    if (visited.has(key)) return false;
    const next = new Set(visited);
    next.add(key);
    const edGlobals = ed.moduleGlobals ?? globals;
    for (const v of ed.variants) {
      const curEnv = [...val.typeArgs.slice(0, ed.params.length)];
      while (curEnv.length < ed.params.length) {
        curEnv.push(makeNeutralVar(curEnv.length, "_", { tag: "VSort", level: 1 }));
      }
      for (const f of v.fields) {
        const fVal = evalCore(curEnv, edGlobals, f.ty);
        if (!f.implicit && !f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, enumDefs, curEnv.length)) {
          if (containsRuntimeCallbackGo(fVal, edGlobals, enumDefs, next, curEnv.length)) return true;
        }
        curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
      }
    }
    return false;
  }
  return false;
}

function typeContainsErasedDistinctionGo(
  val: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visited = new Set<string>(),
  depth = 0,
): boolean {
  if (val.tag === "VSort" || val.tag === "VPi" || val.tag === "VEqType" || val.tag === "VProof") {
    return true;
  }
  if (val.tag === "VNeutral") {
    if (val.ty === null) return true;
    if (val.ty.tag === "VNeutral" && val.ty.neu.tag === "NVar") return true;
    return typeContainsErasedDistinctionGo(val.ty, globals, enumDefs, visited, depth);
  }
  if (val.tag === "VRecordType") {
    const evalEnv = [...val.env];
    for (let i = 0; i < val.fields.length; i++) {
      const f = val.fields[i]!;
      const fVal = evalCore(evalEnv, val.globals, f.ty);
      const isPropField = Boolean(f.isProp || fVal.tag === "VEqType" || fVal.tag === "VProof" || (fVal.tag === "VEnumType" && (fVal.isProp || isPropEnumDefGo(resolveGoEnumDef(val.globals, enumDefs, fVal.enumName, fVal.enumId)))));
      if (!isPropField) {
        if (f.ty.tag === "Sort" || isErasedValue(fVal, enumDefs, depth + i) || typeContainsErasedDistinctionGo(fVal, val.globals, enumDefs, visited, depth + i)) {
          return true;
        }
      }
      evalEnv.push(makeNeutralVar(depth + i, f.name, fVal));
    }
    return false;
  }
  if (val.tag === "VEnumType") {
    const ed = resolveGoEnumDef(globals, enumDefs, val.enumName, val.enumId);
    if (!ed || isPropEnumDefGo(ed)) return false;
    const edGlobals = ed.moduleGlobals ?? globals;
    const key = ed.enumId ?? ed.name;
    if (visited.has(key)) return false;
    const next = new Set(visited);
    next.add(key);
    const sortIndices = getEnumSortParamIndices(ed, edGlobals);
    for (const idx of sortIndices) {
      if (idx < val.typeArgs.length && typeContainsErasedDistinctionGo(val.typeArgs[idx]!, globals, enumDefs, next, depth)) {
        return true;
      }
    }
    for (const v of ed.variants) {
      const curEnv: Value[] = [];
      for (let i = 0; i < ed.params.length; i++) {
        const p = ed.params[i]!;
        const pDom = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(curEnv, edGlobals, p.ty);
        curEnv.push(val.typeArgs[i] ?? makeNeutralVar(depth + i, p.name, pDom));
      }
      for (const f of v.fields) {
        const fVal = evalCore(curEnv, edGlobals, f.ty);
        const isPropField = Boolean(f.isProp || fVal.tag === "VEqType" || fVal.tag === "VProof" || (fVal.tag === "VEnumType" && (fVal.isProp || isPropEnumDefGo(resolveGoEnumDef(globals, enumDefs, fVal.enumName, fVal.enumId)))));
        if (!isPropField) {
          if (f.ty.tag === "Sort" || isErasedValue(fVal, enumDefs, curEnv.length) || typeContainsErasedDistinctionGo(fVal, edGlobals, enumDefs, next, curEnv.length)) {
            return true;
          }
        }
        curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
      }
    }
  }
  return false;
}

function isErasedValue(val: Value, enumDefs: ReadonlyMap<string, GlobalEnumDef>, depth = 0): boolean {
  if (depth > 128) return false;
  if (val.tag === "VSort" || val.tag === "VEqType" || val.tag === "VProof") {
    return true;
  }
  if (val.tag === "VEnumType") {
    const ed = (val.enumId ? enumDefs.get(val.enumId) : undefined) ?? enumDefs.get(val.enumName);
    return Boolean(val.isProp || isPropEnumDefGo(ed));
  }
  if (val.tag === "VNeutral") {
    if (!val.ty) return false;
    if (val.ty.tag === "VSort") {
      const lvl = normalizeLevel(levelOfSort(val.ty));
      return lvl.tag === "Lit" && lvl.value === 0;
    }
    return isErasedValue(val.ty, enumDefs, depth + 1);
  }
  if (val.tag === "VPi") {
    const fresh = makeNeutralVar(depth, val.name, val.domain);
    const cod = applyClosure(val.codomain, fresh);
    return isErasedValue(cod, enumDefs, depth + 1);
  }
  return false;
}

function isPropValueGo(
  val: Value,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  depth = 0,
): boolean {
  if (depth > 128) return false;
  if (val.tag === "VEqType" || val.tag === "VProof") return true;
  if (val.tag === "VEnumType") {
    const ed = (val.enumId ? enumDefs.get(val.enumId) : undefined) ?? enumDefs.get(val.enumName);
    return Boolean(val.isProp || isPropEnumDefGo(ed));
  }
  if (val.tag === "VNeutral") {
    if (!val.ty) return false;
    if (val.ty.tag === "VSort") {
      const lvl = normalizeLevel(levelOfSort(val.ty));
      return lvl.tag === "Lit" && lvl.value === 0;
    }
    return isPropValueGo(val.ty, enumDefs, depth + 1);
  }
  if (val.tag === "VPi") {
    const fresh = makeNeutralVar(depth, val.name, val.domain);
    return isPropValueGo(applyClosure(val.codomain, fresh), enumDefs, depth + 1);
  }
  return false;
}

function fnHasErasedReturn(
  def: GlobalFnDef,
  fnGlobals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  const env: Value[] = [];
  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    const domVal = evalCore(env, fnGlobals, p.ty);
    env.push(makeNeutralVar(i, p.name, domVal));
  }
  const retVal = evalCore(env, fnGlobals, def.retType);
  return retVal.tag === "VSort" || isErasedValue(retVal, enumDefs, env.length);
}

function getVariantActiveFieldMaskGo(
  ed: GlobalEnumDef,
  variant: GlobalEnumVariant,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean[] {
  const enumEnv: Value[] = [];
  for (let i = 0; i < ed.params.length; i++) {
    const p = ed.params[i]!;
    const domVal = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(enumEnv, globals, p.ty);
    enumEnv.push(makeNeutralVar(i, p.name, domVal));
  }
  const curEnv = [...enumEnv];
  const activeMask: boolean[] = [];
  for (const f of variant.fields) {
    const fVal = evalCore(curEnv, globals, f.ty);
    const erased = Boolean(f.implicit || f.isProp || f.ty.tag === "Sort" || isErasedValue(fVal, enumDefs, curEnv.length));
    activeMask.push(!erased);
    curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
  }
  return activeMask;
}

interface EnumRuntimeArgInfo {
  readonly pos: number;
  readonly name: string;
  readonly methodName: string;
  readonly goTy: string;
  readonly comparable: boolean;
}

function getEnumRuntimeValueArgs(
  ed: GlobalEnumDef,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  localTypeNames: ReadonlyMap<number, string>,
  emittedDecls: ReadonlySet<string>,
  symMap: GoSymbolMap = EMPTY_SYMBOL_MAP,
): EnumRuntimeArgInfo[] {
  const out: EnumRuntimeArgInfo[] = [];
  const env: Value[] = [];
  const allBinders = [...ed.params, ...ed.indices];
  let methodIdx = 0;
  for (let i = 0; i < allBinders.length; i++) {
    const b = allBinders[i]!;
    const domVal = evalCore(env, globals, b.ty);
    if (b.ty.tag !== "Sort" && domVal.tag !== "VSort" && !isErasedValue(domVal, enumDefs, i)) {
      const goTy = renderCoreToGoType(b.ty, env, localTypeNames, emittedDecls, globals, enumDefs, symMap);
      out.push({
        pos: i,
        name: b.name,
        methodName: `_owlTypeArg${methodIdx}`,
        goTy,
        comparable: isComparableValue(domVal, globals, enumDefs),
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

function getEnumSortParamIndices(ed: GlobalEnumDef | undefined, globals?: GlobalEnv): number[] {
  if (!ed) return [];
  const indices: number[] = [];
  const env: Value[] = [];
  for (let i = 0; i < ed.params.length; i++) {
    const p = ed.params[i]!;
    const domVal =
      p.ty.tag === "Sort"
        ? ({ tag: "VSort", level: 1 } as const)
        : globals
          ? evalCore(env, globals, p.ty)
          : null;
    if (p.ty.tag === "Sort" || domVal?.tag === "VSort") {
      indices.push(i);
    }
    env.push(makeNeutralVar(i, p.name, domVal ?? { tag: "VSort", level: 1 }));
  }
  return indices;
}

function renderValueToGoType(
  val: Value,
  localTypeNames: ReadonlyMap<number, string>,
  knownAliases: ReadonlySet<string>,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  depth = 0,
  symMap: GoSymbolMap = EMPTY_SYMBOL_MAP,
  globals?: GlobalEnv,
): string {
  switch (val.tag) {
    case "VPrimType":
      switch (val.kind) {
        case "Nat":
          return activeGoIntMode === "big" ? "*big.Int" : "uint64";
        case "Int":
          return activeGoIntMode === "big" ? "*big.Int" : "int64";
        case "Bool":
          return "bool";
        case "String":
          return "string";
        case "Unit":
          return "struct{}";
      }
    case "VSort":
    case "VEqType":
    case "VProof":
      return goSortTypeName();
    case "VRecordType": {
      if (val.aliasId && globals) {
        const byId = symMap.declGoNamesByCanonKey.get(val.aliasId);
        if (byId) return byId;
      }
      if (val.aliasName && globals) {
        const entry =
          resolveGlobalTerm(globals, {
            name: val.aliasName,
            ...(val.aliasId !== undefined ? { declId: val.aliasId } : {}),
          });
        if (entry?.tag === "TypeAlias" && isKnownAliasEntry(entry, knownAliases, symMap)) {
          return getDeclGoName(entry, symMap);
        }
      }
      if (!val.aliasName && globals) {
        const matchedAlias = findMatchingRecordAliasGo(val, globals, knownAliases, symMap, enumDefs);
        if (matchedAlias) return matchedAlias;
      }
      const fields: Array<{ readonly name: string; readonly goTy: string }> = [];
      const evalEnv = [...val.env];
      for (let i = 0; i < val.fields.length; i++) {
        const f = val.fields[i]!;
        const fVal = evalCore(evalEnv, val.globals, f.ty);
        if (!f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, enumDefs, depth + i)) {
          const fGoTy = renderCoreToGoType(
            f.ty,
            evalEnv,
            localTypeNames,
            knownAliases,
            val.globals,
            enumDefs,
            symMap,
          );
          fields.push({ name: f.name, goTy: fGoTy });
        }
        evalEnv.push(makeNeutralVar(depth + i, f.name, fVal));
      }
      if (fields.length === 0) {
        return "struct{}";
      }
      const fieldGoNames = allocGoStructFieldNames(fields.map((f) => f.name));
      const fieldStrs = fields.map(
        (f) => `${fieldGoNames.get(f.name) ?? toGoExportedName(f.name)} ${f.goTy} \`json:${JSON.stringify(f.name)}\``,
      );
      return `struct { ${fieldStrs.join("; ")} }`;
    }
    case "VEnumType": {
      const ed = (val.enumId ? enumDefs.get(val.enumId) : undefined) ?? enumDefs.get(val.enumName);
      if (val.isProp || isPropEnumDefGo(ed)) {
        return goSortTypeName();
      }
      const goName = getEnumGoName(ed, val.enumName, val.enumId, symMap);
      const sortIndices = ed ? getEnumSortParamIndices(ed, ed.moduleGlobals ?? globals) : [];
      const args = sortIndices
        .filter((idx) => idx < val.typeArgs.length)
        .map((idx) =>
          renderValueToGoType(val.typeArgs[idx]!, localTypeNames, knownAliases, enumDefs, depth, symMap, globals),
        );
      return args.length > 0 ? `${goName}[${args.join(", ")}]` : goName;
    }
    case "VPi": {
      if (isErasedValue(val, enumDefs, depth)) {
        return goSortTypeName();
      }
      const isDomErased = isErasedValue(val.domain, enumDefs, depth);
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      const codVal = applyClosure(val.codomain, fresh);
      const codGo = renderValueToGoType(codVal, localTypeNames, knownAliases, enumDefs, depth + 1, symMap, globals);
      if (isDomErased) {
        return codGo;
      }
      const domGo = renderValueToGoType(val.domain, localTypeNames, knownAliases, enumDefs, depth, symMap, globals);
      return `func(${domGo}) ${codGo}`;
    }
    case "VNeutral": {
      if (val.neu.tag === "NVar") {
        const mapped = localTypeNames.get(val.neu.level);
        if (mapped) return mapped;
      }
      if (val.neu.tag === "NGlobal") {
        const g = globals
          ? resolveGlobalTerm(globals, {
              name: val.neu.name,
              ...(val.neu.declId !== undefined ? { declId: val.neu.declId } : {}),
            })
          : undefined;
        if (g?.tag === "TypeAlias" && isKnownAliasEntry(g, knownAliases, symMap)) {
          return getDeclGoName(g, symMap);
        }
        if (knownAliases.has(val.neu.name)) {
          return toGoExportedName(val.neu.name);
        }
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
  symMap: GoSymbolMap = EMPTY_SYMBOL_MAP,
): string {
  if (term.tag === "Sort") {
    return goSortTypeName();
  }
  if (term.tag === "RecordType") {
    const recVal = evalCore(env, globals, term);
    if (recVal.tag === "VRecordType") {
      const matchedAlias = findMatchingRecordAliasGo(recVal, globals, knownAliases, symMap, enumDefs);
      if (matchedAlias) {
        return matchedAlias;
      }
      return renderValueToGoType(recVal, localTypeNames, knownAliases, enumDefs, env.length, symMap, globals);
    }
    return renderValueToGoType(recVal, localTypeNames, knownAliases, enumDefs, env.length, symMap, globals);
  }
  if (term.tag === "Pi") {
    const domVal = evalCore(env, globals, term.domain);
    const isDomErased = term.domain.tag === "Sort" || isErasedValue(domVal, enumDefs, env.length);
    const fresh = makeNeutralVar(env.length, term.name, domVal);
    if (isDomErased) {
      return renderCoreToGoType(
        term.codomain,
        [...env, fresh],
        localTypeNames,
        knownAliases,
        globals,
        enumDefs,
        symMap,
      );
    }
    const domGo = renderCoreToGoType(
      term.domain,
      env,
      localTypeNames,
      knownAliases,
      globals,
      enumDefs,
      symMap,
    );
    const codGo = renderCoreToGoType(
      term.codomain,
      [...env, fresh],
      localTypeNames,
      knownAliases,
      globals,
      enumDefs,
      symMap,
    );
    return `func(${domGo}) ${codGo}`;
  }
  if (term.tag === "Global") {
    const entry = resolveGlobalTerm(globals, term);
    if (entry?.tag === "TypeAlias" && isKnownAliasEntry(entry, knownAliases, symMap)) {
      if (entry.value.tag === "VSort") {
        return goSortTypeName();
      }
      return getDeclGoName(entry, symMap);
    }
    if (entry?.tag === "Enum") {
      if (isPropEnumDefGo(entry)) {
        return goSortTypeName();
      }
      if (entry.params.length + entry.indices.length === 0) {
        return getEnumGoName(entry, entry.name, entry.enumId, symMap);
      }
    }
  }
  if (term.tag === "App") {
    const { head, args } = flattenAppSpine(term);
    if (head.tag === "Global") {
      const entry = resolveGlobalTerm(globals, head);
      if (entry?.tag === "TypeAlias" && isKnownAliasEntry(entry, knownAliases, symMap)) {
        if (isTransparentGenericAliasGo(entry) && entry.fullTerm) {
          const expanded = betaReduceAliasEntry(entry, args);
          if (expanded) {
            return renderCoreToGoType(
              expanded,
              env,
              localTypeNames,
              knownAliases,
              entry.moduleGlobals ?? globals,
              enumDefs,
              symMap,
            );
          }
        }
        const goName = getDeclGoName(entry, symMap);
        const typeArgs = renderAliasAppTypeArgs(
          entry,
          args,
          env,
          localTypeNames,
          knownAliases,
          globals,
          enumDefs,
          symMap,
        );
        return typeArgs.length > 0 ? `${goName}[${typeArgs.join(", ")}]` : goName;
      }
      if (entry?.tag === "Enum") {
        if (isPropEnumDefGo(entry)) {
          return goSortTypeName();
        }
        if (args.length === entry.params.length + entry.indices.length) {
          const goName = getEnumGoName(entry, entry.name, entry.enumId, symMap);
          const sortIndices = getEnumSortParamIndices(entry, globals);
          const renderedArgs = sortIndices
            .filter((idx) => idx < args.length)
            .map((idx) =>
              renderCoreToGoType(args[idx]!, env, localTypeNames, knownAliases, globals, enumDefs, symMap),
            );
          return renderedArgs.length > 0 ? `${goName}[${renderedArgs.join(", ")}]` : goName;
        }
      }
    }
  }
  if (term.tag === "EnumType") {
    const ed = resolveGoEnumDef(globals, enumDefs, term.enumName, term.enumId);
    if (isPropEnumDefGo(ed)) {
      return goSortTypeName();
    }
    const goName = getEnumGoName(ed, term.enumName, term.enumId, symMap);
    const args = term.typeArgs ?? [];
    const sortIndices = ed ? getEnumSortParamIndices(ed, ed.moduleGlobals ?? globals) : [];
    const renderedArgs = sortIndices
      .filter((idx) => idx < args.length)
      .map((idx) =>
        renderCoreToGoType(args[idx]!, env, localTypeNames, knownAliases, globals, enumDefs, symMap),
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
  return renderValueToGoType(v, localTypeNames, knownAliases, enumDefs, env.length, symMap, globals);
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
  symMap: GoSymbolMap = EMPTY_SYMBOL_MAP,
): string[] {
  if (!alias.fullTerm) return [];
  const sortIndices: number[] = [];
  const pEnv: Value[] = [];
  let cur: CoreTerm = alias.fullTerm;
  let i = 0;
  while (cur.tag === "Lam") {
    const domVal = cur.domain.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(pEnv, globals, cur.domain);
    if (cur.domain.tag === "Sort" || domVal.tag === "VSort") {
      sortIndices.push(i);
    }
    pEnv.push(makeNeutralVar(i, cur.name, domVal));
    cur = cur.body;
    i += 1;
  }
  return sortIndices
    .filter((idx) => idx < args.length)
    .map((idx) => renderCoreToGoType(args[idx]!, env, localTypeNames, knownAliases, globals, enumDefs, symMap));
}

function isComparableValue(
  val: Value,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  visited = new Set<string>(),
): boolean {
  switch (val.tag) {
    case "VPrimType":
      if (activeGoIntMode === "big" && (val.kind === "Nat" || val.kind === "Int")) {
        return false;
      }
      return true;
    case "VRecordType": {
      const evalEnv = [...val.env];
      for (let i = 0; i < val.fields.length; i++) {
        const f = val.fields[i]!;
        const fVal = evalCore(evalEnv, val.globals, f.ty);
        if (!f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, enumDefs, evalEnv.length)) {
          if (!isComparableValue(fVal, val.globals, enumDefs, visited)) {
            return false;
          }
        }
        evalEnv.push(makeNeutralVar(evalEnv.length, f.name, fVal));
      }
      return true;
    }
    case "VEnumType": {
      const visitKey = val.enumId ?? val.enumName;
      if (visited.has(visitKey)) return true;
      const ed = resolveGoEnumDef(globals, enumDefs, val.enumName, val.enumId);
      if (!ed) return false;
      if (isPropEnumDefGo(ed)) return true;
      const edGlobals = ed.moduleGlobals ?? globals;
      const sortIndices = getEnumSortParamIndices(ed, edGlobals);
      for (const idx of sortIndices) {
        const ta = val.typeArgs[idx];
        if (!ta || !isComparableValue(ta, globals, enumDefs, visited)) {
          return false;
        }
      }
      visited.add(visitKey);
      for (const v of ed.variants) {
        const envSlice = val.typeArgs.slice(0, ed.params.length);
        for (const f of v.fields) {
          const fVal = evalCore(envSlice, edGlobals, f.ty);
          if (!f.implicit && !f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, enumDefs, envSlice.length)) {
            if (!isComparableValue(fVal, edGlobals, enumDefs, visited)) {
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

function inferCoreValue(
  term: CoreTerm,
  nbeEnv: ReadonlyArray<Value>,
  typeEnv: ReadonlyArray<Value>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): Value | null {
  try {
    switch (term.tag) {
      case "Var":
        return typeEnv[typeEnv.length - 1 - term.index] ?? null;
      case "Global": {
        const g = resolveGlobalTerm(globals, term);
        if (!g) return null;
        if (g.tag === "Fn") {
          return evalCore([], g.moduleGlobals ?? globals, g.fullType);
        }
        if (g.tag === "Law") {
          return { tag: "VProof" };
        }
        if (g.tag === "TypeAlias") {
          return g.ty;
        }
        if (g.tag === "Enum") {
          return g.typeCtorTy ?? { tag: "VSort", level: g.sortLevel };
        }
        return null;
      }
      case "Sort":
      case "PrimType":
      case "Pi":
      case "RecordType":
      case "EnumType":
      case "EqType":
        return { tag: "VSort", level: 1 };
      case "Refl":
        return { tag: "VProof" };
      case "Proof":
        return term.kind === "Absurd" ? null : { tag: "VProof" };
      case "Lit":
        return { tag: "VPrimType", kind: term.lit.tag };
      case "If":
        return (
          inferCoreValue(term.thenBranch, nbeEnv, typeEnv, globals, enumDefs) ??
          inferCoreValue(term.elseBranch, nbeEnv, typeEnv, globals, enumDefs)
        );
      case "Let": {
        const vTy = evalCore(nbeEnv, globals, term.ty);
        let vVal: Value;
        try {
          vVal = evalCore(nbeEnv, globals, term.val);
        } catch {
          vVal = makeNeutralVar(nbeEnv.length, term.name, vTy);
        }
        return inferCoreValue(term.body, [...nbeEnv, vVal], [...typeEnv, vTy], globals, enumDefs);
      }
      case "Lam": {
        const domVal = evalCore(nbeEnv, globals, term.domain);
        const fresh = makeNeutralVar(nbeEnv.length, term.name, domVal);
        const codVal = inferCoreValue(
          term.body,
          [...nbeEnv, fresh],
          [...typeEnv, domVal],
          globals,
          enumDefs,
        );
        if (!codVal) return null;
        const codCore = quote(nbeEnv.length + 1, codVal);
        return {
          tag: "VPi",
          name: term.name,
          domain: domVal,
          codomain: { env: nbeEnv, globals, body: codCore },
        };
      }
      case "Unary":
        return term.op === "!"
          ? { tag: "VPrimType", kind: "Bool" }
          : inferCoreValue(term.expr, nbeEnv, typeEnv, globals, enumDefs);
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
        const targetTy = inferCoreValue(term.target, nbeEnv, typeEnv, globals, enumDefs);
        if (targetTy?.tag === "VRecordType") {
          let targetVal: Value | null = null;
          try {
            targetVal = evalCore(nbeEnv, globals, term.target);
          } catch {
            targetVal = null;
          }
          const evalEnv = [...targetTy.env];
          for (let i = 0; i < targetTy.fields.length; i++) {
            const f = targetTy.fields[i]!;
            const fVal = evalCore(evalEnv, targetTy.globals, f.ty);
            if (f.name === term.field) {
              return fVal;
            }
            if (targetVal) {
              try {
                evalEnv.push(projectField(targetVal, f.name));
                continue;
              } catch {
                // fall back to neutral var
              }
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
          ...(term.enumId !== undefined ? { enumId: term.enumId } : {}),
          typeArgs: (term.typeArgs ?? []).map((a) => evalCore(nbeEnv, globals, a)),
        };
      case "Match": {
        const ed = resolveGoEnumDef(globals, enumDefs, term.enumName, term.enumId);
        for (const c of term.cases) {
          if (c.body.tag === "Proof" && c.body.kind === "Absurd") continue;
          const v = ed?.variants.find((vr) => vr.name === c.variant);
          const extNbe = [...nbeEnv];
          const extTypes = [...typeEnv];
          if (term.enumName === "Nat" && c.variant === "Succ") {
            const natTy: Value = { tag: "VPrimType", kind: "Nat" };
            extNbe.push(makeNeutralVar(extNbe.length, c.bindings[0] ?? "k", natTy));
            extTypes.push(natTy);
          } else if (v) {
            const taVals = (term.typeArgs ?? []).map((a) => evalCore(nbeEnv, globals, a));
            const fEnv = ed ? taVals.slice(0, ed.params.length) : [];
            for (const f of v.fields) {
              const ft = evalCore(fEnv, globals, f.ty);
              const fresh = makeNeutralVar(extNbe.length, f.name, ft);
              fEnv.push(fresh);
              extNbe.push(fresh);
              extTypes.push(ft);
            }
          } else {
            for (const bName of c.bindings) {
              const unk: Value = { tag: "VSort", level: 1 };
              extNbe.push(makeNeutralVar(extNbe.length, bName, unk));
              extTypes.push(unk);
            }
          }
          const res = inferCoreValue(c.body, extNbe, extTypes, globals, enumDefs);
          if (res) return res;
        }
        return null;
      }
      case "App": {
        const fnTy = inferCoreValue(term.fn, nbeEnv, typeEnv, globals, enumDefs);
        if (fnTy?.tag === "VPi") {
          let argVal: Value;
          try {
            argVal = evalCore(nbeEnv, globals, term.arg);
          } catch {
            argVal = makeNeutralVar(nbeEnv.length, "_", fnTy.domain);
          }
          return applyClosure(fnTy.codomain, argVal);
        }
        return null;
      }
      case "RecordLit": {
        const activeFields = term.fields.filter((f) => !f.erased);
        const recFields: Array<{ readonly name: string; readonly ty: CoreTerm }> = [];
        for (let i = 0; i < activeFields.length; i++) {
          const af = activeFields[i]!;
          const fTy = inferCoreValue(af.val, nbeEnv, typeEnv, globals, enumDefs);
          if (!fTy) return null;
          recFields.push({ name: af.name, ty: quote(nbeEnv.length + i, fTy) });
        }
        return {
          tag: "VRecordType",
          env: nbeEnv,
          globals,
          fields: recFields,
        };
      }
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
  symMap: GoSymbolMap = EMPTY_SYMBOL_MAP,
): { readonly structExpr: string; readonly recordType: CoreTerm | null; readonly valueType: Value | null } | null {
  if (!expectedType) return null;
  const valEnv = env.map((s) => s.nbeVal);
  if (expectedType.tag === "Global") {
    const entry = resolveGlobalTerm(globals, expectedType);
    if (entry?.tag === "TypeAlias" && isKnownAliasEntry(entry, knownAliases, symMap) && entry.value.tag === "VRecordType") {
      return {
        structExpr: getDeclGoName(entry, symMap),
        recordType: entry.fullTerm ?? null,
        valueType: entry.value,
      };
    }
  }
  if (expectedType.tag === "App") {
    const { head, args } = flattenAppSpine(expectedType);
    if (head.tag === "Global") {
      const entry = resolveGlobalTerm(globals, head);
      if (entry?.tag === "TypeAlias" && isKnownAliasEntry(entry, knownAliases, symMap) && entry.fullTerm) {
        const goName = getDeclGoName(entry, symMap);
        const typeArgs = renderAliasAppTypeArgs(
          entry,
          args,
          valEnv,
          localTypeNames,
          knownAliases,
          globals,
          enumDefs,
          symMap,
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
      structExpr: renderValueToGoType(ev, localTypeNames, knownAliases, enumDefs, env.length, symMap, globals),
      recordType: null,
      valueType: ev,
    };
  }
  return null;
}

function getRecordFieldExpectedTypes(
  valType: Value | null,
): ReadonlyMap<string, { readonly coreTy: CoreTerm; readonly value: Value; readonly env: Value[]; readonly globals: GlobalEnv }> {
  const out = new Map<string, { readonly coreTy: CoreTerm; readonly value: Value; readonly env: Value[]; readonly globals: GlobalEnv }>();
  if (!valType || valType.tag !== "VRecordType") {
    return out;
  }
  const evalEnv = [...valType.env];
  for (let i = 0; i < valType.fields.length; i++) {
    const f = valType.fields[i]!;
    const fVal = evalCore(evalEnv, valType.globals, f.ty);
    out.set(f.name, { coreTy: f.ty, value: fVal, env: [...evalEnv], globals: valType.globals });
    evalEnv.push(makeNeutralVar(evalEnv.length, f.name, fVal));
  }
  return out;
}

function buildFnCallOrPartialGo(
  entry: GlobalFnDef,
  suppliedArgs: ReadonlyArray<CoreTerm>,
  env: ReadonlyArray<CompileScopeSlot>,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
): string {
  const valEnv = env.map((s) => s.nbeVal);
  const fnGlobals = entry.moduleGlobals ?? state.globals;
  if (fnHasErasedReturn(entry, fnGlobals, state.enumDefs)) {
    return goSortEmptyValue();
  }
  const classified = classifyFnParamsForGo(entry, fnGlobals, state.enumDefs);
  const hasProps = classified.propParamIndices.length > 0;
  const calleeGoName = hasProps
    ? getFnInternalGoName(entry, state.symMap)
    : getDeclGoName(entry, state.symMap);

  const sortArgs: string[] = [];
  const dataArgs: string[] = [];
  const pEnv: Value[] = [];
  const callParamSlots: CompileScopeSlot[] = [];
  const hasRemainingRuntime = entry.params.some(
    (p, idx) =>
      idx >= suppliedArgs.length &&
      !classified.sortSet.has(idx) &&
      !classified.erasedTypeSet.has(idx) &&
      !classified.propSet.has(idx) &&
      !(p.implicit && !classified.promotedImplicits.has(idx)),
  );
  const needsStagedArgs =
    (hasProps && classified.propParamIndices.some((idx) => idx >= suppliedArgs.length)) ||
    (suppliedArgs.length < entry.params.length && hasRemainingRuntime);
  const stagedArgBindings: Array<{ readonly name: string; readonly expr: string }> = [];

  for (let i = 0; i < entry.params.length && i < suppliedArgs.length; i++) {
    const p = entry.params[i]!;
    const argCore = suppliedArgs[i]!;
    const pDomVal = evalCore(pEnv, fnGlobals, p.ty);
    if (classified.sortSet.has(i)) {
      sortArgs.push(
        renderCoreToGoType(
          argCore,
          valEnv,
          localTypeNames,
          state.emittedDecls,
          state.globals,
          state.enumDefs,
          state.symMap,
        ),
      );
      const argVal = evalCore(valEnv, state.globals, argCore);
      pEnv.push(argVal);
      callParamSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: argVal, varType: pDomVal });
    } else if (
      classified.erasedTypeSet.has(i) ||
      classified.propSet.has(i) ||
      (p.implicit && !classified.promotedImplicits.has(i))
    ) {
      const nv = makeNeutralVar(i, p.name, pDomVal);
      pEnv.push(nv);
      callParamSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: pDomVal });
    } else {
      const expectedArgGoTy = renderValueToGoType(
        pDomVal,
        localTypeNames,
        state.emittedDecls,
        state.enumDefs,
        env.length,
        state.symMap,
        fnGlobals,
      );
      let argGo =
        pDomVal.tag === "VSort" || isErasedValue(pDomVal, state.enumDefs, i)
          ? goSortEmptyValue()
          : compileExpr(argCore, env, state, localTypeNames, undefined, expectedArgGoTy);
      const actualArgTy = inferCoreValue(
        argCore,
        valEnv,
        env.map((sl) => sl.varType),
        state.globals,
        state.enumDefs,
      );
      argGo = convertGoValueExpr(argGo, actualArgTy, pDomVal, localTypeNames, state, env.length);
      let argRef = argGo;
      if (needsStagedArgs && !isSimpleGoExpr(argGo)) {
        argRef = makeFreshLocal("_owlArg", state.usedScopeNames, state.reservedGlobals);
        stagedArgBindings.push({ name: argRef, expr: argGo });
      }
      dataArgs.push(argRef);
      let runtimeArgVal: Value;
      try {
        const refinedSlot =
          argCore.tag === "Var" ? env[env.length - 1 - argCore.index] : undefined;
        runtimeArgVal =
          refinedSlot?.refinedValue ?? evalCore(valEnv, state.globals, argCore);
      } catch {
        runtimeArgVal = makeNeutralVar(i, p.name, pDomVal);
      }
      pEnv.push(runtimeArgVal);
      callParamSlots.push({ kind: "runtime", goExpr: argRef, nbeVal: runtimeArgVal, varType: pDomVal });
    }
  }

  const remainingRuntimeParams: Array<{ readonly paramName: string; readonly goTy: string }> = [];
  for (let i = suppliedArgs.length; i < entry.params.length; i++) {
    const p = entry.params[i]!;
    const pDomVal = evalCore(pEnv, fnGlobals, p.ty);
    if (classified.sortSet.has(i)) {
      sortArgs.push("any");
      const nv = makeNeutralVar(i, p.name, pDomVal);
      pEnv.push(nv);
      callParamSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: pDomVal });
    } else if (
      classified.erasedTypeSet.has(i) ||
      classified.propSet.has(i) ||
      (p.implicit && !classified.promotedImplicits.has(i))
    ) {
      const nv = makeNeutralVar(i, p.name, pDomVal);
      pEnv.push(nv);
      callParamSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: pDomVal });
    } else {
      const goParam = makeFreshLocal(p.name, state.usedScopeNames, state.reservedGlobals);
      const goTy = renderValueToGoType(
        pDomVal,
        localTypeNames,
        state.emittedDecls,
        state.enumDefs,
        env.length + i,
        state.symMap,
        fnGlobals,
      );
      remainingRuntimeParams.push({ paramName: goParam, goTy });
      const nv = makeNeutralVar(i, p.name, pDomVal);
      pEnv.push(nv);
      callParamSlots.push({ kind: "runtime", goExpr: goParam, nbeVal: nv, varType: pDomVal });
    }
  }

  const tpClause = sortArgs.length > 0 ? `[${sortArgs.join(", ")}]` : "";
  const retVal = evalCore(pEnv, fnGlobals, entry.retType);
  const finalRetGo = renderValueToGoType(
    retVal,
    localTypeNames,
    state.emittedDecls,
    state.enumDefs,
    env.length + entry.params.length,
    state.symMap,
    fnGlobals,
  );

  const remainingPropChecks: string[] = [];
  if (hasProps) {
    const checkState: EmitState = {
      ...makeEmptyFlags(),
      fileSlug: state.fileSlug,
      globals: fnGlobals,
      enumDefs: state.enumDefs,
      emittedDecls: state.emittedDecls,
      symMap: state.symMap,
      reservedGlobals: state.reservedGlobals,
      usedScopeNames: new Set(state.usedScopeNames),
      usedLocals: new Set(),
    };
    for (const ppIdx of classified.propParamIndices) {
      if (ppIdx < suppliedArgs.length) continue;
      const lowered = lowerPropTermToGoBool(
        entry.params[ppIdx]!.ty,
        callParamSlots.slice(0, ppIdx),
        checkState,
        localTypeNames,
      );
      if (lowered) {
        remainingPropChecks.push(lowered);
      } else {
        remainingPropChecks.push("false");
      }
    }
    mergeFlags(state, checkState);
  }
  const wrapCallWithChecks = (call: string, includeStaged = true): string => {
    const staged = includeStaged ? stagedArgBindings.map((b) => `${b.name} := ${b.expr}`) : [];
    const prelude = staged.length > 0 ? `${staged.join("; ")}; ` : "";
    if (remainingPropChecks.length === 0) {
      if (prelude === "") return call;
      return `func() ${finalRetGo} { ${prelude}return ${call} }()`;
    }
    return `func() ${finalRetGo} { ${prelude}if !(${remainingPropChecks.join(" && ")}) { panic(${JSON.stringify(
      `[Owl Runtime Guard] precondition failed for ${entry.name}`,
    )}) }; return ${call} }()`;
  };

  const declaredRetGo = renderFnDeclaredRetGo(entry, state, localTypeNames);
  const narrowCallResult = (call: string): string =>
    declaredRetGo === "any" && finalRetGo !== "any" && finalRetGo !== "struct{}" && finalRetGo !== goSortTypeName()
      ? `any(${call}).(${finalRetGo})`
      : call;
  if (remainingRuntimeParams.length === 0) {
    return wrapCallWithChecks(`${calleeGoName}${tpClause}(${dataArgs.join(", ")})`);
  }

  const allCallArgs = [...dataArgs, ...remainingRuntimeParams.map((rp) => rp.paramName)].join(", ");
  let innerExpr = wrapCallWithChecks(
    narrowCallResult(`${calleeGoName}${tpClause}(${allCallArgs})`),
    false,
  );
  let curRetGo = finalRetGo;
  for (let k = remainingRuntimeParams.length - 1; k >= 0; k--) {
    const rp = remainingRuntimeParams[k]!;
    innerExpr = `func(${rp.paramName} ${rp.goTy}) ${curRetGo} { return ${innerExpr} }`;
    curRetGo = `func(${rp.goTy}) ${curRetGo}`;
  }
  if (stagedArgBindings.length > 0) {
    const prelude = stagedArgBindings.map((b) => `${b.name} := ${b.expr}`).join("; ");
    return `func() ${curRetGo} { ${prelude}; return ${innerExpr} }()`;
  }
  return innerExpr;
}

function renderFnDeclaredRetGo(
  entry: GlobalFnDef,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
): string | null {
  const calleeGlobals = entry.moduleGlobals ?? state.globals;
  const calleeEnv: Value[] = [];
  const calleeLocalTps = new Map<number, string>();
  const calleeTps: string[] = [];
  for (let pi = 0; pi < entry.params.length; pi++) {
    const p = entry.params[pi]!;
    const pDom = evalCore(calleeEnv, calleeGlobals, p.ty);
    if (p.ty.tag === "Sort" || pDom.tag === "VSort") {
      const tp = makeFreshTypeParamName(p.name, calleeTps);
      calleeTps.push(tp);
      calleeLocalTps.set(pi, tp);
      calleeEnv.push(makeNeutralVar(pi, tp, pDom));
    } else {
      calleeEnv.push(makeNeutralVar(pi, p.name, pDom));
    }
  }
  try {
    return renderCoreToGoType(
      entry.retType,
      calleeEnv,
      calleeLocalTps,
      state.emittedDecls,
      calleeGlobals,
      state.enumDefs,
      state.symMap,
    );
  } catch {
    return null;
  }
}

function maybeAssertAnyCallGo(
  expr: string,
  entry: GlobalFnDef,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
  expectedGoType: string | undefined,
): string {
  if (!expectedGoType || expectedGoType === "any") return expr;
  const declaredRet = renderFnDeclaredRetGo(entry, state, localTypeNames);
  if (declaredRet === "any") {
    return `any(${expr}).(${expectedGoType})`;
  }
  return expr;
}


function isSimpleGoExpr(expr: string): boolean {
  return /^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(expr);
}

function allocUniformParamGoFields(
  ed: GlobalEnumDef,
  variant: GlobalEnumVariant,
  variantFieldGoNames: ReadonlyMap<number, string>,
  uniformValParams: ReadonlyArray<{ readonly paramIdx: number; readonly name: string; readonly isRecoverableFromFields: boolean }>,
): Map<number, string> {
  const used = new Set<string>(variantFieldGoNames.values());
  const out = new Map<number, string>();
  for (const u of uniformValParams) {
    if (u.isRecoverableFromFields) continue;
    const base = `_owlImpl_${toGoExportedName(u.name)}`;
    let candidate = base;
    let idx = 1;
    while (used.has(candidate)) {
      candidate = `${base}_${idx}`;
      idx += 1;
    }
    used.add(candidate);
    out.set(u.paramIdx, candidate);
  }
  return out;
}

function convertGoValueExpr(
  expr: string,
  fromTy: Value | null,
  toTy: Value | null,
  localTypeNames: ReadonlyMap<number, string>,
  state: EmitState,
  depth: number,
  recDepth = 0,
  toGoHint?: string,
): string {
  if (recDepth > 32 || !fromTy || !toTy) return expr;
  if (fromTy === toTy) return expr;
  if (
    (fromTy.tag === "VNeutral" || fromTy.tag === "VSort") &&
    toTy.tag !== "VSort" &&
    toTy.tag !== "VNeutral" &&
    !isErasedValue(toTy, state.enumDefs, depth)
  ) {
    let fromGo = "any";
    try {
      fromGo = renderValueToGoType(
        fromTy,
        localTypeNames,
        state.emittedDecls,
        state.enumDefs,
        depth,
        state.symMap,
        state.globals,
      );
    } catch {
      fromGo = "any";
    }
    if (fromGo === "any") {
      let toGo = toGoHint;
      if (!toGo || toGo === "any") {
        toGo = renderValueToGoType(
          toTy,
          localTypeNames,
          state.emittedDecls,
          state.enumDefs,
          depth,
          state.symMap,
          state.globals,
        );
      }
      if (toGo && toGo !== "any" && toGo !== goSortTypeName()) {
        return `any(${expr}).(${toGo})`;
      }
    }
  }
  if (fromTy.tag === "VRecordType" && toTy.tag === "VRecordType") {
    const fromGo = renderValueToGoType(
      fromTy,
      localTypeNames,
      state.emittedDecls,
      state.enumDefs,
      depth,
      state.symMap,
      fromTy.globals,
    );
    const hintedToGo =
      toGoHint &&
      toGoHint !== "any" &&
      toGoHint !== "struct{}" &&
      toGoHint !== goSortTypeName() &&
      !toGoHint.startsWith("func(") &&
      !toGoHint.startsWith("struct")
        ? toGoHint
        : undefined;
    const toGo =
      hintedToGo ??
      renderValueToGoType(
        toTy,
        localTypeNames,
        state.emittedDecls,
        state.enumDefs,
        depth,
        state.symMap,
        toTy.globals,
      );
    if (fromGo === toGo) return expr;
    if (expr.trim().startsWith(`${toGo}{`)) return expr;

    const collectFields = (ty: Extract<Value, { tag: "VRecordType" }>): Array<{
      readonly name: string;
      readonly goName: string;
      readonly valTy: Value;
    }> => {
      const list: Array<{ readonly name: string; readonly goName: string; readonly valTy: Value }> = [];
      const env = [...ty.env];
      for (let i = 0; i < ty.fields.length; i++) {
        const f = ty.fields[i]!;
        const fVal = evalCore(env, ty.globals, f.ty);
        if (!f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, state.enumDefs, depth + i)) {
          list.push({ name: f.name, goName: toGoExportedName(f.name), valTy: fVal });
        }
        env.push(makeNeutralVar(env.length, f.name, fVal));
      }
      return list;
    };
    const fromFieldsRaw = collectFields(fromTy);
    const toFieldsRaw = collectFields(toTy);
    const fromNames = allocGoStructFieldNames(fromTy.fields.map((f) => f.name));
    const toNames = allocGoStructFieldNames(toTy.fields.map((f) => f.name));
    const fromFields = fromFieldsRaw.map((f) => ({ ...f, goName: fromNames.get(f.name) ?? f.goName }));
    const toFields = toFieldsRaw.map((f) => ({ ...f, goName: toNames.get(f.name) ?? f.goName }));
    if (fromFields.length !== toFields.length) return expr;
    const fromByName = new Map(fromFields.map((f) => [f.name, f]));
    const simple = isSimpleGoExpr(expr);
    if (toFields.length === 0) {
      const emptyLit = `${toGo}{}`;
      if (simple) return emptyLit;
      return `func() ${toGo} { _ = ${expr}; return ${emptyLit} }()`;
    }
    if (fromGo.startsWith("struct") || toGo.startsWith("struct")) {
      let directlyAssignable = true;
      for (const tf of toFields) {
        const ff = fromByName.get(tf.name);
        if (!ff || ff.goName !== tf.goName) {
          directlyAssignable = false;
          break;
        }
        let ffGo = "";
        let tfGo = "";
        try {
          ffGo = renderValueToGoType(
            ff.valTy,
            localTypeNames,
            state.emittedDecls,
            state.enumDefs,
            depth + 1,
            state.symMap,
            fromTy.globals,
          );
          tfGo = renderValueToGoType(
            tf.valTy,
            localTypeNames,
            state.emittedDecls,
            state.enumDefs,
            depth + 1,
            state.symMap,
            toTy.globals,
          );
        } catch {
          directlyAssignable = false;
          break;
        }
        if (ffGo !== tfGo) {
          directlyAssignable = false;
          break;
        }
      }
      if (directlyAssignable) return expr;
    }
    const srcVar = simple
      ? expr
      : makeFreshLocal("_owlSrc", new Set(state.usedScopeNames), state.reservedGlobals);
    const parts: string[] = [];
    for (const tf of toFields) {
      const ff = fromByName.get(tf.name);
      if (!ff) return expr;
      const fieldExpr = `${srcVar}.${ff.goName}`;
      const converted = convertGoValueExpr(
        fieldExpr,
        ff.valTy,
        tf.valTy,
        localTypeNames,
        state,
        depth + 1,
        recDepth + 1,
      );
      parts.push(`${tf.goName}: ${converted}`);
    }
    const literal = `${toGo}{${parts.join(", ")}}`;
    if (simple) return literal;
    return `func() ${toGo} { ${srcVar} := ${expr}; return ${literal} }()`;
  }
  if (fromTy.tag === "VPi" && toTy.tag === "VPi") {
    const fromGo = renderValueToGoType(
      fromTy,
      localTypeNames,
      state.emittedDecls,
      state.enumDefs,
      depth,
      state.symMap,
      state.globals,
    );
    const toGo = renderValueToGoType(
      toTy,
      localTypeNames,
      state.emittedDecls,
      state.enumDefs,
      depth,
      state.symMap,
      state.globals,
    );
    if (fromGo === toGo) return expr;
    if (!fromGo.startsWith("func(") || !toGo.startsWith("func(")) return expr;
    const argName = makeFreshLocal("_owlArg", new Set(state.usedScopeNames), state.reservedGlobals);
    const toDomGo = renderValueToGoType(
      toTy.domain,
      localTypeNames,
      state.emittedDecls,
      state.enumDefs,
      depth,
      state.symMap,
      state.globals,
    );
    const fresh = makeNeutralVar(depth, argName, toTy.domain);
    const fromCod = applyClosure(fromTy.codomain, fresh);
    const toCod = applyClosure(toTy.codomain, fresh);
    const toCodGo = renderValueToGoType(
      toCod,
      localTypeNames,
      state.emittedDecls,
      state.enumDefs,
      depth + 1,
      state.symMap,
      state.globals,
    );
    const callArg = convertGoValueExpr(
      argName,
      toTy.domain,
      fromTy.domain,
      localTypeNames,
      state,
      depth + 1,
      recDepth + 1,
    );
    const callExpr = `${expr}(${callArg})`;
    const resultExpr = convertGoValueExpr(
      callExpr,
      fromCod,
      toCod,
      localTypeNames,
      state,
      depth + 1,
      recDepth + 1,
    );
    if (toCodGo === goSortTypeName()) return `func(${argName} ${toDomGo}) ${toCodGo} { ${resultExpr}; return ${goSortEmptyValue()} }`;
    return `func(${argName} ${toDomGo}) ${toCodGo} { return ${resultExpr} }`;
  }
  if (fromTy.tag === "VEnumType" && toTy.tag === "VEnumType") {
    const fromEd = resolveGoEnumDef(state.globals, state.enumDefs, fromTy.enumName, fromTy.enumId);
    const toEd = resolveGoEnumDef(state.globals, state.enumDefs, toTy.enumName, toTy.enumId);
    if (!fromEd || !toEd || fromEd !== toEd || isPropEnumDefGo(fromEd)) return expr;
    const edGlobals = fromEd.moduleGlobals ?? state.globals;
    const sortIndices = getEnumSortParamIndices(fromEd, edGlobals);
    const fromTpArgs = sortIndices
      .filter((idx) => idx < fromTy.typeArgs.length)
      .map((idx) =>
        renderValueToGoType(
          fromTy.typeArgs[idx]!,
          localTypeNames,
          state.emittedDecls,
          state.enumDefs,
          depth,
          state.symMap,
          edGlobals,
        ),
      );
    const toTpArgs = sortIndices
      .filter((idx) => idx < toTy.typeArgs.length)
      .map((idx) =>
        renderValueToGoType(
          toTy.typeArgs[idx]!,
          localTypeNames,
          state.emittedDecls,
          state.enumDefs,
          depth,
          state.symMap,
          edGlobals,
        ),
      );
    const fromClause = fromTpArgs.length > 0 ? `[${fromTpArgs.join(", ")}]` : "";
    const toClause = toTpArgs.length > 0 ? `[${toTpArgs.join(", ")}]` : "";
    const enumGoName = getEnumGoName(fromEd, fromEd.name, fromEd.enumId, state.symMap);
    const toGo = `${enumGoName}${toClause}`;
    const fromGo = `${enumGoName}${fromClause}`;
    if (fromGo === toGo) return expr;
    const collectVariantFields = (
      v: GlobalEnumVariant,
      typeArgs: ReadonlyArray<Value>,
    ): Array<{ readonly name: string; readonly goName: string; readonly valTy: Value }> => {
      const fieldCls = classifyEnumVariantFields(fromEd, v, edGlobals, state.enumDefs);
      const variantFieldGoNames = allocGoVariantFieldNames(v, fieldCls);
      const curEnv: Value[] = fromEd.params.map((p, pi) =>
        pi < typeArgs.length ? typeArgs[pi]! : makeNeutralVar(pi, p.name, { tag: "VSort", level: 1 }),
      );
      const out: Array<{ readonly name: string; readonly goName: string; readonly valTy: Value }> = [];
      for (let fi = 0; fi < v.fields.length; fi++) {
        const f = v.fields[fi]!;
        const fVal = evalCore(curEnv, edGlobals, f.ty);
        const cls = fieldCls[fi]!;
        if (cls.isRuntimeParam) {
          out.push({
            name: f.name,
            goName: variantFieldGoNames.get(fi) ?? toGoExportedName(f.name),
            valTy: fVal,
          });
        }
        curEnv.push(makeNeutralVar(curEnv.length, f.name, fVal));
      }
      return out;
    };
    const cases: string[] = [];
    for (const v of fromEd.variants) {
      const variantGo = getVariantGoName(fromEd, fromEd.name, fromEd.enumId, v.name, state.symMap);
      const fromVariantTy = `${variantGo}${fromClause}`;
      const toVariantTy = `${variantGo}${toClause}`;
      const srcFields = collectVariantFields(v, fromTy.typeArgs);
      const dstFields = collectVariantFields(v, toTy.typeArgs);
      const dstByName = new Map(dstFields.map((f) => [f.name, f]));
      const fieldCls = classifyEnumVariantFields(fromEd, v, edGlobals, state.enumDefs);
      const hasProof = fieldCls.some((c) => c.isProp);
      const inits: string[] = [];
      for (const sf of srcFields) {
        const df = dstByName.get(sf.name);
        if (!df) continue;
        const srcExpr = `v.${sf.goName}`;
        const converted = convertGoValueExpr(
          srcExpr,
          sf.valTy,
          df.valTy,
          localTypeNames,
          state,
          depth + 1,
          recDepth + 1,
        );
        inits.push(`${df.goName}: ${converted}`);
      }
      if (hasProof) inits.push("_owlValidated: true");
      cases.push(`case ${fromVariantTy}: return ${toVariantTy}{${inits.join(", ")}}`);
    }
    return `func() ${toGo} { switch v := any(${expr}).(type) { ${cases.join("; ")}; default: panic("[Owl Runtime Guard] invalid enum conversion") } }()`;
  }
  return expr;
}

function compileExpr(
  term: CoreTerm,
  env: ReadonlyArray<CompileScopeSlot>,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
  expectedType?: CoreTerm,
  expectedGoType?: string,
): string {
  const valEnv = env.map((s) => s.nbeVal);
  const typeEnv = env.map((s) => s.varType);

  switch (term.tag) {
    case "Var": {
      const idx = env.length - 1 - term.index;
      const slot = env[idx];
      if (!slot || slot.kind === "erased") {
        return goSortEmptyValue();
      }
      markSlotUsed(slot, state);
      if (
        expectedGoType &&
        expectedGoType !== "any" &&
        expectedGoType !== "struct{}" &&
        expectedGoType !== goSortTypeName() &&
        !expectedGoType.startsWith("func(")
      ) {
        let slotGoTy = "any";
        try {
          slotGoTy = renderValueToGoType(
            slot.varType,
            localTypeNames,
            state.emittedDecls,
            state.enumDefs,
            env.length,
            state.symMap,
            state.globals,
          );
        } catch {
          slotGoTy = "any";
        }
        if (slotGoTy === "any") {
          return `any(${slot.goExpr}).(${expectedGoType})`;
        }
      }
      return slot.goExpr;
    }

    case "Global": {
      const entry = resolveGlobalTerm(state.globals, term);
      if (entry?.tag === "Fn") {
        const call = buildFnCallOrPartialGo(entry, [], env, state, localTypeNames);
        return maybeAssertAnyCallGo(call, entry, state, localTypeNames, expectedGoType);
      }
      return goSortEmptyValue();
    }

    case "Sort":
    case "PrimType":
    case "Pi":
    case "RecordType":
    case "EnumType":
    case "EqType":
    case "Refl":
      return goSortEmptyValue();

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
                state.symMap,
              )
            : "any");
        return `func() ${retTy} { panic("unreachable absurd branch") }()`;
      }
      return goSortEmptyValue();

    case "Lit":
      switch (term.lit.tag) {
        case "Nat":
          if (activeGoIntMode === "big") {
            state.needsBigMath = true;
            const v = term.lit.value;
            if (v >= -9223372036854775808n && v <= 9223372036854775807n) {
              return `big.NewInt(${v.toString()})`;
            }
            return `_owlBigLit_${state.fileSlug}(${JSON.stringify(v.toString())})`;
          }
          if (term.lit.value < 0n || term.lit.value > 0xffff_ffff_ffff_ffffn) {
            throw new OwlError(
              "Codegen",
              `Nat literal '${term.lit.value.toString()}n' exceeds Go uint64 range [0, 18446744073709551615]`,
            );
          }
          return `uint64(${term.lit.value.toString()})`;
        case "Int":
          if (activeGoIntMode === "big") {
            state.needsBigMath = true;
            const v = term.lit.value;
            if (v >= -9223372036854775808n && v <= 9223372036854775807n) {
              return `big.NewInt(${v.toString()})`;
            }
            return `_owlBigLit_${state.fileSlug}(${JSON.stringify(v.toString())})`;
          }
          if (term.lit.value < -9223372036854775808n || term.lit.value > 9223372036854775807n) {
            throw new OwlError(
              "Codegen",
              `Int literal '${term.lit.value.toString()}' exceeds Go int64 range [-9223372036854775808, 9223372036854775807]`,
            );
          }
          if (term.lit.value === -9223372036854775808n) {
            return "int64(-1 << 63)";
          }
          return `int64(${term.lit.value.toString()})`;
        case "Bool":
          return term.lit.value ? "true" : "false";
        case "String":
          return JSON.stringify(term.lit.value);
        case "Unit":
          return "struct{}{}";
      }

    case "Unary": {
      const inner = compileExpr(
        term.expr,
        env,
        state,
        localTypeNames,
        undefined,
        term.op === "!" ? "bool" : activeGoIntMode === "big" ? "*big.Int" : "int64",
      );
      if (term.op === "!") {
        return `!(${inner})`;
      }
      if (activeGoIntMode === "big") {
        state.needsBigMath = true;
        return `_owlBigNeg_${state.fileSlug}(${inner})`;
      }
      state.needsIntNeg = true;
      return `_owlIntNeg_${state.fileSlug}(${inner})`;
    }

    case "Bin": {
      let operandGo: string | undefined;
      if (
        term.op === "+" ||
        term.op === "-" ||
        term.op === "*" ||
        term.op === "/" ||
        term.op === "%" ||
        term.op === "<" ||
        term.op === "<=" ||
        term.op === ">" ||
        term.op === ">="
      ) {
        operandGo =
          activeGoIntMode === "big"
            ? term.domainKind === "String"
              ? "string"
              : "*big.Int"
            : term.domainKind === "Int"
              ? "int64"
              : term.domainKind === "String"
                ? "string"
                : "uint64";
      } else if (term.op === "&&" || term.op === "||") {
        operandGo = "bool";
      }
      const l = compileExpr(term.left, env, state, localTypeNames, undefined, operandGo);
      const r = compileExpr(term.right, env, state, localTypeNames, undefined, operandGo);
      if (activeGoIntMode === "big" && term.domainKind !== "String") {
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
          const lVal = inferCoreValue(term.left, valEnv, typeEnv, state.globals, state.enumDefs);
          const rVal = inferCoreValue(term.right, valEnv, typeEnv, state.globals, state.enumDefs);
          const tyForEq = lVal ?? rVal;
          if (activeGoIntMode === "big") {
            const numericBig =
              (lVal?.tag === "VPrimType" && (lVal.kind === "Nat" || lVal.kind === "Int")) ||
              (rVal?.tag === "VPrimType" && (rVal.kind === "Nat" || rVal.kind === "Int"));
            if (numericBig) {
              state.needsBigMath = true;
              return `(_owlBigCmp_${state.fileSlug}(${l}, ${r}) ${term.op} 0)`;
            }
            if (tyForEq !== null && !isComparableValue(tyForEq, state.globals, state.enumDefs)) {
              state.needsBigDeepEqual = true;
              state.needsReflect = true;
              const eq = `_owlBigDeepEqual_${state.fileSlug}(${l}, ${r})`;
              return term.op === "==" ? eq : `!(${eq})`;
            }
          }
          const undecidable =
            !tyForEq ||
            isErasedValue(tyForEq, state.enumDefs, env.length) ||
            typeContainsErasedDistinctionGo(tyForEq, state.globals, state.enumDefs) ||
            valueContainsFuncGo(tyForEq, state.globals, state.enumDefs) ||
            (lVal !== null &&
              (isErasedValue(lVal, state.enumDefs, env.length) ||
                typeContainsErasedDistinctionGo(lVal, state.globals, state.enumDefs) ||
                valueContainsFuncGo(lVal, state.globals, state.enumDefs))) ||
            (rVal !== null &&
              (isErasedValue(rVal, state.enumDefs, env.length) ||
                typeContainsErasedDistinctionGo(rVal, state.globals, state.enumDefs) ||
                valueContainsFuncGo(rVal, state.globals, state.enumDefs)));
          if (undecidable) {
            state.needsReflect = true;
            state.needsDecidableEq = true;
            const eq = `_owlDecidableEq_${state.fileSlug}(${l}, ${r})`;
            return term.op === "==" ? eq : `!(${eq})`;
          }
          const comparable = isComparableValue(tyForEq, state.globals, state.enumDefs);
          if (comparable) {
            if (tyForEq.tag === "VEnumType") {
              const ifaceGo = renderValueToGoType(
                tyForEq,
                localTypeNames,
                state.emittedDecls,
                state.enumDefs,
                env.length,
                state.symMap,
                state.globals,
              );
              if (ifaceGo !== goSortTypeName() && ifaceGo !== "struct{}" && ifaceGo !== "any") {
                return `(${ifaceGo}(${l}) ${term.op} ${ifaceGo}(${r}))`;
              }
            }
            let lExpr = l;
            let rExpr = r;
            if (lVal && rVal) {
              rExpr = convertGoValueExpr(r, rVal, lVal, localTypeNames, state, env.length);
            }
            return `(${lExpr} ${term.op} ${rExpr})`;
          }
          state.needsReflect = true;
          const eq = `reflect.DeepEqual(${l}, ${r})`;
          return term.op === "==" ? eq : `!(${eq})`;
        }
      }
    }

    case "Field": {
      const targetTy = inferCoreValue(term.target, valEnv, typeEnv, state.globals, state.enumDefs);
      const targetExpectedGo =
        targetTy && targetTy.tag === "VRecordType"
          ? renderValueToGoType(
              targetTy,
              localTypeNames,
              state.emittedDecls,
              state.enumDefs,
              env.length,
              state.symMap,
              state.globals,
            )
          : undefined;
      let target = compileExpr(term.target, env, state, localTypeNames, undefined, targetExpectedGo);
      if (
        targetTy &&
        targetTy.tag === "VRecordType" &&
        targetExpectedGo &&
        !target.includes(".") &&
        !target.startsWith("(")
      ) {
        // Ensure function-call/dependent values are narrowed to the expected record type when needed.
        if (/^[A-Za-z_][A-Za-z0-9_]*\(/.test(target) || target.includes("(")) {
          target = `any(${target}).(${targetExpectedGo})`;
        } else if (target.includes("any(")) {
          target = `any(${target}).(${targetExpectedGo})`;
        }
      }
      const fieldExpr =
        targetTy?.tag === "VRecordType"
          ? `${target}.${allocGoStructFieldNames(targetTy.fields.map((f) => f.name)).get(term.field) ?? toGoExportedName(term.field)}`
          : `${target}.${toGoExportedName(term.field)}`;
      if (expectedGoType && expectedGoType !== "any" && expectedGoType !== goSortTypeName()) {
        const fieldTy = inferCoreValue(term, valEnv, typeEnv, state.globals, state.enumDefs);
        let fieldGo = "any";
        if (fieldTy) {
          try {
            fieldGo = renderValueToGoType(
              fieldTy,
              localTypeNames,
              state.emittedDecls,
              state.enumDefs,
              env.length,
              state.symMap,
              state.globals,
            );
          } catch {
            fieldGo = "any";
          }
        }
        if (fieldGo === "any") {
          return `any(${fieldExpr}).(${expectedGoType})`;
        }
      }
      return fieldExpr;
    }

    case "RecordLit": {
      const resolvedAlias = resolveRecordTargetAlias(
        expectedType,
        env,
        state.globals,
        state.enumDefs,
        localTypeNames,
        state.emittedDecls,
        state.symMap,
      );
      const expectedHeaderCandidate =
        expectedGoType &&
        expectedGoType !== "any" &&
        expectedGoType !== "struct{}" &&
        expectedGoType !== goSortTypeName() &&
        !expectedGoType.startsWith("func(")
          ? expectedGoType
          : undefined;
      const headerFromExpectedGo =
        expectedHeaderCandidate &&
        (!resolvedAlias || resolvedAlias.structExpr !== expectedHeaderCandidate)
          ? expectedHeaderCandidate
          : undefined;
      const fieldExpected = getRecordFieldExpectedTypes(resolvedAlias?.valueType ?? null);
      const activeFields = term.fields.filter((f) => !f.erased);
      if (activeFields.length === 0) {
        const emptyHdr = resolvedAlias?.structExpr ?? headerFromExpectedGo;
        return emptyHdr ? `${emptyHdr}{}` : "struct{}{}";
      }

      const recordFieldNamesForMap =
        resolvedAlias?.valueType?.tag === "VRecordType"
          ? resolvedAlias.valueType.fields.map((f) => f.name)
          : headerFromExpectedGo
            ? (findRecordFieldNamesByGoName(
                headerFromExpectedGo,
                state.globals,
                state.emittedDecls,
                state.symMap,
              ) ?? activeFields.map((f) => f.name))
            : activeFields.map((f) => f.name);
      const recordFieldGoMap = allocGoStructFieldNames(recordFieldNamesForMap);

      const structHeader =
        headerFromExpectedGo ??
        resolvedAlias?.structExpr ??
        (() => {
          const defs = activeFields.map((f) => {
            const fVal = inferCoreValue(f.val, valEnv, typeEnv, state.globals, state.enumDefs);
            const fGo = fVal
              ? renderValueToGoType(
                  fVal,
                  localTypeNames,
                  state.emittedDecls,
                  state.enumDefs,
                  env.length,
                  state.symMap,
                  state.globals,
                )
              : "any";
            const fName = recordFieldGoMap.get(f.name) ?? toGoExportedName(f.name);
            return `${fName} ${fGo} \`json:${JSON.stringify(f.name)}\``;
          });
          return `struct { ${defs.join("; ")} }`;
        })();

      const inits = activeFields.map((f) => {
        const fInfo = fieldExpected.get(f.name);
        const fExpectedGo = fInfo
          ? renderCoreToGoType(
              fInfo.coreTy,
              fInfo.env,
              localTypeNames,
              state.emittedDecls,
              fInfo.globals,
              state.enumDefs,
              state.symMap,
            )
          : undefined;
        let valExpr = compileExpr(
          f.val,
          env,
          state,
          localTypeNames,
          undefined,
          fExpectedGo,
        );
        if (fInfo) {
          const actualFieldTy = inferCoreValue(f.val, valEnv, typeEnv, state.globals, state.enumDefs);
          valExpr = convertGoValueExpr(valExpr, actualFieldTy, fInfo.value, localTypeNames, state, env.length, 0, fExpectedGo);
        }
        const fName = recordFieldGoMap.get(f.name) ?? toGoExportedName(f.name);
        return `${fName}: ${valExpr}`;
      });
      return `${structHeader}{${inits.join(", ")}}`;
    }

    case "EnumVal": {
      const ed = resolveGoEnumDef(state.globals, state.enumDefs, term.enumName, term.enumId);
      if (isPropEnumTermGo(term, state.globals, state.enumDefs)) {
        return goSortEmptyValue();
      }
      const enumGlobals = ed?.moduleGlobals ?? state.globals;
      const enumGoName = getEnumGoName(ed, term.enumName, term.enumId, state.symMap);
      const goStruct = getVariantGoName(ed, term.enumName, term.enumId, term.variant, state.symMap);
      const sortIndices = getEnumSortParamIndices(ed, enumGlobals);
      const rawTypeArgs = term.typeArgs ?? [];
      const expectedEnumUnwrapped = expectedType
        ? unwrapEnumTypeArgs(expectedType, state.globals, state.enumDefs)
        : null;
      const expectedSameEnumArgs =
        expectedEnumUnwrapped &&
        (expectedEnumUnwrapped.enumName === term.enumName ||
          (ed !== undefined &&
            resolveGoEnumDef(state.globals, state.enumDefs, expectedEnumUnwrapped.enumName, expectedEnumUnwrapped.enumId) === ed))
          ? expectedEnumUnwrapped.typeArgs
          : undefined;
      const effectiveTypeArgs = rawTypeArgs.map((arg, idx) => expectedSameEnumArgs?.[idx] ?? arg);
      const renderedTps = sortIndices
        .filter((idx) => idx < effectiveTypeArgs.length)
        .map((idx) =>
          renderCoreToGoType(
            effectiveTypeArgs[idx]!,
            valEnv,
            localTypeNames,
            state.emittedDecls,
            enumGlobals,
            state.enumDefs,
            state.symMap,
          ),
        );
      const tpClause = renderedTps.length > 0 ? `[${renderedTps.join(", ")}]` : "";
      const variantDef = ed?.variants.find((v) => v.name === term.variant);
      const fieldCls =
        ed && variantDef ? classifyEnumVariantFields(ed, variantDef, enumGlobals, state.enumDefs) : undefined;
      const variantFieldGoNames = variantDef ? allocGoVariantFieldNames(variantDef, fieldCls) : new Map<number, string>();

      // Compute instantiated expected Go types for variant fields so nested records use named Go types
      const fieldExpectedGoTypes = new Map<number, string>();
      const fieldExpectedValTys = new Map<number, Value>();
      if (ed && variantDef) {
        const fTypeEnv: Value[] = [];
        for (let pi = 0; pi < ed.params.length; pi++) {
          if (pi < rawTypeArgs.length) {
            fTypeEnv.push(evalCore(valEnv, enumGlobals, rawTypeArgs[pi]!));
          } else {
            const p = ed.params[pi]!;
            const dom = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(fTypeEnv, enumGlobals, p.ty);
            fTypeEnv.push(makeNeutralVar(env.length + pi, p.name, dom));
          }
        }
        const paramGoTypeMap = new Map<number, string>();
        for (let pi = 0; pi < ed.params.length; pi++) {
          if (pi < effectiveTypeArgs.length) {
            paramGoTypeMap.set(
              env.length + pi,
              renderCoreToGoType(
                effectiveTypeArgs[pi]!,
                valEnv,
                localTypeNames,
                state.emittedDecls,
                enumGlobals,
                state.enumDefs,
                state.symMap,
              ),
            );
          }
        }
        const paramNeutralEnv: Value[] = ed.params.map((p, pi) =>
          makeNeutralVar(
            env.length + pi,
            p.name,
            fTypeEnv[pi] ?? { tag: "VSort", level: 1 },
          ),
        );
        const paramConcreteEnv: Value[] = ed.params.map((p, pi) => {
          const ta = effectiveTypeArgs[pi];
          if (ta) {
            try {
              return evalCore(valEnv, enumGlobals, ta);
            } catch {
              // fall through to neutral
            }
          }
          return paramNeutralEnv[pi]!;
        });
        const mergedLocalTps = new Map<number, string>(localTypeNames);
        for (const [k, v] of paramGoTypeMap) {
          mergedLocalTps.set(k, v);
        }
        const curVEnv = [...paramNeutralEnv];
        const curVValEnv = [...paramConcreteEnv];
        for (let fi = 0; fi < variantDef.fields.length; fi++) {
          const vf = variantDef.fields[fi]!;
          const vfVal = evalCore(curVEnv, enumGlobals, vf.ty);
          const vfValTy = evalCore(curVValEnv, enumGlobals, vf.ty);
          const cls = fieldCls?.[fi];
          if (!cls || cls.isRuntimeParam) {
            const expectedFieldGo = renderCoreToGoType(
              vf.ty,
              curVEnv,
              mergedLocalTps,
              state.emittedDecls,
              enumGlobals,
              state.enumDefs,
              state.symMap,
            );
            fieldExpectedGoTypes.set(fi, expectedFieldGo);
            fieldExpectedValTys.set(fi, vfValTy);
          }
          curVEnv.push(makeNeutralVar(curVEnv.length, vf.name, vfVal));
          curVValEnv.push(makeNeutralVar(curVValEnv.length, vf.name, vfValTy));
        }
      }

      const inits: string[] = [];
      if (ed && variantDef) {
        const uniformValParams = classifyEnumUniformValueParams(ed, variantDef, enumGlobals, state.enumDefs);
        const uniformFieldNames = allocUniformParamGoFields(
          ed,
          variantDef,
          variantFieldGoNames,
          uniformValParams,
        );
        for (const u of uniformValParams) {
          if (u.isRecoverableFromFields) continue;
          const argCore = effectiveTypeArgs[u.paramIdx];
          if (!argCore) continue;
          const valExpr = compileExpr(argCore, env, state, localTypeNames);
          const fieldName = uniformFieldNames.get(u.paramIdx) ?? `_owlImpl_${toGoExportedName(u.name)}`;
          inits.push(`${fieldName}: ${valExpr}`);
        }
      }
      for (let fi = 0; fi < term.fields.length; fi++) {
        const f = term.fields[fi]!;
        const cls = fieldCls?.[fi];
        if (cls) {
          if (!cls.isRuntimeParam) continue;
          const expFieldGo = fieldExpectedGoTypes.get(fi);
          let valExpr = compileExpr(f.val, env, state, localTypeNames, undefined, expFieldGo);
          const expFieldVal = fieldExpectedValTys.get(fi);
          if (expFieldVal) {
            const actualFieldTy = inferCoreValue(f.val, valEnv, typeEnv, state.globals, state.enumDefs);
            valExpr = convertGoValueExpr(valExpr, actualFieldTy, expFieldVal, localTypeNames, state, env.length, 0, expFieldGo);
          }
          const goFieldName = variantFieldGoNames.get(fi) ?? toGoExportedName(f.name);
          inits.push(`${goFieldName}: ${valExpr}`);
        } else {
          if (f.erased) continue;
          const valExpr = compileExpr(f.val, env, state, localTypeNames);
          inits.push(`${toGoExportedName(f.name)}: ${valExpr}`);
        }
      }
      if (fieldCls?.some((c) => c.isProp)) {
        inits.push("_owlValidated: true");
      }

      if (ed) {
        const vKey = `${ed.enumId ?? ed.name}::${term.variant}`;
        const fallbackFields = state.symMap.variantFallbackIdxFields.get(vKey);
        if (fallbackFields) {
          for (const [pos, fieldName] of fallbackFields) {
            const taCore = rawTypeArgs[pos];
            if (taCore) {
              const idxGoExpr = compileExpr(taCore, env, state, localTypeNames);
              inits.push(`${fieldName}: ${idxGoExpr}`);
            }
          }
        }
      }

      return `${goStruct}${tpClause}{${inits.join(", ")}}`;
    }

    case "App": {
      const { head, args } = flattenAppSpine(term);
      // Direct optimization for elaborated enum constructors: Lam(..., EnumVal(...)) applied to args
      if (head.tag === "Lam") {
        let cur: CoreTerm = head;
        const lamDomains: CoreTerm[] = [];
        let validLam = true;
        while (lamDomains.length < args.length) {
          if (cur.tag !== "Lam") {
            validLam = false;
            break;
          }
          lamDomains.push(cur.domain);
          cur = cur.body;
        }
        if (validLam && cur.tag === "EnumVal") {
          const extEnv: CompileScopeSlot[] = [...env];
          const curNbeEnv: Value[] = [...valEnv];
          for (let i = 0; i < args.length; i++) {
            const argCore = args[i]!;
            const domCore = lamDomains[i]!;
            const domVal = evalCore(curNbeEnv, state.globals, domCore);
            let argNbe: Value;
            try {
              argNbe = evalCore(valEnv, state.globals, argCore);
            } catch {
              argNbe = makeNeutralVar(curNbeEnv.length, `arg_${i}`, domVal);
            }
            curNbeEnv.push(argNbe);
            const isErased =
              argCore.tag === "Sort" ||
              argCore.tag === "EqType" ||
              argCore.tag === "Refl" ||
              argCore.tag === "Proof" ||
              domCore.tag === "Sort" ||
              isErasedValue(domVal, state.enumDefs, curNbeEnv.length);
            const actualArgTy =
              inferCoreValue(argCore, valEnv, typeEnv, state.globals, state.enumDefs) ?? domVal;
            if (isErased) {
              extEnv.push({
                kind: "erased",
                goExpr: goSortEmptyValue(),
                nbeVal: argNbe,
                varType: actualArgTy,
              });
            } else {
              const argGo = compileExpr(argCore, env, state, localTypeNames);
              extEnv.push({
                kind: "runtime",
                goExpr: argGo,
                nbeVal: argNbe,
                varType: actualArgTy,
              });
            }
          }
          return compileExpr(cur, extEnv, state, localTypeNames, expectedType, expectedGoType);
        }
      }
      if (head.tag === "Global") {
        const entry = resolveGlobalTerm(state.globals, head);
        if (entry?.tag === "Law") {
          return goSortEmptyValue();
        }
        if (entry?.tag === "Fn") {
          if (args.length <= entry.params.length) {
            const call = buildFnCallOrPartialGo(entry, args, env, state, localTypeNames);
            return args.length === entry.params.length
              ? maybeAssertAnyCallGo(call, entry, state, localTypeNames, expectedGoType)
              : call;
          }
          const prefixArgs = args.slice(0, entry.params.length);
          const baseCall = buildFnCallOrPartialGo(
            entry,
            prefixArgs,
            env,
            state,
            localTypeNames,
          );
          const entryGlobals = entry.moduleGlobals ?? state.globals;
          const prefixEnv: Value[] = [];
          for (let pi = 0; pi < prefixArgs.length; pi++) {
            const param = entry.params[pi]!;
            const domVal = evalCore(prefixEnv, entryGlobals, param.ty);
            let argVal: Value;
            try {
              const argCore = prefixArgs[pi]!;
              const refinedSlot =
                argCore.tag === "Var" ? env[env.length - 1 - argCore.index] : undefined;
              argVal = refinedSlot?.refinedValue ?? evalCore(valEnv, state.globals, argCore);
            } catch {
              argVal = makeNeutralVar(pi, param.name, domVal);
            }
            prefixEnv.push(argVal);
          }
          let curVal: Value | null = null;
          try {
            curVal = evalCore(prefixEnv, entryGlobals, entry.retType);
          } catch {
            curVal = null;
          }
          let curExpr = baseCall;
          for (const extra of args.slice(entry.params.length)) {
            if (extra.tag === "Sort" || extra.tag === "EqType" || extra.tag === "Refl" || extra.tag === "Proof") {
              continue;
            }
            const extraTy = inferCoreValue(extra, valEnv, typeEnv, state.globals, state.enumDefs);
            if (extraTy && isErasedValue(extraTy, state.enumDefs, env.length)) {
              continue;
            }
            if (curVal?.tag === "VPi") {
              const domGo = renderValueToGoType(
                curVal.domain,
                localTypeNames,
                state.emittedDecls,
                state.enumDefs,
                env.length,
                state.symMap,
                state.globals,
              );
              const fnGo = renderValueToGoType(
                curVal,
                localTypeNames,
                state.emittedDecls,
                state.enumDefs,
                env.length,
                state.symMap,
                state.globals,
              );
              const extraGo = compileExpr(extra, env, state, localTypeNames, undefined, domGo);
              curExpr = `any(${curExpr}).(${fnGo})(${extraGo})`;
              let extraVal: Value;
              try {
                extraVal = evalCore(valEnv, state.globals, extra);
              } catch {
                extraVal = makeNeutralVar(env.length, "_", curVal.domain);
              }
              curVal = applyClosure(curVal.codomain, extraVal);
            } else {
              curExpr = `${curExpr}(${compileExpr(extra, env, state, localTypeNames)})`;
            }
          }
          return curExpr;
        }
      }
      let curExpr = compileExpr(head, env, state, localTypeNames);
      const headFnTy = inferCoreValue(head, valEnv, typeEnv, state.globals, state.enumDefs);
      const headFnGoSig =
        headFnTy?.tag === "VPi"
          ? renderValueToGoType(
              headFnTy,
              localTypeNames,
              state.emittedDecls,
              state.enumDefs,
              env.length,
              state.symMap,
              state.globals,
            )
          : undefined;
      const headRetMayBeAny =
        Boolean(headFnGoSig) &&
        /\)\s+any$/.test(headFnGoSig!) &&
        !headFnGoSig!.startsWith("func() any");
      let curFnTy = headFnTy;
      for (const a of args) {
        let paramDom: Value | null = null;
        if (curFnTy?.tag === "VPi") {
          paramDom = curFnTy.domain;
          let argNbe: Value;
          try {
            argNbe = evalCore(valEnv, state.globals, a);
          } catch {
            argNbe = makeNeutralVar(valEnv.length, "_", curFnTy.domain);
          }
          curFnTy = applyClosure(curFnTy.codomain, argNbe);
        } else {
          curFnTy = null;
        }
        if (a.tag === "Sort" || a.tag === "EqType" || a.tag === "Refl" || a.tag === "Proof") {
          continue;
        }
        if (paramDom && isErasedValue(paramDom, state.enumDefs, env.length)) {
          continue;
        }
        const aTy = paramDom ?? inferCoreValue(a, valEnv, typeEnv, state.globals, state.enumDefs);
        if (aTy && isErasedValue(aTy, state.enumDefs, env.length)) {
          continue;
        }
        const expArgGo = paramDom
          ? renderValueToGoType(
              paramDom,
              localTypeNames,
              state.emittedDecls,
              state.enumDefs,
              env.length,
              state.symMap,
              state.globals,
            )
          : undefined;
        let argExpr = compileExpr(a, env, state, localTypeNames, undefined, expArgGo);
        if (paramDom) {
          const actualArgTy = inferCoreValue(a, valEnv, typeEnv, state.globals, state.enumDefs);
          argExpr = convertGoValueExpr(argExpr, actualArgTy, paramDom, localTypeNames, state, env.length, 0, expArgGo);
        }
        curExpr = `${curExpr}(${argExpr})`;
      }
      if (headRetMayBeAny && curFnTy && !isErasedValue(curFnTy, state.enumDefs, env.length)) {
        const resultGo = renderValueToGoType(
          curFnTy,
          localTypeNames,
          state.emittedDecls,
          state.enumDefs,
          env.length,
          state.symMap,
          state.globals,
        );
        if (resultGo !== "any") {
          curExpr = `any(${curExpr}).(${resultGo})`;
        }
      }
      if (curFnTy && (curFnTy.tag === "VRecordType" || curFnTy.tag === "VEnumType")) {
        const resVar = makeFreshLocal("res", state.usedScopeNames, state.reservedGlobals);
        const chkState: EmitState = {
          ...state,
          ...makeEmptyFlags(),
          usedScopeNames: new Set(state.usedScopeNames),
          usedLocals: new Set(),
        };
        const checks: string[] = [];
        if (curFnTy.tag === "VRecordType") {
          collectRecordInvariantChecksGo(resVar, resVar, curFnTy, env, chkState, localTypeNames, checks);
        } else {
          collectEnumChecksGo(resVar, curFnTy, env, chkState, localTypeNames, checks);
        }
        if (checks.length > 0) {
          mergeFlags(state, chkState);
          for (const l of chkState.usedLocals) {
            state.usedLocals.add(l);
          }
          const retGo = renderValueToGoType(
            curFnTy,
            localTypeNames,
            state.emittedDecls,
            state.enumDefs,
            env.length,
            state.symMap,
            state.globals,
          );
          return `func() ${retGo} { ${resVar} := ${curExpr}; if !(${checks.join(" && ")}) { panic("[Owl Runtime Guard] callback return invariant failed") }; return ${resVar} }()`;
        }
      }
      return curExpr;
    }

    case "Lam": {
      const domVal = evalCore(valEnv, state.globals, term.domain);
      const isErased = term.domain.tag === "Sort" || isErasedValue(domVal, state.enumDefs, env.length);
      const freshNbe = makeNeutralVar(env.length, term.name, domVal);

      let expectedCodCore: CoreTerm | undefined;
      let expectedCodVal: Value | null = null;
      if (expectedType) {
        if (expectedType.tag === "Pi") {
          expectedCodCore = expectedType.codomain;
        }
        const expVal = evalCore(valEnv, state.globals, expectedType);
        if (expVal.tag === "VPi") {
          expectedCodVal = applyClosure(expVal.codomain, freshNbe);
        }
      }

      if (isErased) {
        const nextSlot: CompileScopeSlot = {
          kind: "erased",
          goExpr: goSortEmptyValue(),
          nbeVal: freshNbe,
          varType: domVal,
        };
        const nextExpGo = expectedCodVal
          ? renderValueToGoType(
              expectedCodVal,
              localTypeNames,
              state.emittedDecls,
              state.enumDefs,
              env.length + 1,
              state.symMap,
              state.globals,
            )
          : expectedGoType;
        const bodyExpr = compileExpr(term.body, [...env, nextSlot], state, localTypeNames, expectedCodCore, nextExpGo);
        if (term.domain.tag !== "Sort" && isPropValueGo(domVal, state.enumDefs, env.length)) {
          const lowered = lowerPropTermToGoBool(term.domain, env, state, localTypeNames);
          const checkExpr = lowered ?? "false";
          let retGo = nextExpGo;
          if (!retGo || retGo === "any") {
            const bodyTy =
              expectedCodVal ??
              inferCoreValue(
                term.body,
                [...valEnv, freshNbe],
                [...typeEnv, domVal],
                state.globals,
                state.enumDefs,
              );
            if (bodyTy) {
              retGo = renderValueToGoType(
                bodyTy,
                localTypeNames,
                state.emittedDecls,
                state.enumDefs,
                env.length + 1,
                state.symMap,
                state.globals,
              );
            }
          }
          const finalGo = retGo ?? "any";
          if (finalGo === goSortTypeName() || finalGo === "struct{}") {
            const zero = finalGo === "struct{}" ? "struct{}{}" : goSortEmptyValue();
            return `func() ${finalGo} { if !(${checkExpr}) { panic("[Owl Runtime Guard] precondition failed for proof lambda") }; _ = ${bodyExpr}; return ${zero} }()`;
          }
          return `func() ${finalGo} { if !(${checkExpr}) { panic("[Owl Runtime Guard] precondition failed for proof lambda") }; return ${bodyExpr} }()`;
        }
        return bodyExpr;
      }

      const pName = makeFreshLocal(term.name, state.usedScopeNames, state.reservedGlobals);
      const domGo = renderCoreToGoType(
        term.domain,
        valEnv,
        localTypeNames,
        state.emittedDecls,
        state.globals,
        state.enumDefs,
        state.symMap,
      );
      const nextSlot: CompileScopeSlot = {
        kind: "runtime",
        goExpr: pName,
        rootLocal: pName,
        nbeVal: freshNbe,
        varType: domVal,
      };
      const inferredBodyTy =
        expectedCodVal ??
        inferCoreValue(
          term.body,
          [...valEnv, freshNbe],
          [...typeEnv, domVal],
          state.globals,
          state.enumDefs,
        );
      let retGo = expectedCodCore
        ? renderCoreToGoType(
            expectedCodCore,
            [...valEnv, freshNbe],
            localTypeNames,
            state.emittedDecls,
            state.globals,
            state.enumDefs,
            state.symMap,
          )
        : inferredBodyTy
          ? renderValueToGoType(
              inferredBodyTy,
              localTypeNames,
              state.emittedDecls,
              state.enumDefs,
              env.length + 1,
              state.symMap,
              state.globals,
            )
          : undefined;
      if (!retGo && expectedGoType && expectedGoType.startsWith(`func(${domGo}) `)) {
        retGo = expectedGoType.slice(`func(${domGo}) `.length);
      }
      const finalRetGo = retGo ?? "any";
      const bodyLines = compileReturnLines(
        term.body,
        [...env, nextSlot],
        state,
        localTypeNames,
        "  ",
        expectedCodCore,
        finalRetGo,
      );
      const lambdaState: EmitState = {
        ...makeEmptyFlags(),
        fileSlug: state.fileSlug,
        globals: state.globals,
        enumDefs: state.enumDefs,
        emittedDecls: state.emittedDecls,
        symMap: state.symMap,
        reservedGlobals: state.reservedGlobals,
        usedScopeNames: new Set(state.usedScopeNames),
        usedLocals: new Set(),
      };
      const lambdaChecks = collectParamDomainChecksGo(
        [{ index: env.length, goParam: pName, valTy: domVal, coreTy: term.domain }],
        [],
        new Map([[env.length, pName]]),
        [...env, nextSlot],
        lambdaState,
        localTypeNames,
      );
      mergeFlags(state, lambdaState);
      if (lambdaChecks.length > 0) {
        bodyLines.unshift(
          `  if !(${lambdaChecks.join(" && ")}) {`,
          `    panic("[Owl Runtime Guard] argument invariant failed for lambda")`,
          "  }",
        );
      }
      if (!state.usedLocals.has(pName)) {
        bodyLines.unshift(`  _ = ${pName}`);
      }
      return `func(${pName} ${domGo}) ${finalRetGo} {\n${bodyLines.join("\n")}\n}`;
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
              state.symMap,
            )
          : (() => {
              const inf = inferCoreValue(term, valEnv, typeEnv, state.globals, state.enumDefs);
              return inf
                ? renderValueToGoType(
                    inf,
                    localTypeNames,
                    state.emittedDecls,
                    state.enumDefs,
                    env.length,
                    state.symMap,
                    state.globals,
                  )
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

function refineGoSlotsForBranch(
  env: ReadonlyArray<CompileScopeSlot>,
  condCore: CoreTerm,
  branch: "then" | "else",
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
): ReadonlyArray<CompileScopeSlot> {
  const valEnv = env.map((s) => s.nbeVal);
  let condVal: Value;
  try {
    condVal = evalCore(valEnv, state.globals, condCore);
  } catch {
    return env;
  }
  if (condVal.tag !== "VNeutral") return env;
  const refinedCondEnv = env.map((slot) => {
    if (
      slot.kind === "runtime" &&
      slot.varType.tag === "VPrimType" &&
      slot.varType.kind === "Bool" &&
      slot.nbeVal.tag === "VNeutral"
    ) {
      let matchesCond = false;
      try {
        matchesCond = conv(env.length, condVal, slot.nbeVal, true);
      } catch {
        matchesCond = false;
      }
      if (matchesCond) {
        return { ...slot, refinedValue: { tag: "VBool" as const, value: branch === "then" } };
      }
    }
    return slot;
  });
  return refinedCondEnv.map((slot) => {
    const vt = slot.varType;
    if (vt.tag !== "VNeutral" || vt.neu.tag !== "NIf") return slot;
    let matches = false;
    try {
      matches = conv(
        env.length,
        condVal,
        { tag: "VNeutral", ty: null, neu: vt.neu.cond },
        true,
      );
    } catch {
      matches = false;
    }
    if (!matches) return slot;
    const branchCore = branch === "then" ? vt.neu.thenBranch : vt.neu.elseBranch;
    let refined: Value;
    try {
      refined = evalCore(vt.neu.env, vt.neu.globals, branchCore);
    } catch {
      return slot;
    }
    let refinedGo = "any";
    try {
      refinedGo = renderValueToGoType(
        refined,
        localTypeNames,
        state.emittedDecls,
        state.enumDefs,
        env.length,
        state.symMap,
        state.globals,
      );
    } catch {
      refinedGo = "any";
    }
    let originalGo = "any";
    try {
      originalGo = renderValueToGoType(
        vt,
        localTypeNames,
        state.emittedDecls,
        state.enumDefs,
        env.length,
        state.symMap,
        state.globals,
      );
    } catch {
      originalGo = "any";
    }
    if (
      slot.kind === "runtime" &&
      originalGo === "any" &&
      refinedGo !== "any" &&
      refinedGo !== "struct{}" &&
      refinedGo !== goSortTypeName()
    ) {
      return {
        ...slot,
        varType: refined,
        goExpr: `any(${slot.goExpr}).(${refinedGo})`,
      };
    }
    return { ...slot, varType: refined };
  });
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
  const valEnv = env.map((s) => s.nbeVal);
  const typeEnv = env.map((s) => s.varType);

  switch (term.tag) {
    case "Let": {
      const tyVal = evalCore(valEnv, state.globals, term.ty);
      let nbeBound: Value;
      try {
        nbeBound = evalCore(valEnv, state.globals, term.val);
      } catch {
        nbeBound = makeNeutralVar(env.length, term.name, tyVal);
      }
      const shiftedExpected = shiftCoreTerm(expectedType, 1);
      if (term.ty.tag === "Sort" || isErasedValue(tyVal, state.enumDefs, env.length)) {
        const slot: CompileScopeSlot = {
          kind: "erased",
          goExpr: goSortEmptyValue(),
          nbeVal: nbeBound,
          varType: tyVal,
        };
        return compileReturnLines(
          term.body,
          [...env, slot],
          state,
          localTypeNames,
          indent,
          shiftedExpected,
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
        state.symMap,
      );
      let rhsExpr = compileExpr(term.val, env, state, localTypeNames, term.ty, valGoTy);
      {
        const actualRhsTy = inferCoreValue(term.val, valEnv, typeEnv, state.globals, state.enumDefs);
        if (actualRhsTy) {
          rhsExpr = convertGoValueExpr(rhsExpr, actualRhsTy, tyVal, localTypeNames, state, env.length, 0, valGoTy);
        }
      }
      const nextSlot: CompileScopeSlot = {
        kind: "runtime",
        goExpr: varName,
        rootLocal: varName,
        nbeVal: makeNeutralVar(env.length, term.name, tyVal),
        varType: tyVal,
      };
      const restLines = compileReturnLines(
        term.body,
        [...env, nextSlot],
        state,
        localTypeNames,
        indent,
        shiftedExpected,
        retGoType,
      );
      const declLine =
        tyVal.tag === "VEnumType" && valGoTy !== "any" && valGoTy !== "struct{}" && valGoTy !== goSortTypeName()
          ? `${indent}var ${varName} ${valGoTy} = ${rhsExpr}`
          : `${indent}${varName} := ${rhsExpr}`;
      const out = [declLine];
      if (!state.usedLocals.has(varName)) {
        out.push(`${indent}_ = ${varName}`);
      }
      out.push(...restLines);
      return out;
    }

    case "If": {
      const condRaw = compileExpr(term.cond, env, state, localTypeNames, undefined, "bool");
      const condExpr = /^[A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?\{/.test(condRaw)
        ? `(${condRaw})`
        : condRaw;
      const coreJson = (t: CoreTerm): string =>
        JSON.stringify(t, (_k, v) => (typeof v === "bigint" ? `${v}n` : v));
      let thenExpected = expectedType;
      let elseExpected = expectedType;
      if (expectedType?.tag === "If" && coreJson(expectedType.cond) === coreJson(term.cond)) {
        thenExpected = expectedType.thenBranch;
        elseExpected = expectedType.elseBranch;
      }
      const thenEnv = refineGoSlotsForBranch(env, term.cond, "then", state, localTypeNames);
      const elseEnv = refineGoSlotsForBranch(env, term.cond, "else", state, localTypeNames);
      const thenLines = compileReturnLines(
        term.thenBranch,
        thenEnv,
        state,
        localTypeNames,
        `${indent}  `,
        thenExpected,
        retGoType,
      );
      const elseLines = compileReturnLines(
        term.elseBranch,
        elseEnv,
        state,
        localTypeNames,
        `${indent}  `,
        elseExpected,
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
        const bigMode = activeGoIntMode === "big";
        const scrutVar = makeFreshLocal("nScrut", state.usedScopeNames, state.reservedGlobals);
        const scrutExpr = compileExpr(
          term.scrutinee,
          env,
          state,
          localTypeNames,
          undefined,
          bigMode ? "*big.Int" : "uint64",
        );
        if (bigMode) state.needsBigMath = true;
        const zeroCase = term.cases.find((c) => c.variant === "Zero");
        const succCase = term.cases.find((c) => c.variant === "Succ");
        const lines: string[] = [`${indent}${scrutVar} := ${scrutExpr}`];
        if (zeroCase) {
          lines.push(
            bigMode
              ? `${indent}if _owlBigNorm_${state.fileSlug}(${scrutVar}).Sign() == 0 {`
              : `${indent}if ${scrutVar} == 0 {`,
          );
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
          const natTy: Value = { tag: "VPrimType", kind: "Nat" };
          const succSlot: CompileScopeSlot = {
            kind: "runtime",
            goExpr: predVar,
            rootLocal: predVar,
            nbeVal: makeNeutralVar(env.length, predBindRaw, natTy),
            varType: natTy,
          };
          const succLines = compileReturnLines(
            succCase.body,
            [...env, succSlot],
            state,
            localTypeNames,
            indent,
            shiftCoreTerm(expectedType, 1),
            retGoType,
          );
          lines.push(
            bigMode
              ? `${indent}${predVar} := _owlBigNatSub_${state.fileSlug}(${scrutVar}, big.NewInt(1))`
              : `${indent}${predVar} := ${scrutVar} - 1`,
          );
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
      let scrutEnumTy: Value | null = null;
      try {
        scrutEnumTy = inferCoreValue(term.scrutinee, valEnv, typeEnv, state.globals, state.enumDefs);
      } catch {
        scrutEnumTy = null;
      }
      const matchIsPropEnum =
        ed !== undefined &&
        (isPropEnumDefGo(ed) || (scrutEnumTy?.tag === "VEnumType" && Boolean(scrutEnumTy.isProp)));
      if (ed && matchIsPropEnum) {
        const firstCase = term.cases[0];
        if (!firstCase) {
          return [`${indent}panic("unreachable absurd Prop match")`];
        }
        const enumGlobals = ed.moduleGlobals ?? state.globals;
        const rawTypeArgs = term.typeArgs ?? [];
        const taVals = rawTypeArgs.map((a) => evalCore(valEnv, enumGlobals, a));
        const fEnv = taVals.slice(0, ed.params.length);
        const variantDef = ed.variants.find((vr) => vr.name === firstCase.variant);
        const propCaseSlots: CompileScopeSlot[] = [];
        for (let bi = 0; bi < firstCase.bindings.length; bi++) {
          const bName = firstCase.bindings[bi]!;
          const fDef = variantDef?.fields[bi];
          const fVal = fDef ? evalCore(fEnv, enumGlobals, fDef.ty) : ({ tag: "VProof" } as const);
          const nv = makeNeutralVar(env.length + bi, bName, fVal);
          fEnv.push(nv);
          propCaseSlots.push({
            kind: "erased",
            goExpr: goSortEmptyValue(),
            nbeVal: nv,
            varType: fVal,
          });
        }
        return compileReturnLines(
          firstCase.body,
          [...env, ...propCaseSlots],
          state,
          localTypeNames,
          indent,
          shiftCoreTerm(expectedType, propCaseSlots.length),
          retGoType,
        );
      }

      const enumGlobals = ed?.moduleGlobals ?? state.globals;
      const rawScrutExpr = compileExpr(term.scrutinee, env, state, localTypeNames);
      const sortIndices = getEnumSortParamIndices(ed, enumGlobals);
      const rawTypeArgs = term.typeArgs ?? [];
      const renderedTps = sortIndices
        .filter((idx) => idx < rawTypeArgs.length)
        .map((idx) =>
          renderCoreToGoType(
            rawTypeArgs[idx]!,
            valEnv,
            localTypeNames,
            state.emittedDecls,
            enumGlobals,
            state.enumDefs,
            state.symMap,
          ),
        );
      const tpClause = renderedTps.length > 0 ? `[${renderedTps.join(", ")}]` : "";
      const enumGoName = getEnumGoName(ed, term.enumName, term.enumId, state.symMap);
      const scrutNeedsIfaceWrap =
        term.scrutinee.tag === "EnumVal" ||
        (term.scrutinee.tag === "App" && flattenAppSpine(term.scrutinee).head.tag === "Lam");
      const scrutExpr = scrutNeedsIfaceWrap ? `${enumGoName}${tpClause}(${rawScrutExpr})` : rawScrutExpr;

      const switchVar = makeFreshLocal("sv", state.usedScopeNames, state.reservedGlobals);
      const compiledCases: Array<{ readonly variantGo: string; readonly lines: string[] }> = [];

      for (const c of term.cases) {
        const variantDef: GlobalEnumVariant | undefined = ed?.variants.find((vr) => vr.name === c.variant);
        const taVals = rawTypeArgs.map((a) => evalCore(valEnv, enumGlobals, a));
        const fEnv = ed ? taVals.slice(0, ed.params.length) : [];
        const caseSlots: CompileScopeSlot[] = [];
        const boundVars: Array<{
          readonly localName: string;
          readonly baseCall: string;
          readonly offset: bigint;
        }> = [];
        const fieldCls =
          ed && variantDef ? classifyEnumVariantFields(ed, variantDef, enumGlobals, state.enumDefs) : undefined;
        const variantFieldGoNames = variantDef
          ? allocGoVariantFieldNames(variantDef, fieldCls)
          : new Map<number, string>();

        if (variantDef) {
          for (let fi = 0; fi < variantDef.fields.length; fi++) {
            const f = variantDef.fields[fi]!;
            const cls = fieldCls?.[fi];
            const fVal = evalCore(fEnv, enumGlobals, f.ty);
            const isPropOrSort =
              Boolean(cls?.isTypeOrPropErased) ||
              f.isProp ||
              f.ty.tag === "Sort" ||
              isErasedValue(fVal, state.enumDefs, env.length + fi);

            if (!isPropOrSort && cls?.isPromotedImplicitData) {
              const bindName = c.bindings[fi] ?? f.name;
              const localVar = makeFreshLocal(bindName, state.usedScopeNames, state.reservedGlobals);
              const implFieldGo = variantFieldGoNames.get(fi) ?? `_owlImpl_${toGoExportedName(f.name)}`;
              const nv = makeNeutralVar(env.length + fi, bindName, fVal);
              const runtimeSlot: CompileScopeSlot = {
                kind: "runtime",
                goExpr: localVar,
                rootLocal: localVar,
                nbeVal: nv,
                varType: fVal,
              };
              caseSlots.push(runtimeSlot);
              boundVars.push({ localName: localVar, baseCall: `.${implFieldGo}`, offset: 0n });
              fEnv.push(nv);
              continue;
            }

            let implicitRecover: { readonly explicitFieldGo: string; readonly methodName: string; readonly offset: bigint } | null = null;
            if (f.implicit && !isPropOrSort) {
              for (let fj = fi + 1; fj < variantDef.fields.length; fj++) {
                const ef = variantDef.fields[fj]!;
                if (ef.implicit || ef.isProp || fieldCls?.[fj]?.isTypeOrPropErased) continue;
                const unwrapped = unwrapEnumTypeArgs(ef.ty, enumGlobals, state.enumDefs);
                if (!unwrapped) continue;
                const targetEd = resolveGoEnumDef(enumGlobals, state.enumDefs, unwrapped.enumName, unwrapped.enumId);
                if (!targetEd) continue;
                const rtArgs = getEnumRuntimeValueArgs(
                  targetEd,
                  enumGlobals,
                  state.enumDefs,
                  new Map(),
                  state.emittedDecls,
                  state.symMap,
                );
                const targetIdx = fj - fi - 1;
                const explicitFieldGo = variantFieldGoNames.get(fj) ?? toGoExportedName(ef.name);
                for (const rta of rtArgs) {
                  const pat = unwrapped.typeArgs[rta.pos];
                  if (!pat) continue;
                  if (pat.tag === "Var" && pat.index === targetIdx) {
                    implicitRecover = { explicitFieldGo, methodName: rta.methodName, offset: 0n };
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
                      implicitRecover = { explicitFieldGo, methodName: rta.methodName, offset: off };
                      break;
                    }
                  }
                }
                if (implicitRecover) break;
              }
            }
            if (isPropOrSort || (f.implicit && !implicitRecover)) {
              const nv = makeNeutralVar(env.length + fi, f.name, fVal);
              const erasedSlot: CompileScopeSlot = {
                kind: "erased",
                goExpr: goSortEmptyValue(),
                nbeVal: nv,
                varType: fVal,
              };
              caseSlots.push(erasedSlot);
              fEnv.push(nv);
            } else if (implicitRecover) {
              const bindName = c.bindings[fi] ?? f.name;
              const localVar = makeFreshLocal(bindName, state.usedScopeNames, state.reservedGlobals);
              const baseCall = `.${implicitRecover.explicitFieldGo}.${implicitRecover.methodName}()`;
              if (implicitRecover.offset > 0n) {
                if (activeGoIntMode === "big") state.needsBigMath = true;
                else state.needsNatSub = true;
              }
              const nv = makeNeutralVar(env.length + fi, bindName, fVal);
              const runtimeSlot: CompileScopeSlot = {
                kind: "runtime",
                goExpr: localVar,
                rootLocal: localVar,
                nbeVal: nv,
                varType: fVal,
              };
              caseSlots.push(runtimeSlot);
              boundVars.push({ localName: localVar, baseCall, offset: implicitRecover.offset });
              fEnv.push(nv);
            } else {
              const bindName = c.bindings[fi] ?? f.name;
              const localVar = makeFreshLocal(bindName, state.usedScopeNames, state.reservedGlobals);
              const fieldGoName = variantFieldGoNames.get(fi) ?? toGoExportedName(f.name);
              const nv = makeNeutralVar(env.length + fi, bindName, fVal);
              const runtimeSlot: CompileScopeSlot = {
                kind: "runtime",
                goExpr: localVar,
                rootLocal: localVar,
                nbeVal: nv,
                varType: fVal,
              };
              caseSlots.push(runtimeSlot);
              boundVars.push({ localName: localVar, baseCall: `.${fieldGoName}`, offset: 0n });
              fEnv.push(nv);
            }
          }
        } else {
          for (let bi = 0; bi < c.bindings.length; bi++) {
            const bName = c.bindings[bi]!;
            const unk: Value = { tag: "VSort", level: 1 };
            caseSlots.push({
              kind: "erased",
              goExpr: goSortEmptyValue(),
              nbeVal: makeNeutralVar(env.length + bi, bName, unk),
              varType: unk,
            });
          }
        }

        const cLines = compileReturnLines(
          c.body,
          [...env, ...caseSlots],
          state,
          localTypeNames,
          `${indent}  `,
          shiftCoreTerm(expectedType, caseSlots.length),
          retGoType,
        );
        const bindingsPrelude: string[] = [];
        for (const bv of boundVars) {
          if (state.usedLocals.has(bv.localName)) {
            if (bv.offset > 0n) {
              bindingsPrelude.push(
                activeGoIntMode === "big"
                  ? `${indent}  ${bv.localName} := _owlBigNatSub_${state.fileSlug}(${switchVar}${bv.baseCall}, big.NewInt(${bv.offset.toString()}))`
                  : `${indent}  ${bv.localName} := _owlNatSub_${state.fileSlug}(${switchVar}${bv.baseCall}, uint64(${bv.offset.toString()}))`,
              );
            } else {
              bindingsPrelude.push(`${indent}  ${bv.localName} := ${switchVar}${bv.baseCall}`);
            }
            state.usedLocals.add(switchVar);
          }
        }
        const variantGo = `${getVariantGoName(ed, term.enumName, term.enumId, c.variant, state.symMap)}${tpClause}`;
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
      return [`${indent}return ${retGoType === "struct{}" ? "struct{}{}" : goSortEmptyValue()}`];

    default: {
      if (retGoType === goSortTypeName()) {
        return [`${indent}return ${goSortEmptyValue()}`];
      }
      const expr = compileExpr(term, env, state, localTypeNames, expectedType, retGoType);
      const activeTypeParamSet = new Set(localTypeNames.values());
      const inf = inferCoreValue(term, valEnv, typeEnv, state.globals, state.enumDefs);
      const infGo = inf
        ? renderValueToGoType(
            inf,
            localTypeNames,
            state.emittedDecls,
            state.enumDefs,
            env.length,
            state.symMap,
            state.globals,
          )
        : retGoType;
      if (activeTypeParamSet.has(retGoType)) {
        if (infGo !== retGoType && infGo !== "any") {
          return [`${indent}return any(${expr}).(${retGoType})`];
        }
      } else if (infGo === "any" && retGoType !== "any") {
        return [`${indent}return any(${expr}).(${retGoType})`];
      }
      let expectedVal: Value | null = null;
      if (expectedType) {
        try {
          expectedVal = evalCore(valEnv, state.globals, expectedType);
        } catch {
          expectedVal = null;
        }
      }
      if (inf && expectedVal && inf !== expectedVal) {
        const converted = convertGoValueExpr(expr, inf, expectedVal, localTypeNames, state, env.length, 0, retGoType);
        if (converted !== expr) {
          return [`${indent}return ${converted}`];
        }
      }
      if (
        infGo !== retGoType &&
        retGoType !== "any" &&
        infGo !== "any" &&
        infGo !== "struct{}" &&
        infGo !== goSortTypeName() &&
        !retGoType.startsWith("func(") &&
        state.symMap.recordAliasNames.has(retGoType) &&
        state.symMap.recordAliasNames.has(infGo)
      ) {
        return [`${indent}return ${retGoType}(${expr})`];
      }
      return [`${indent}return ${expr}`];
    }
  }
}

function collectTermDependencies(
  term: CoreTerm | undefined,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  outEntries: Set<GlobalEntry>,
  visitedEntries: Set<GlobalEntry>,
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
      const entry = resolveGlobalTerm(globals, term);
      if (entry && entry.tag !== "Law") {
        outEntries.add(entry);
        if (!visitedEntries.has(entry)) {
          visitedEntries.add(entry);
          if (entry.tag === "Fn") {
            const fnG = entry.moduleGlobals ?? globals;
            for (const p of entry.params) {
              collectTermDependencies(p.ty, fnG, enumDefs, outEntries, visitedEntries);
            }
            collectTermDependencies(entry.retType, fnG, enumDefs, outEntries, visitedEntries);
            collectTermDependencies(entry.body, fnG, enumDefs, outEntries, visitedEntries);
          } else if (entry.tag === "TypeAlias") {
            const taG = entry.moduleGlobals ?? globals;
            collectTermDependencies(entry.fullTerm, taG, enumDefs, outEntries, visitedEntries);
          } else if (entry.tag === "Enum") {
            const edG = entry.moduleGlobals ?? globals;
            for (const p of entry.params) {
              collectTermDependencies(p.ty, edG, enumDefs, outEntries, visitedEntries);
            }
            for (const idx of entry.indices) {
              collectTermDependencies(idx.ty, edG, enumDefs, outEntries, visitedEntries);
            }
            for (const v of entry.variants) {
              for (const f of v.fields) {
                collectTermDependencies(f.ty, edG, enumDefs, outEntries, visitedEntries);
              }
              for (const ri of v.returnIndices ?? []) {
                collectTermDependencies(ri, edG, enumDefs, outEntries, visitedEntries);
              }
            }
          }
        }
      }
      return;
    }
    case "Pi":
      collectTermDependencies(term.domain, globals, enumDefs, outEntries, visitedEntries);
      collectTermDependencies(term.codomain, globals, enumDefs, outEntries, visitedEntries);
      return;
    case "Lam":
      collectTermDependencies(term.domain, globals, enumDefs, outEntries, visitedEntries);
      collectTermDependencies(term.body, globals, enumDefs, outEntries, visitedEntries);
      return;
    case "App":
      collectTermDependencies(term.fn, globals, enumDefs, outEntries, visitedEntries);
      collectTermDependencies(term.arg, globals, enumDefs, outEntries, visitedEntries);
      return;
    case "Let":
      collectTermDependencies(term.ty, globals, enumDefs, outEntries, visitedEntries);
      collectTermDependencies(term.val, globals, enumDefs, outEntries, visitedEntries);
      collectTermDependencies(term.body, globals, enumDefs, outEntries, visitedEntries);
      return;
    case "If":
      collectTermDependencies(term.cond, globals, enumDefs, outEntries, visitedEntries);
      collectTermDependencies(term.thenBranch, globals, enumDefs, outEntries, visitedEntries);
      collectTermDependencies(term.elseBranch, globals, enumDefs, outEntries, visitedEntries);
      return;
    case "RecordType":
      for (const f of term.fields) {
        collectTermDependencies(f.ty, globals, enumDefs, outEntries, visitedEntries);
      }
      return;
    case "RecordLit":
      for (const f of term.fields) {
        collectTermDependencies(f.val, globals, enumDefs, outEntries, visitedEntries);
      }
      return;
    case "Field":
      collectTermDependencies(term.target, globals, enumDefs, outEntries, visitedEntries);
      return;
    case "EnumType": {
      const ed = resolveGoEnumDef(globals, enumDefs, term.enumName, term.enumId);
      if (ed) {
        outEntries.add(ed);
        if (!visitedEntries.has(ed)) {
          visitedEntries.add(ed);
          const edG = ed.moduleGlobals ?? globals;
          for (const p of ed.params) collectTermDependencies(p.ty, edG, enumDefs, outEntries, visitedEntries);
          for (const idx of ed.indices) collectTermDependencies(idx.ty, edG, enumDefs, outEntries, visitedEntries);
          for (const v of ed.variants) {
            for (const f of v.fields) {
              collectTermDependencies(f.ty, edG, enumDefs, outEntries, visitedEntries);
            }
            for (const ri of v.returnIndices ?? []) {
              collectTermDependencies(ri, edG, enumDefs, outEntries, visitedEntries);
            }
          }
        }
      }
      for (const ta of term.typeArgs ?? []) {
        collectTermDependencies(ta, globals, enumDefs, outEntries, visitedEntries);
      }
      return;
    }
    case "EnumVal": {
      const ed = resolveGoEnumDef(globals, enumDefs, term.enumName, term.enumId);
      if (ed) outEntries.add(ed);
      for (const ta of term.typeArgs ?? []) {
        collectTermDependencies(ta, globals, enumDefs, outEntries, visitedEntries);
      }
      for (const f of term.fields) {
        collectTermDependencies(f.val, globals, enumDefs, outEntries, visitedEntries);
      }
      return;
    }
    case "Match": {
      const ed = resolveGoEnumDef(globals, enumDefs, term.enumName, term.enumId);
      if (ed) outEntries.add(ed);
      for (const ta of term.typeArgs ?? []) {
        collectTermDependencies(ta, globals, enumDefs, outEntries, visitedEntries);
      }
      collectTermDependencies(term.scrutinee, globals, enumDefs, outEntries, visitedEntries);
      for (const c of term.cases) {
        collectTermDependencies((c as CoreMatchCase).body, globals, enumDefs, outEntries, visitedEntries);
      }
      return;
    }
    case "Unary":
      collectTermDependencies(term.expr, globals, enumDefs, outEntries, visitedEntries);
      return;
    case "Bin":
      collectTermDependencies(term.left, globals, enumDefs, outEntries, visitedEntries);
      collectTermDependencies(term.right, globals, enumDefs, outEntries, visitedEntries);
      return;
    case "EqType":
      collectTermDependencies(term.ty, globals, enumDefs, outEntries, visitedEntries);
      collectTermDependencies(term.left, globals, enumDefs, outEntries, visitedEntries);
      collectTermDependencies(term.right, globals, enumDefs, outEntries, visitedEntries);
      return;
  }
}

interface CollectedDecls {
  readonly globals: Map<string, GlobalEntry>;
  readonly enumDefs: Map<string, GlobalEnumDef>;
  readonly emitEntries: GlobalEntry[];
  readonly localDeclaredEntries: ReadonlySet<GlobalEntry>;
  readonly allKnownEntries: Set<GlobalEntry>;
  readonly aliasHints: Map<GlobalEntry, string>;
  readonly laws: Array<{ readonly name: string; readonly signature: string }>;
}

function describeGlobalDeclGo(entry: GlobalEntry): string {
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

function isDeclErasedForGo(
  entry: GlobalEntry,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  if (entry.tag === "Law") return true;
  if (entry.tag === "Enum") return entry.sortLevel === 0;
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

function validateIntraModuleGoCollisions(
  collected: ReturnType<typeof collectMergedProgramDecls>,
  pkgName: string,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): void {
  type Claim = { readonly symbol: string; readonly label: string; readonly entry: GlobalEntry };
  const claims = new Map<string, Claim>();
  const register = (claim: Claim): void => {
    const prev = claims.get(claim.symbol);
    if (!prev) {
      claims.set(claim.symbol, claim);
      return;
    }
    if (prev.entry === claim.entry) return;
    const prevTag = prev.entry.tag;
    const curTag = claim.entry.tag;
    const fnWithFn = prevTag === "Fn" && curTag === "Fn";
    const fnWithEnum = (prevTag === "Fn" && curTag === "Enum") || (prevTag === "Enum" && curTag === "Fn");
    if (!fnWithFn && !fnWithEnum) return;
    throw new OwlError(
      "Codegen",
      `Go symbol collision in package '${pkgName}': Go identifier '${claim.symbol}' is generated by both '${prev.label}' and '${claim.label}'. Rename one of the declarations before casting to Go.`,
    );
  };
  const localEntries = collected.emitEntries.filter(
    (e) => collected.localDeclaredEntries.has(e) && !isDeclErasedForGo(e, collected.globals, enumDefs),
  );
  for (const entry of localEntries) {
    const base = toGoExportedName(entry.name);
    const label = describeGlobalDeclGo(entry);
    if (entry.tag === "Enum") {
      register({ symbol: base, label, entry });
      for (const v of entry.variants) {
        const vn = `${base}${toGoExportedName(v.name)}`;
        const vlabel = `enum ${entry.name} (variant ${v.name})`;
        register({ symbol: vn, label: vlabel, entry });
        register({ symbol: `New${vn}`, label: vlabel, entry });
      }
    } else {
      register({ symbol: base, label, entry });
      if (entry.tag === "Fn") {
        const fnG = entry.moduleGlobals ?? collected.globals;
        const hasProps = classifyFnParamsForGo(entry, fnG, enumDefs).propParamIndices.length > 0;
        if (hasProps) {
          register({ symbol: `Check${base}`, label, entry });
          register({ symbol: `Try${base}`, label, entry });
          register({ symbol: `${base}Proof`, label, entry });
        }
      }
    }
  }
}

export function collectLocalGoSymbolOrigins(
  checked: CheckedProgram,
): Array<{ readonly symbol: string; readonly label: string }> {
  const out: Array<{ readonly symbol: string; readonly label: string }> = [];
  const seen = new Set<string>();
  const add = (symbol: string, label: string): void => {
    const key = `${symbol}\u0000${label}`;
    if (seen.has(key)) return;
    seen.add(key);
    out.push({ symbol, label });
  };
  for (const name of checked.declOrder) {
    const entry = checked.globals.get(name);
    if (!entry || entry.tag === "Law") continue;
    if (isDeclErasedForGo(entry, checked.globals, checked.enumDefs)) continue;
    const base = toGoExportedName(entry.name);
    const label = describeGlobalDeclGo(entry);
    if (entry.tag === "Enum") {
      add(base, label);
      for (const v of entry.variants) {
        const vn = `${base}${toGoExportedName(v.name)}`;
        const vlabel = `enum ${entry.name} (variant ${v.name})`;
        add(vn, vlabel);
        add(`New${vn}`, vlabel);
      }
    } else {
      add(base, label);
      if (entry.tag === "Fn") {
        const fnG = entry.moduleGlobals ?? checked.globals;
        const hasProps = classifyFnParamsForGo(entry, fnG, checked.enumDefs).propParamIndices.length > 0;
        if (hasProps) {
          add(`Check${base}`, label);
          add(`Try${base}`, label);
          add(`${base}Proof`, label);
        }
      }
    }
  }
  return out;
}

function collectMergedProgramDecls(
  programs: ReadonlyArray<CheckedProgram>,
  externalSamePkgNames: ReadonlySet<string>,
): CollectedDecls {
  const mergedGlobals = new Map<string, GlobalEntry>();
  const mergedEnums = new Map<string, GlobalEnumDef>();
  const aliasHints = new Map<GlobalEntry, string>();
  const localDeclaredEntries = new Set<GlobalEntry>();
  const seenEntries = new Set<GlobalEntry>();
  const seenCanonKeys = new Set<string>();
  const emitEntries: GlobalEntry[] = [];
  const allKnownEntries = new Set<GlobalEntry>();
  const laws: Array<{ readonly name: string; readonly signature: string }> = [];

  for (const prog of programs) {
    for (const name of prog.declOrder) {
      const localEntry = prog.globals.get(name);
      if (localEntry && localEntry.tag !== "Law") {
        localDeclaredEntries.add(localEntry);
        mergedGlobals.set(name, localEntry);
        if (localEntry.tag === "Enum") {
          mergedEnums.set(localEntry.name, localEntry);
          if (localEntry.enumId) mergedEnums.set(localEntry.enumId, localEntry);
        }
      }
    }
  }

  for (const prog of programs) {
    for (const [k, v] of prog.enumDefs) {
      if (v.enumId && !mergedEnums.has(v.enumId)) {
        mergedEnums.set(v.enumId, v);
      }
      if (!mergedEnums.has(k)) {
        mergedEnums.set(k, v);
      }
    }
    for (const [k, v] of prog.globals) {
      if (!mergedGlobals.has(k)) {
        mergedGlobals.set(k, v);
      }
      if (!mergedGlobals.has(v.name)) {
        mergedGlobals.set(v.name, v);
      }
      if (!localDeclaredEntries.has(v) && !k.includes("::") && k !== v.name && !aliasHints.has(v)) {
        aliasHints.set(v, k);
      }
    }

    const reachable = new Set<GlobalEntry>();
    const visitedEntries = new Set<GlobalEntry>();
    const localInProg: GlobalEntry[] = [];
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
      localInProg.push(entry);
      reachable.add(entry);
      visitedEntries.add(entry);
      if (entry.tag === "TypeAlias") {
        const taG = entry.moduleGlobals ?? prog.globals;
        collectTermDependencies(entry.fullTerm, taG, prog.enumDefs, reachable, visitedEntries);
      } else if (entry.tag === "Enum") {
        const edG = entry.moduleGlobals ?? prog.globals;
        for (const p of entry.params) {
          collectTermDependencies(p.ty, edG, prog.enumDefs, reachable, visitedEntries);
        }
        for (const idx of entry.indices) {
          collectTermDependencies(idx.ty, edG, prog.enumDefs, reachable, visitedEntries);
        }
        for (const v of entry.variants) {
          for (const f of v.fields) {
            collectTermDependencies(f.ty, edG, prog.enumDefs, reachable, visitedEntries);
          }
          for (const ri of v.returnIndices ?? []) {
            collectTermDependencies(ri, edG, prog.enumDefs, reachable, visitedEntries);
          }
        }
      } else if (entry.tag === "Fn") {
        const fnG = entry.moduleGlobals ?? prog.globals;
        for (const p of entry.params) {
          collectTermDependencies(p.ty, fnG, prog.enumDefs, reachable, visitedEntries);
        }
        collectTermDependencies(entry.retType, fnG, prog.enumDefs, reachable, visitedEntries);
        collectTermDependencies(entry.body, fnG, prog.enumDefs, reachable, visitedEntries);
      }
    }

    const localSetInProg = new Set<GlobalEntry>(localInProg);
    const orderedCandidates: GlobalEntry[] = [];
    for (const r of reachable) {
      if (!localSetInProg.has(r)) {
        orderedCandidates.push(r);
      }
    }
    orderedCandidates.push(...localInProg);

    for (const entry of orderedCandidates) {
      if (entry.tag === "Law") continue;
      const baseName = entry.name;
      if (baseName === "Nat" || baseName === "Int" || baseName === "Bool" || baseName === "String" || baseName === "Unit") {
        continue;
      }
      allKnownEntries.add(entry);
      const canonKey = entryCanonicalKey(entry);
      const hasCanonicalId = canonKey !== entry.name && canonKey.includes("::");
      const isExternallyProvided =
        !localDeclaredEntries.has(entry) &&
        (hasCanonicalId ? externalSamePkgNames.has(canonKey) : externalSamePkgNames.has(entry.name));
      if (isExternallyProvided || seenEntries.has(entry) || seenCanonKeys.has(canonKey)) {
        continue;
      }
      seenEntries.add(entry);
      seenCanonKeys.add(canonKey);
      emitEntries.push(entry);
    }
  }

  return { globals: mergedGlobals, enumDefs: mergedEnums, emitEntries, localDeclaredEntries, allKnownEntries, aliasHints, laws };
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
  reservedGlobals: Set<string>,
  sharedFlags: SharedGoFlags,
  fileSlug: string,
  symMap: GoSymbolMap,
): string[] {
  const goName = getDeclGoName(entry, symMap);
  const lines: string[] = [];

  const typeParamNames: string[] = [];
  const localTypeNames = new Map<number, string>();
  const env: Value[] = [];
  let bodyCore = entry.fullTerm;
  let idx = 0;
  while (bodyCore && bodyCore.tag === "Lam") {
    const domVal = bodyCore.domain.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(env, globals, bodyCore.domain);
    if (bodyCore.domain.tag === "Sort" || domVal.tag === "VSort") {
      const tp = makeFreshTypeParamName(bodyCore.name, typeParamNames, reservedGlobals);
      typeParamNames.push(tp);
      localTypeNames.set(idx, tp);
      env.push(makeNeutralVar(idx, tp, { tag: "VSort", level: 1 }));
    } else {
      env.push(makeNeutralVar(idx, bodyCore.name, domVal));
    }
    bodyCore = bodyCore.body;
    idx += 1;
  }

  const tpClause = typeParamNames.length > 0 ? `[${typeParamNames.map((t) => `${t} any`).join(", ")}]` : "";
  const val = bodyCore ? evalCore(env, globals, bodyCore) : entry.value;
  if (typeParamNames.length > 0 && val.tag !== "VRecordType") {
    return lines;
  }

  // If the RHS is a direct alias (or generic application) of another TypeAlias, emit a Go type alias `=`
  // so Owl's definitional equality (`type B = A`) is preserved in Go!
  const isDirectTypeAliasTarget = (() => {
    if (!bodyCore) return false;
    if (bodyCore.tag === "Global") {
      const target = resolveGlobalTerm(globals, bodyCore);
      return target?.tag === "TypeAlias" && target !== entry && isKnownAliasEntry(target, emittedDecls, symMap);
    }
    if (bodyCore.tag === "App") {
      const { head } = flattenAppSpine(bodyCore);
      if (head.tag === "Global") {
        const target = resolveGlobalTerm(globals, head);
        return target?.tag === "TypeAlias" && target !== entry && isKnownAliasEntry(target, emittedDecls, symMap);
      }
    }
    return false;
  })();

  if (isDirectTypeAliasTarget && bodyCore && val.tag !== "VSort") {
    const targetGo = renderCoreToGoType(bodyCore, env, localTypeNames, emittedDecls, globals, enumDefs, symMap);
    if (typeParamNames.length === 0) {
      lines.push(`type ${goName}${tpClause} = ${targetGo}`);
      return lines;
    }
    if (val.tag !== "VRecordType") {
      lines.push(`type ${goName}${tpClause} ${targetGo}`);
      return lines;
    }
  }

  if (val.tag === "VRecordType") {
    const structFields: Array<{ readonly origName: string; readonly goField: string; readonly goTy: string; readonly isProp: boolean; readonly tyCore: CoreTerm }> = [];
    const fEnv = [...val.env];
    let hadErasedTypeField = false;
    const seenGoFields = new Map<string, string>();
    for (let i = 0; i < val.fields.length; i++) {
      const f = val.fields[i]!;
      const fVal = evalCore(fEnv, val.globals, f.ty);
      const isPropField = Boolean(
        f.isProp ||
          fVal.tag === "VEqType" ||
          fVal.tag === "VProof" ||
          (fVal.tag === "VEnumType" &&
            (fVal.isProp || isPropEnumDefGo(resolveGoEnumDef(val.globals, enumDefs, fVal.enumName, fVal.enumId)))),
      );
      if (!f.isProp && f.ty.tag !== "Sort" && !isErasedValue(fVal, enumDefs, fEnv.length)) {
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
          goTy: renderCoreToGoType(f.ty, fEnv, localTypeNames, emittedDecls, val.globals, enumDefs, symMap),
          isProp: false,
          tyCore: f.ty,
        });
      } else if (!isPropField) {
        hadErasedTypeField = true;
      }
      fEnv.push(makeNeutralVar(fEnv.length, f.name, fVal));
    }

    const tpUse = typeParamNames.length > 0 ? `[${typeParamNames.join(", ")}]` : "";
    lines.push(`type ${goName}${tpClause} struct {`);
    for (const sf of structFields) {
      lines.push(`\t${sf.goField} ${sf.goTy} \`json:${JSON.stringify(sf.origName)}\``);
    }
    lines.push("}");
    if (hadErasedTypeField) {
      lines.push(`func (${goName}${tpUse}) _owlHasErasedType() {}`);
    }

    // Emit Check<TypeName> helper only for closed (0-parameter) 1-field refinement types `{ v: T | P(v) }`
    const checkHelperName = `Check${goName}`;
    if (
      idx === 0 &&
      !reservedGlobals.has(checkHelperName) &&
      val.fields.length === 2 &&
      structFields.length === 1 &&
      val.fields[1]!.isProp
    ) {
      const dataField = val.fields[0]!;
      const propField = val.fields[1]!;
      const dataGoTy = structFields[0]!.goTy;
      const dataValTy = evalCore(val.env, val.globals, dataField.ty);
      const refScopeNames = new Set<string>();
      const localArg = makeFreshLocal(dataField.name, refScopeNames, reservedGlobals);
      const predSlots: CompileScopeSlot[] = [
        {
          kind: "runtime",
          goExpr: localArg,
          rootLocal: localArg,
          nbeVal: makeNeutralVar(0, dataField.name, dataValTy),
          varType: dataValTy,
        },
      ];
      const refState: EmitState = {
        ...makeEmptyFlags(),
        fileSlug,
        globals: val.globals,
        enumDefs,
        emittedDecls,
        symMap,
        reservedGlobals,
        usedScopeNames: refScopeNames,
        usedLocals: new Set(),
      };
      let predExpr = lowerPropTermToGoBool(propField.ty, predSlots, refState, new Map());
      if (valueContainsFuncGo(dataValTy, val.globals, enumDefs) && mentionsVarIndexGo(propField.ty, 0)) {
        predExpr = "false";
      }
      if (predExpr) {
        const nestedChecks: string[] = [];
        if (dataValTy.tag === "VRecordType") {
          collectRecordInvariantChecksGo(localArg, localArg, dataValTy, [], refState, new Map(), nestedChecks);
        } else if (dataValTy.tag === "VEnumType") {
          collectEnumChecksGo(localArg, dataValTy, [], refState, new Map(), nestedChecks);
        }
        const allChecks = [...nestedChecks, predExpr];
        if (
          activeGoIntMode === "big" &&
          dataValTy.tag === "VPrimType" &&
          dataValTy.kind === "Nat"
        ) {
          refState.needsBigMath = true;
          allChecks.unshift(`_owlBigValidNat_${fileSlug}(${localArg})`);
        }
        const storedArg =
          activeGoIntMode === "big" &&
          dataValTy.tag === "VPrimType" &&
          (dataValTy.kind === "Nat" || dataValTy.kind === "Int")
            ? `_owlBigClone_${fileSlug}(${localArg})`
            : localArg;
        reservedGlobals.add(checkHelperName);
        mergeFlags(sharedFlags, refState);
        lines.push("");
        lines.push(`func ${checkHelperName}(${localArg} ${dataGoTy}) (${goName}, bool) {`);
        lines.push(`\tif !(${allChecks.join(" && ")}) {`);
        lines.push(`\t\treturn ${goName}{}, false`);
        lines.push("\t}");
        lines.push(`\treturn ${goName}{${structFields[0]!.goField}: ${storedArg}}, true`);
        lines.push("}");
      }
    }
  } else if (val.tag !== "VSort") {
    const targetGo = bodyCore
      ? renderCoreToGoType(bodyCore, env, localTypeNames, emittedDecls, globals, enumDefs, symMap)
      : renderValueToGoType(val, localTypeNames, emittedDecls, enumDefs, env.length, symMap, globals);
    if (typeParamNames.length === 0) {
      lines.push(`type ${goName}${tpClause} = ${targetGo}`);
    } else {
      lines.push(`type ${goName}${tpClause} ${targetGo}`);
    }
  }

  return lines;
}

function makeFreshTypeParamName(
  raw: string,
  existing: ReadonlyArray<string>,
  forbidden?: ReadonlySet<string>,
): string {
  const base = toGoExportedName(raw);
  let candidate = base;
  let i = 0;
  while (existing.includes(candidate) || Boolean(forbidden?.has(candidate))) {
    i += 1;
    candidate = `${base}${i}`;
  }
  return candidate;
}

function mentionsAnyErasedSlotGo(term: CoreTerm, slots: ReadonlyArray<CompileScopeSlot>): boolean {
  for (let sIdx = 0; sIdx < slots.length; sIdx++) {
    if (slots[sIdx]!.kind === "erased") {
      const varIdx = slots.length - 1 - sIdx;
      if (mentionsVarIndexGo(term, varIdx)) {
        return true;
      }
    }
  }
  return false;
}

function computeVariantFallbackIdxFields(
  ed: GlobalEnumDef,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  emittedDecls: ReadonlySet<string>,
): Map<string, Map<number, string>> {
  const out = new Map<string, Map<number, string>>();
  if (isPropEnumDefGo(ed)) return out;
  const runtimeArgs = getEnumRuntimeValueArgs(ed, globals, enumDefs, new Map(), emittedDecls);
  if (runtimeArgs.length === 0) return out;

  const enumEnv: Value[] = [];
  for (let i = 0; i < ed.params.length; i++) {
    const p = ed.params[i]!;
    const pTy = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(enumEnv, globals, p.ty);
    enumEnv.push(makeNeutralVar(i, p.name, pTy));
  }

  for (const v of ed.variants) {
    const fieldCls = classifyEnumVariantFields(ed, v, globals, enumDefs);
    const uniformValParams = classifyEnumUniformValueParams(ed, v, globals, enumDefs);
    const promotedUniform = uniformValParams.filter((u) => !u.isRecoverableFromFields);
    const promotedUniformMap = new Map(promotedUniform.map((u) => [u.paramIdx, u]));
    const recoverableUniformSet = new Set(uniformValParams.filter((u) => u.isRecoverableFromFields).map((u) => u.paramIdx));
    const curEnv = [...enumEnv];
    const slots: CompileScopeSlot[] = [];
    for (let pi = 0; pi < ed.params.length; pi++) {
      const p = ed.params[pi]!;
      const pv = enumEnv[pi]!;
      const pvTy = pv.tag === "VNeutral" ? pv.ty : null;
      const isSort = p.ty.tag === "Sort" || pvTy?.tag === "VSort";
      const promoted = promotedUniformMap.get(pi);
      slots.push({
        kind: isSort ? "typeParam" : promoted ? "runtime" : "erased",
        goExpr: isSort ? "typeParam" : promoted ? "field" : goSortEmptyValue(),
        nbeVal: pv,
        varType: pvTy ?? { tag: "VSort", level: 1 },
      });
    }
    for (let fi = 0; fi < v.fields.length; fi++) {
      const f = v.fields[fi]!;
      const cls = fieldCls[fi]!;
      const fVal = evalCore(curEnv, globals, f.ty);
      const nv = makeNeutralVar(curEnv.length, f.name, fVal);
      curEnv.push(nv);
      slots.push({
        kind: cls.isRuntimeParam || cls.isRecoverableImplicitData ? "runtime" : "erased",
        goExpr: cls.isRuntimeParam || cls.isRecoverableImplicitData ? "field" : goSortEmptyValue(),
        nbeVal: nv,
        varType: fVal,
      });
    }

    const vMap = new Map<number, string>();
    for (let rIdx = 0; rIdx < runtimeArgs.length; rIdx++) {
      const ra = runtimeArgs[rIdx]!;
      if (ra.pos < ed.params.length && (promotedUniformMap.has(ra.pos) || recoverableUniformSet.has(ra.pos))) {
        continue;
      }
      const idxTerm = ra.pos >= ed.params.length ? v.returnIndices?.[ra.pos - ed.params.length] : undefined;
      if (!idxTerm || mentionsAnyErasedSlotGo(idxTerm, slots)) {
        vMap.set(ra.pos, `_owlIdx${rIdx}`);
      }
    }
    if (vMap.size > 0) {
      out.set(`${ed.enumId ?? ed.name}::${v.name}`, vMap);
    }
  }
  return out;
}

function emitEnumGo(
  ed: GlobalEnumDef,
  emittedDecls: ReadonlySet<string>,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
  fileSlug: string,
  reservedGlobals: ReadonlySet<string>,
  sharedFlags: SharedGoFlags,
  symMap: GoSymbolMap,
): string[] {
  if (isPropEnumDefGo(ed)) {
    return [];
  }
  const goName = getEnumGoName(ed, ed.name, ed.enumId, symMap);
  const markerMethod = `is${goName}`;
  const enumEnv: Value[] = [];
  const enumTypes: Value[] = [];
  const localTypeNames = new Map<number, string>();
  const typeParamNames: string[] = [];

  for (let i = 0; i < ed.params.length; i++) {
    const p = ed.params[i]!;
    const pTy = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(enumEnv, globals, p.ty);
    if (p.ty.tag === "Sort" || pTy.tag === "VSort") {
      const tp = makeFreshTypeParamName(p.name, typeParamNames, reservedGlobals);
      typeParamNames.push(tp);
      localTypeNames.set(i, tp);
      enumEnv.push(makeNeutralVar(i, tp, pTy));
      enumTypes.push(pTy);
    } else {
      enumEnv.push(makeNeutralVar(i, p.name, pTy));
      enumTypes.push(pTy);
    }
  }

  const tpDecl = typeParamNames.length > 0 ? `[${typeParamNames.map((t) => `${t} any`).join(", ")}]` : "";
  const tpUse = typeParamNames.length > 0 ? `[${typeParamNames.join(", ")}]` : "";
  const markerParams = typeParamNames.join(", ");
  const runtimeArgs = getEnumRuntimeValueArgs(ed, globals, enumDefs, localTypeNames, emittedDecls, symMap);
  const enumHasProofVariants = ed.variants.some((vv) =>
    classifyEnumVariantFields(ed, vv, globals, enumDefs).some((c) => c.isProp),
  );

  const lines: string[] = [
    `type ${goName}${tpDecl} interface {`,
    `\t${markerMethod}(${markerParams})`,
    ...runtimeArgs.map((ra) => `\t${ra.methodName}() ${ra.goTy}`),
  ];
  lines.push("}");

  for (const v of ed.variants) {
    const vGoName = getVariantGoName(ed, ed.name, ed.enumId, v.name, symMap);
    const vKey = `${ed.enumId ?? ed.name}::${v.name}`;
    const fallbackIdxFields = symMap.variantFallbackIdxFields.get(vKey);
    const fieldCls = classifyEnumVariantFields(ed, v, globals, enumDefs);
    const variantFieldGoNames = allocGoVariantFieldNames(v, fieldCls);
    const uniformValParams = classifyEnumUniformValueParams(ed, v, globals, enumDefs);
    const promotedUniformByParamIdx = new Map(
      uniformValParams.filter((u) => !u.isRecoverableFromFields).map((u) => [u.paramIdx, u]),
    );
    const promotedUniformFieldNames = (() => {
      const used = new Set<string>([
        ...variantFieldGoNames.values(),
        ...(fallbackIdxFields ? [...fallbackIdxFields.values()] : []),
      ]);
      const map = new Map<number, string>();
      for (let pi = 0; pi < ed.params.length; pi++) {
        const u = promotedUniformByParamIdx.get(pi);
        if (!u) continue;
        const base = `_owlImpl_${toGoExportedName(u.name)}`;
        let cand = base;
        let idx = 1;
        while (used.has(cand) || GO_KEYWORDS.has(cand)) {
          cand = `${base}_${idx}`;
          idx += 1;
        }
        used.add(cand);
        map.set(pi, cand);
      }
      return map;
    })();
    const recoverableUniformSources = new Map<
      number,
      { readonly fieldIdx: number; readonly methodName: string; readonly offset: bigint }
    >();
    for (const u of uniformValParams) {
      if (!u.isRecoverableFromFields) continue;
      for (let fj = 0; fj < v.fields.length; fj++) {
        const ef = v.fields[fj]!;
        if (ef.implicit || fieldCls[fj]!.isTypeOrPropErased) continue;
        const unwrapped = unwrapEnumTypeArgs(ef.ty, globals, enumDefs);
        if (!unwrapped) continue;
        const targetEd = resolveGoEnumDef(globals, enumDefs, unwrapped.enumName, unwrapped.enumId);
        if (!targetEd) continue;
        const rtArgs = getEnumRuntimeValueArgs(targetEd, globals, enumDefs, localTypeNames, emittedDecls, symMap);
        const targetIdx = ed.params.length + fj - 1 - u.paramIdx;
        for (const rta of rtArgs) {
          const pat = unwrapped.typeArgs[rta.pos];
          if (!pat) continue;
          if (pat.tag === "Var" && pat.index === targetIdx) {
            recoverableUniformSources.set(u.paramIdx, { fieldIdx: fj, methodName: rta.methodName, offset: 0n });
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
              recoverableUniformSources.set(u.paramIdx, { fieldIdx: fj, methodName: rta.methodName, offset: off });
              break;
            }
          }
        }
        if (recoverableUniformSources.has(u.paramIdx)) break;
      }
    }
    const uniformParamPreludes: Array<{
      readonly varName: string;
      readonly expr: string;
      readonly ctorExpr: string;
      readonly paramIdx: number;
    }> = [];
    const promotedUniformGoFields = new Map<number, { readonly goField: string; readonly goParam: string }>();
    const curEnv = [...enumEnv];
    const runtimeFields: Array<{
      readonly origName: string;
      readonly goField: string;
      readonly goParam: string;
      readonly goTy: string;
      readonly valTy: Value;
      readonly isImplicitStructField: boolean;
      readonly proofField: string;
      readonly fieldIdx?: number;
    }> = [];
    const fieldValTys: Value[] = [];
    const variantPropFields: Array<{ readonly slotIdx: number; readonly ty: CoreTerm }> = [];
    const usedFieldParams = new Set<string>();
    const vFieldSlots: CompileScopeSlot[] = [];
    const ctorParamSlots: CompileScopeSlot[] = [];

    for (let pi = 0; pi < ed.params.length; pi++) {
      const pv = enumEnv[pi]!;
      const pTy = enumTypes[pi]!;
      if (localTypeNames.has(pi)) {
        const s: CompileScopeSlot = { kind: "typeParam", goExpr: localTypeNames.get(pi)!, nbeVal: pv, varType: pTy };
        vFieldSlots.push(s);
        ctorParamSlots.push(s);
      } else if (recoverableUniformSources.has(pi)) {
        const s: CompileScopeSlot = { kind: "erased", goExpr: goSortEmptyValue(), nbeVal: pv, varType: pTy };
        vFieldSlots.push(s);
        ctorParamSlots.push(s);
      } else if (promotedUniformByParamIdx.has(pi)) {
        const u = promotedUniformByParamIdx.get(pi)!;
        const goTy = renderCoreToGoType(
          u.ty,
          enumEnv.slice(0, pi),
          localTypeNames,
          emittedDecls,
          globals,
          enumDefs,
          symMap,
        );
        const goField = promotedUniformFieldNames.get(pi) ?? `_owlImpl_${toGoExportedName(u.name)}`;
        const goParam = makeFreshLocal(u.name, usedFieldParams, reservedGlobals);
        runtimeFields.push({
          origName: u.name,
          goField,
          goParam,
          goTy,
          valTy: u.domVal,
          isImplicitStructField: true,
          proofField: `_arg${runtimeFields.length}`,
        });
        promotedUniformGoFields.set(pi, { goField, goParam });
        vFieldSlots.push({ kind: "runtime", goExpr: `c.${goField}`, rootLocal: "c", nbeVal: pv, varType: pTy });
        ctorParamSlots.push({ kind: "runtime", goExpr: goParam, rootLocal: goParam, nbeVal: pv, varType: pTy });
      } else {
        const s: CompileScopeSlot = { kind: "erased", goExpr: goSortEmptyValue(), nbeVal: pv, varType: pTy };
        vFieldSlots.push(s);
        ctorParamSlots.push(s);
      }
    }

    for (let fi = 0; fi < v.fields.length; fi++) {
      const f = v.fields[fi]!;
      const cls = fieldCls[fi]!;
      const fVal = evalCore(curEnv, globals, f.ty);
      fieldValTys.push(fVal);
      if (cls.isProp) {
        variantPropFields.push({ slotIdx: ed.params.length + fi, ty: f.ty });
      }
      if (cls.isRuntimeParam) {
        const goTy = renderCoreToGoType(f.ty, curEnv, localTypeNames, emittedDecls, globals, enumDefs, symMap);
        const goField = variantFieldGoNames.get(fi) ?? toGoExportedName(f.name);
        const goParam = makeFreshLocal(f.name, usedFieldParams, reservedGlobals);
        runtimeFields.push({
          origName: f.name,
          goField,
          goParam,
          goTy,
          valTy: fVal,
          isImplicitStructField: cls.isPromotedImplicitData,
          proofField: `_arg${runtimeFields.length}`,
          fieldIdx: fi,
        });
        const nv = makeNeutralVar(curEnv.length, f.name, fVal);
        curEnv.push(nv);
        vFieldSlots.push({ kind: "runtime", goExpr: `c.${goField}`, rootLocal: "c", nbeVal: nv, varType: fVal });
        ctorParamSlots.push({ kind: "runtime", goExpr: goParam, rootLocal: goParam, nbeVal: nv, varType: fVal });
      } else {
        const nv = makeNeutralVar(curEnv.length, f.name, fVal);
        curEnv.push(nv);
        vFieldSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: fVal });
        ctorParamSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: fVal });
      }
    }

    for (const [pi, src] of recoverableUniformSources) {
      const u = uniformValParams.find((uu) => uu.paramIdx === pi);
      if (!u) continue;
      const goField = variantFieldGoNames.get(src.fieldIdx) ?? toGoExportedName(v.fields[src.fieldIdx]!.name);
      const sourceRf = runtimeFields.find((rf) => rf.fieldIdx === src.fieldIdx);
      const ctorBase = sourceRf ? sourceRf.goParam : `c.${goField}`;
      const vName = makeFreshLocal(u.name, new Set(usedFieldParams), reservedGlobals);
      let expr = `c.${goField}.${src.methodName}()`;
      let ctorExpr = `${ctorBase}.${src.methodName}()`;
      if (src.offset > 0n) {
        if (activeGoIntMode === "big") {
          sharedFlags.needsBigMath = true;
          expr = `_owlBigNatSub_${fileSlug}(${expr}, big.NewInt(${src.offset}))`;
          ctorExpr = `_owlBigNatSub_${fileSlug}(${ctorExpr}, big.NewInt(${src.offset}))`;
        } else {
          sharedFlags.needsNatSub = true;
          expr = `_owlNatSub_${fileSlug}(${expr}, uint64(${src.offset}))`;
          ctorExpr = `_owlNatSub_${fileSlug}(${ctorExpr}, uint64(${src.offset}))`;
        }
      }
      uniformParamPreludes.push({ varName: vName, expr, ctorExpr, paramIdx: pi });
      const prevV = vFieldSlots[pi]!;
      const prevC = ctorParamSlots[pi]!;
      vFieldSlots[pi] = { kind: "runtime", goExpr: vName, rootLocal: vName, nbeVal: prevV.nbeVal, varType: prevV.varType };
      ctorParamSlots[pi] = { kind: "runtime", goExpr: vName, rootLocal: vName, nbeVal: prevC.nbeVal, varType: prevC.varType };
    }
    const implicitFieldPreludes: Array<{ readonly varName: string; readonly expr: string; readonly ctorExpr: string; readonly fieldIdx: number }> = [];
    const argSlotsCopy = [...vFieldSlots];
    const ctorSlotsCopy = [...ctorParamSlots];
    for (let fi = 0; fi < v.fields.length; fi++) {
      const f = v.fields[fi]!;
      const cls = fieldCls[fi]!;
      const slotIdx = ed.params.length + fi;
      if (!cls.isRecoverableImplicitData) continue;
      for (let fj = fi + 1; fj < v.fields.length; fj++) {
        const ef = v.fields[fj]!;
        if (ef.implicit || fieldCls[fj]!.isTypeOrPropErased) continue;
        const unwrapped = unwrapEnumTypeArgs(ef.ty, globals, enumDefs);
        if (!unwrapped) continue;
        const targetEd = resolveGoEnumDef(globals, enumDefs, unwrapped.enumName, unwrapped.enumId);
        if (!targetEd) continue;
        const rtArgs = getEnumRuntimeValueArgs(targetEd, globals, enumDefs, localTypeNames, emittedDecls, symMap);
        const targetIdx = fj - fi - 1;
        const explicitRf = runtimeFields.find((rf) => !rf.isImplicitStructField && rf.origName === ef.name);
        for (const rta of rtArgs) {
          const pat = unwrapped.typeArgs[rta.pos];
          if (!pat) continue;
          const goField = variantFieldGoNames.get(fj) ?? toGoExportedName(ef.name);
          const ctorBase = explicitRf ? explicitRf.goParam : `c.${goField}`;
          if (pat.tag === "Var" && pat.index === targetIdx) {
            const vName = makeFreshLocal(f.name, new Set(usedFieldParams), reservedGlobals);
            implicitFieldPreludes.push({
              varName: vName,
              expr: `c.${goField}.${rta.methodName}()`,
              ctorExpr: `${ctorBase}.${rta.methodName}()`,
              fieldIdx: slotIdx,
            });
            argSlotsCopy[slotIdx] = {
              kind: "runtime",
              goExpr: vName,
              rootLocal: vName,
              nbeVal: argSlotsCopy[slotIdx]!.nbeVal,
              varType: argSlotsCopy[slotIdx]!.varType,
            };
            ctorSlotsCopy[slotIdx] = {
              kind: "runtime",
              goExpr: vName,
              rootLocal: vName,
              nbeVal: ctorSlotsCopy[slotIdx]!.nbeVal,
              varType: ctorSlotsCopy[slotIdx]!.varType,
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
              const bigMode = activeGoIntMode === "big";
              if (bigMode) sharedFlags.needsBigMath = true;
              else sharedFlags.needsNatSub = true;
              const vName = makeFreshLocal(f.name, new Set(usedFieldParams), reservedGlobals);
              implicitFieldPreludes.push({
                varName: vName,
                expr: bigMode
                  ? `_owlBigNatSub_${fileSlug}(c.${goField}.${rta.methodName}(), big.NewInt(${off}))`
                  : `_owlNatSub_${fileSlug}(c.${goField}.${rta.methodName}(), uint64(${off}))`,
                ctorExpr: bigMode
                  ? `_owlBigNatSub_${fileSlug}(${ctorBase}.${rta.methodName}(), big.NewInt(${off}))`
                  : `_owlNatSub_${fileSlug}(${ctorBase}.${rta.methodName}(), uint64(${off}))`,
                fieldIdx: slotIdx,
              });
              argSlotsCopy[slotIdx] = {
                kind: "runtime",
                goExpr: vName,
                rootLocal: vName,
                nbeVal: argSlotsCopy[slotIdx]!.nbeVal,
                varType: argSlotsCopy[slotIdx]!.varType,
              };
              ctorSlotsCopy[slotIdx] = {
                kind: "runtime",
                goExpr: vName,
                rootLocal: vName,
                nbeVal: ctorSlotsCopy[slotIdx]!.nbeVal,
                varType: ctorSlotsCopy[slotIdx]!.varType,
              };
              break;
            }
          }
        }
        if (argSlotsCopy[slotIdx]!.kind === "runtime") break;
      }
    }

    const extraStructLines: string[] = [];
    if (fallbackIdxFields) {
      for (const ra of runtimeArgs) {
        const fbField = fallbackIdxFields.get(ra.pos);
        if (fbField) {
          extraStructLines.push(`\t${fbField} ${ra.goTy}`);
        }
      }
    }

    const ctorCheckState: EmitState = {
      ...makeEmptyFlags(),
      fileSlug,
      globals,
      enumDefs,
      emittedDecls,
      symMap,
      reservedGlobals,
      usedScopeNames: new Set(usedFieldParams),
      usedLocals: new Set(),
    };
    const ctorRuntimeChecks: string[] = [];
    for (const rf of runtimeFields) {
      if (rf.fieldIdx === undefined) continue;
      const fi = rf.fieldIdx;
      const cls = fieldCls[fi]!;
      if (cls.isTypeOrPropErased || cls.isProp) continue;
      const fVal = fieldValTys[fi]!;
      const baseSlots = ctorSlotsCopy.slice(0, ed.params.length + fi);
      if (fVal.tag === "VNeutral") {
        collectDependentIfChecksGo(v.fields[fi]!.ty, baseSlots, rf.goParam, ctorCheckState, localTypeNames, ctorRuntimeChecks);
      }
      if (fVal.tag === "VEnumType") {
        collectEnumChecksGo(rf.goParam, fVal, baseSlots, ctorCheckState, localTypeNames, ctorRuntimeChecks);
      } else if (fVal.tag === "VRecordType") {
        collectRecordInvariantChecksGo(
          rf.goParam,
          rf.goParam,
          fVal,
          baseSlots,
          ctorCheckState,
          localTypeNames,
          ctorRuntimeChecks,
        );
      }
    }
    mergeFlags(sharedFlags, ctorCheckState);
    const ctorCheckPrelude = [
      ...uniformParamPreludes.map((up) => ({ varName: up.varName, ctorExpr: up.ctorExpr })),
      ...implicitFieldPreludes.map((ip) => ({ varName: ip.varName, ctorExpr: ip.ctorExpr })),
    ]
      .filter((ip) => ctorCheckState.usedLocals.has(ip.varName))
      .map((ip) => `\t${ip.varName} := ${ip.ctorExpr}`);

    const proofGatedVariant = variantPropFields.length > 0;
    lines.push("");
    if (runtimeFields.length === 0 && extraStructLines.length === 0 && !proofGatedVariant) {
      lines.push(`type ${vGoName}${tpDecl} struct{}`);
    } else {
      lines.push(`type ${vGoName}${tpDecl} struct {`);
      for (const rf of runtimeFields) {
        if (rf.isImplicitStructField) {
          lines.push(`\t${rf.goField} ${rf.goTy}`);
        } else {
          lines.push(`\t${rf.goField} ${rf.goTy} \`json:${JSON.stringify(rf.origName)}\``);
        }
      }
      lines.push(...extraStructLines);
      if (proofGatedVariant) {
        lines.push("\t_owlValidated bool");
      }
      lines.push("}");
    }
    lines.push(`func (${vGoName}${tpUse}) ${markerMethod}(${markerParams}) {}`);
    if (fieldCls.some((c) => c.isTypeOrPropErased && !c.isProp)) {
      lines.push(`func (${vGoName}${tpUse}) _owlHasErasedType() {}`);
    }
    if (proofGatedVariant) {
      lines.push(`func (c ${vGoName}${tpUse}) _owlValidatedCheck() bool { return c._owlValidated }`);
    } else if (enumHasProofVariants) {
      lines.push(`func (${vGoName}${tpUse}) _owlValidatedCheck() bool { return true }`);
    }

    for (const ra of runtimeArgs) {
      const recUniform = ra.pos < ed.params.length ? recoverableUniformSources.get(ra.pos) : undefined;
      if (recUniform) {
        const goField = variantFieldGoNames.get(recUniform.fieldIdx) ?? toGoExportedName(v.fields[recUniform.fieldIdx]!.name);
        let expr = `c.${goField}.${recUniform.methodName}()`;
        if (recUniform.offset > 0n) {
          if (activeGoIntMode === "big") {
            sharedFlags.needsBigMath = true;
            expr = `_owlBigNatSub_${fileSlug}(${expr}, big.NewInt(${recUniform.offset}))`;
          } else {
            sharedFlags.needsNatSub = true;
            expr = `_owlNatSub_${fileSlug}(${expr}, uint64(${recUniform.offset}))`;
          }
        }
        lines.push(`func (c ${vGoName}${tpUse}) ${ra.methodName}() ${ra.goTy} { return ${expr} }`);
        continue;
      }
      const promotedField = promotedUniformGoFields.get(ra.pos);
      if (promotedField) {
        lines.push(`func (c ${vGoName}${tpUse}) ${ra.methodName}() ${ra.goTy} { return c.${promotedField.goField} }`);
        continue;
      }
      const fbField = fallbackIdxFields?.get(ra.pos);
      if (fbField) {
        lines.push(`func (c ${vGoName}${tpUse}) ${ra.methodName}() ${ra.goTy} { return c.${fbField} }`);
        continue;
      }
      const idxTerm =
        ra.pos >= ed.params.length
          ? v.returnIndices?.[ra.pos - ed.params.length]
          : undefined;
      if (idxTerm) {
        const mState: EmitState = {
          ...makeEmptyFlags(),
          fileSlug,
          globals,
          enumDefs,
          emittedDecls,
          symMap,
          reservedGlobals,
          usedScopeNames: new Set(["c"]),
          usedLocals: new Set(),
        };
        const retBody = compileReturnLines(idxTerm, argSlotsCopy, mState, localTypeNames, "\t", undefined, ra.goTy);
        mergeFlags(sharedFlags, mState);
        const usedImplicitLines = [
          ...uniformParamPreludes.map((up) => ({ varName: up.varName, expr: up.expr })),
          ...implicitFieldPreludes.map((ip) => ({ varName: ip.varName, expr: ip.expr })),
        ]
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
    if (variantPropFields.length === 0) {
      if (ctorRuntimeChecks.length === 0 && ctorCheckPrelude.length === 0) {
        lines.push(
          `func New${vGoName}${tpDecl}(${ctorParams}) ${goName}${tpUse} { return ${vGoName}${tpUse}{${ctorInits}} }`,
        );
      } else {
        lines.push(`func New${vGoName}${tpDecl}(${ctorParams}) ${goName}${tpUse} {`);
        lines.push(...ctorCheckPrelude);
        if (ctorRuntimeChecks.length > 0) {
          lines.push(`\tif !(${ctorRuntimeChecks.join(" && ")}) {`);
          lines.push(`\t\tpanic(${JSON.stringify(`[Owl Runtime Guard] argument invariant failed for ${vGoName}`)})`);
          lines.push("\t}");
        }
        lines.push(`\treturn ${vGoName}${tpUse}{${ctorInits}}`);
        lines.push("}");
      }
    } else {
      const ctorProofName = `${vGoName}Proof`;
      const brandField = `_owlBrand_${toGoPrivateName(vGoName)}`;
      lines.push(`type ${ctorProofName}${tpDecl} struct {`);
      lines.push(`\t${brandField} [0]struct{}`);
      lines.push("\t_owlVerifiedByKernel bool");
      for (const rf of runtimeFields) {
        lines.push(`\t${rf.proofField} ${rf.goTy}`);
      }
      lines.push("}");

      const ctorPropState: EmitState = {
        ...makeEmptyFlags(),
        fileSlug,
        globals,
        enumDefs,
        emittedDecls,
        symMap,
        reservedGlobals,
        usedScopeNames: new Set(usedFieldParams),
        usedLocals: new Set(),
      };
      const ctorBoolChecks: string[] = [];
      let ctorAllDecidable = true;
      for (const vpf of variantPropFields) {
        const lowered = lowerPropTermToGoBool(
          vpf.ty,
          ctorSlotsCopy.slice(0, vpf.slotIdx),
          ctorPropState,
          localTypeNames,
        );
        if (!lowered) {
          ctorAllDecidable = false;
        } else {
          ctorBoolChecks.push(lowered);
        }
      }
      for (const chk of ctorRuntimeChecks) {
        ctorBoolChecks.push(chk);
      }
      if (activeGoIntMode === "big") {
        for (const rf of runtimeFields) {
          if (rf.valTy.tag === "VPrimType" && rf.valTy.kind === "Nat") {
            sharedFlags.needsBigMath = true;
            ctorPropState.needsBigMath = true;
            ctorBoolChecks.unshift(`_owlBigValidNat_${fileSlug}(${rf.goParam})`);
          }
        }
      }
      for (const l of ctorCheckState.usedLocals) {
        ctorPropState.usedLocals.add(l);
      }
      mergeFlags(sharedFlags, ctorPropState);
      const ctorRecPrelude = [
        ...uniformParamPreludes.map((up) => ({ varName: up.varName, ctorExpr: up.ctorExpr })),
        ...implicitFieldPreludes.map((ip) => ({ varName: ip.varName, ctorExpr: ip.ctorExpr })),
      ]
        .filter((ip) => ctorPropState.usedLocals.has(ip.varName))
        .map((ip) => `\t${ip.varName} := ${ip.ctorExpr}`);

      const prfParam = makeFreshLocal("prf", new Set(runtimeFields.map((r) => r.goParam)), reservedGlobals);
      const gatedCtorSig = ctorParams
        ? `${ctorParams}, ${prfParam} ${ctorProofName}${tpUse}`
        : `${prfParam} ${ctorProofName}${tpUse}`;
      lines.push(`func New${vGoName}${tpDecl}(${gatedCtorSig}) ${goName}${tpUse} {`);
      const mismatch: string[] = [`!${prfParam}._owlVerifiedByKernel`];
      for (const rf of runtimeFields) {
        if (
          activeGoIntMode === "big" &&
          rf.valTy.tag === "VPrimType" &&
          (rf.valTy.kind === "Nat" || rf.valTy.kind === "Int")
        ) {
          sharedFlags.needsBigMath = true;
          mismatch.push(`_owlBigCmp_${fileSlug}(${prfParam}.${rf.proofField}, ${rf.goParam}) != 0`);
        } else if (isComparableValue(rf.valTy, globals, enumDefs)) {
          mismatch.push(`${prfParam}.${rf.proofField} != ${rf.goParam}`);
        } else if (valueContainsFuncGo(rf.valTy, globals, enumDefs)) {
          sharedFlags.needsReflect = true;
          sharedFlags.needsFuncSafeEqual = true;
          mismatch.push(`!_owlEqual_${fileSlug}(${prfParam}.${rf.proofField}, ${rf.goParam})`);
        } else if (activeGoIntMode === "big") {
          sharedFlags.needsBigDeepEqual = true;
          mismatch.push(`!_owlBigDeepEqual_${fileSlug}(${prfParam}.${rf.proofField}, ${rf.goParam})`);
        } else {
          sharedFlags.needsReflect = true;
          mismatch.push(`!reflect.DeepEqual(${prfParam}.${rf.proofField}, ${rf.goParam})`);
        }
      }
      if (ctorBoolChecks.length > 0) {
        lines.push(...ctorRecPrelude);
        mismatch.push(`!(${ctorBoolChecks.join(" && ")})`);
      }
      const ctorPanicMsg = ctorAllDecidable
        ? `[Owl Runtime Guard] invalid or mismatched ${ctorProofName}; call CheckNew${vGoName} or TryNew${vGoName}`
        : `[Owl Runtime Guard] invalid or mismatched ${ctorProofName}`;
      lines.push(`\tif ${mismatch.join(" || ")} {`);
      lines.push(`\t\tpanic(${JSON.stringify(ctorPanicMsg)})`);
      lines.push("\t}");
      lines.push(`\treturn ${vGoName}${tpUse}{${ctorInits ? `${ctorInits}, ` : ""}_owlValidated: true}`);
      lines.push("}");

      if (ctorAllDecidable) {
        lines.push(`func CheckNew${vGoName}${tpDecl}(${ctorParams}) (${ctorProofName}${tpUse}, bool) {`);
        lines.push(...ctorRecPrelude);
        for (const rf of runtimeFields) {
          if (!ctorPropState.usedLocals.has(rf.goParam)) {
            lines.push(`\t_ = ${rf.goParam}`);
          }
        }
        if (ctorBoolChecks.length > 0) {
          lines.push(`\tif !(${ctorBoolChecks.join(" && ")}) {`);
          lines.push(`\t\treturn ${ctorProofName}${tpUse}{}, false`);
          lines.push("\t}");
        }
        const pInits = [
          "_owlVerifiedByKernel: true",
          ...runtimeFields.map((r) => {
            if (
              activeGoIntMode === "big" &&
              r.valTy.tag === "VPrimType" &&
              (r.valTy.kind === "Nat" || r.valTy.kind === "Int")
            ) {
              sharedFlags.needsBigMath = true;
              return `${r.proofField}: _owlBigClone_${fileSlug}(${r.goParam})`;
            }
            if (activeGoIntMode === "big" && !isComparableValue(r.valTy, globals, enumDefs)) {
              sharedFlags.needsBigDeepEqual = true;
              return `${r.proofField}: _owlBigCloneAny_${fileSlug}(${r.goParam})`;
            }
            const comparable = isComparableValue(r.valTy, globals, enumDefs);
            if (!comparable) {
              sharedFlags.needsArgClone = true;
              sharedFlags.needsReflect = true;
            }
            return `${r.proofField}: ${comparable ? r.goParam : `_owlClone_${fileSlug}(${r.goParam})`}`;
          }),
        ];
        lines.push(`\treturn ${ctorProofName}${tpUse}{${pInits.join(", ")}}, true`);
        lines.push("}");

        const usedTryNames = new Set(runtimeFields.map((r) => r.goParam));
        const tryPrf = makeFreshLocal("prf", usedTryNames, reservedGlobals);
        const tryOk = makeFreshLocal("ok", usedTryNames, reservedGlobals);
        const callArgs = runtimeFields.map((r) => r.goParam).join(", ");
        lines.push(`func TryNew${vGoName}${tpDecl}(${ctorParams}) (${goName}${tpUse}, bool) {`);
        lines.push(`\t${tryPrf}, ${tryOk} := CheckNew${vGoName}${tpUse}(${callArgs})`);
        lines.push(`\tif !${tryOk} {`);
        lines.push(`\t\tvar zero ${goName}${tpUse}`);
        lines.push("\t\treturn zero, false");
        lines.push("\t}");
        lines.push(`\treturn New${vGoName}${tpUse}(${callArgs ? `${callArgs}, ${tryPrf}` : tryPrf}), true`);
        lines.push("}");
      }
    }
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
    const nbeEnv = slots.map((s) => s.nbeVal);
    let candidateTerm = propTerm;
    if (candidateTerm.tag === "If") {
      const cond = compileExpr(candidateTerm.cond, slots, state, localTypeNames, undefined, "bool");
      const thenL = lowerPropTermToGoBool(candidateTerm.thenBranch, slots, state, localTypeNames);
      const elseL = lowerPropTermToGoBool(candidateTerm.elseBranch, slots, state, localTypeNames);
      if (thenL === null || elseL === null) return null;
      return `func() bool { if ${cond} { return ${thenL} }; return ${elseL} }()`;
    }
    if (candidateTerm.tag === "Match" && candidateTerm.enumName === "Nat") {
      const bigMode = activeGoIntMode === "big";
      if (bigMode) state.needsBigMath = true;
      const scrutExpr = compileExpr(
        candidateTerm.scrutinee,
        slots,
        state,
        localTypeNames,
        undefined,
        bigMode ? "*big.Int" : "uint64",
      );
      const zeroCase = candidateTerm.cases.find((c) => c.variant === "Zero");
      const succCase = candidateTerm.cases.find((c) => c.variant === "Succ");
      if (!zeroCase || !succCase) return null;
      const zeroL = lowerPropTermToGoBool(zeroCase.body, slots, state, localTypeNames);
      if (zeroL === null) return null;
      const bName = succCase.bindings[0] ?? "k";
      const succVar = makeFreshLocal(bName, new Set(state.usedScopeNames), state.reservedGlobals);
      const natTy: Value = { tag: "VPrimType", kind: "Nat" };
      const succSlot: CompileScopeSlot = {
        kind: "runtime",
        goExpr: succVar,
        rootLocal: succVar,
        nbeVal: makeNeutralVar(slots.length, bName, natTy),
        varType: natTy,
      };
      const succL = lowerPropTermToGoBool(succCase.body, [...slots, succSlot], state, localTypeNames);
      if (succL === null) return null;
      const nVar = makeFreshLocal("_owlMatchScrut", new Set([...state.usedScopeNames, succVar]), state.reservedGlobals);
      if (bigMode) {
        return `func() bool { ${nVar} := ${scrutExpr}; if _owlBigNorm_${state.fileSlug}(${nVar}).Sign() == 0 { return ${zeroL} }; ${succVar} := _owlBigNatSub_${state.fileSlug}(${nVar}, big.NewInt(1)); _ = ${succVar}; return ${succL} }()`;
      }
      return `func() bool { ${nVar} := ${scrutExpr}; if ${nVar} == 0 { return ${zeroL} }; ${succVar} := ${nVar} - 1; _ = ${succVar}; return ${succL} }()`;
    }
    if (candidateTerm.tag === "Match" && candidateTerm.enumName !== "Nat") {
      const ed = resolveGoEnumDef(state.globals, state.enumDefs, candidateTerm.enumName, candidateTerm.enumId);
      if (!ed) return null;
      const enumGlobals = ed.moduleGlobals ?? state.globals;
      const rawScrutExpr = compileExpr(candidateTerm.scrutinee, slots, state, localTypeNames);
      const rawTypeArgs = candidateTerm.typeArgs ?? [];
      const sortIndices = getEnumSortParamIndices(ed, enumGlobals);
      const renderedTps = sortIndices
        .filter((idx) => idx < rawTypeArgs.length)
        .map((idx) =>
          renderCoreToGoType(
            rawTypeArgs[idx]!,
            nbeEnv,
            localTypeNames,
            state.emittedDecls,
            enumGlobals,
            state.enumDefs,
            state.symMap,
          ),
        );
      const tpClause = renderedTps.length > 0 ? `[${renderedTps.join(", ")}]` : "";
      const enumGoName = getEnumGoName(ed, candidateTerm.enumName, candidateTerm.enumId, state.symMap);
      const scrutNeedsIfaceWrap =
        candidateTerm.scrutinee.tag === "EnumVal" ||
        (candidateTerm.scrutinee.tag === "App" && flattenAppSpine(candidateTerm.scrutinee).head.tag === "Lam");
      const scrutExpr = scrutNeedsIfaceWrap ? `${enumGoName}${tpClause}(${rawScrutExpr})` : rawScrutExpr;
      const taVals = rawTypeArgs.map((a) => evalCore(nbeEnv, enumGlobals, a));
      const switchVar = makeFreshLocal("_owlPScrut", new Set(state.usedScopeNames), state.reservedGlobals);
      state.usedScopeNames.add(switchVar);
      const caseParts: string[] = [];
      for (const c of candidateTerm.cases) {
        const variantDef = ed.variants.find((vr) => vr.name === c.variant);
        if (!variantDef) return null;
        const fEnv = taVals.slice(0, ed.params.length);
        while (fEnv.length < ed.params.length) {
          fEnv.push(makeNeutralVar(slots.length + fEnv.length, `_p${fEnv.length}`, { tag: "VSort", level: 1 }));
        }
        const fieldCls = classifyEnumVariantFields(ed, variantDef, enumGlobals, state.enumDefs);
        const variantFieldGoNames = allocGoVariantFieldNames(variantDef, fieldCls);
        const caseSlots: CompileScopeSlot[] = [];
        const bindingLines: string[] = [];
        for (let fi = 0; fi < variantDef.fields.length; fi++) {
          const f = variantDef.fields[fi]!;
          const cls = fieldCls[fi]!;
          const fVal = evalCore(fEnv, enumGlobals, f.ty);
          const bindName = c.bindings[fi] ?? f.name;
          if (
            cls.isTypeOrPropErased ||
            f.isProp ||
            f.ty.tag === "Sort" ||
            (f.implicit && !cls.isPromotedImplicitData) ||
            isErasedValue(fVal, state.enumDefs, slots.length + fi)
          ) {
            const nv = makeNeutralVar(slots.length + fi, bindName, fVal);
            caseSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: fVal });
            fEnv.push(nv);
          } else {
            const localVar = makeFreshLocal(bindName, new Set([...state.usedScopeNames]), state.reservedGlobals);
            state.usedScopeNames.add(localVar);
            const fieldGoName = variantFieldGoNames.get(fi) ?? toGoExportedName(f.name);
            bindingLines.push(`${localVar} := ${switchVar}.${fieldGoName}`, `_ = ${localVar}`);
            const nv = makeNeutralVar(slots.length + fi, bindName, fVal);
            caseSlots.push({ kind: "runtime", goExpr: localVar, rootLocal: localVar, nbeVal: nv, varType: fVal });
            fEnv.push(nv);
          }
        }
        const bodyL = lowerPropTermToGoBool(c.body, [...slots, ...caseSlots], state, localTypeNames);
        if (bodyL === null) return null;
        const variantGo = `${getVariantGoName(ed, candidateTerm.enumName, candidateTerm.enumId, c.variant, state.symMap)}${tpClause}`;
        caseParts.push(
          `case ${variantGo}: _ = ${switchVar}; ${bindingLines.join("; ")}${bindingLines.length > 0 ? "; " : ""}return ${bodyL}`,
        );
      }
      return `func() bool { switch ${switchVar} := any(${scrutExpr}).(type) { ${caseParts.join("; ")}; default: return false } }()`;
    }
    let directUnwrapped = isBoolTrueEqType(candidateTerm);
    if (!directUnwrapped && candidateTerm.tag !== "EqType") {
      const evaluated = evalCore(nbeEnv, state.globals, candidateTerm);
      if (evaluated.tag === "VEqType") {
        candidateTerm = quote(slots.length, evaluated);
        directUnwrapped = isBoolTrueEqType(candidateTerm);
      } else if (evaluated.tag === "VBool") {
        return evaluated.value ? "true" : "false";
      }
    }
    if (directUnwrapped) {
      return compileExpr(directUnwrapped, slots, state, localTypeNames, undefined, "bool");
    }
    if (candidateTerm.tag === "EqType") {
      const tyVal = evalCore(nbeEnv, state.globals, candidateTerm.ty);
      if (
        tyVal.tag === "VSort" ||
        tyVal.tag === "VEqType" ||
        tyVal.tag === "VPi" ||
        tyVal.tag === "VProof" ||
        isErasedValue(tyVal, state.enumDefs, slots.length)
      ) {
        return null;
      }
      const hasErasedDistinction =
        typeContainsErasedDistinctionGo(tyVal, state.globals, state.enumDefs) ||
        valueContainsFuncGo(tyVal, state.globals, state.enumDefs);
      const hasNeutral = typeContainsNeutralValueGo(tyVal, state.globals, state.enumDefs);
      if (hasErasedDistinction && !hasNeutral) {
        return null;
      }
      let l = compileExpr(candidateTerm.left, slots, state, localTypeNames);
      let r = compileExpr(candidateTerm.right, slots, state, localTypeNames);
      {
        const slotVals = slots.map((s) => s.nbeVal);
        const slotTypes = slots.map((s) => s.varType);
        const lVal = inferCoreValue(candidateTerm.left, slotVals, slotTypes, state.globals, state.enumDefs);
        const rVal = inferCoreValue(candidateTerm.right, slotVals, slotTypes, state.globals, state.enumDefs);
        if (lVal && rVal) {
          r = convertGoValueExpr(r, rVal, lVal, localTypeNames, state, slots.length);
        }
      }
      if (
        activeGoIntMode === "big" &&
        tyVal.tag === "VPrimType" &&
        (tyVal.kind === "Nat" || tyVal.kind === "Int")
      ) {
        state.needsBigMath = true;
        return `(_owlBigCmp_${state.fileSlug}(${l}, ${r}) == 0)`;
      }
      if (hasErasedDistinction || hasNeutral || tyVal.tag === "VNeutral") {
        if (activeGoIntMode === "big") {
          state.needsBigDeepEqual = true;
          state.needsReflect = true;
          return `_owlBigDeepEqual_${state.fileSlug}(${l}, ${r})`;
        }
        state.needsReflect = true;
        state.needsDecidableEq = true;
        return `_owlDecidableEq_${state.fileSlug}(${l}, ${r})`;
      }
      if (isComparableValue(tyVal, state.globals, state.enumDefs)) {
        if (tyVal.tag === "VEnumType") {
          const ifaceGo = renderValueToGoType(
            tyVal,
            localTypeNames,
            state.emittedDecls,
            state.enumDefs,
            slots.length,
            state.symMap,
            state.globals,
          );
          if (ifaceGo !== goSortTypeName() && ifaceGo !== "struct{}" && ifaceGo !== "any") {
            return `(${ifaceGo}(${l}) == ${ifaceGo}(${r}))`;
          }
        }
        return `(${l} == ${r})`;
      }
      if (activeGoIntMode === "big") {
        state.needsBigDeepEqual = true;
        state.needsReflect = true;
        return `_owlBigDeepEqual_${state.fileSlug}(${l}, ${r})`;
      }
      state.needsReflect = true;
      return `reflect.DeepEqual(${l}, ${r})`;
    }
    const propTy = inferCoreValue(
      candidateTerm,
      nbeEnv,
      slots.map((s) => s.varType),
      state.globals,
      state.enumDefs,
    );
    if (propTy?.tag === "VPrimType" && propTy.kind === "Bool") {
      return compileExpr(candidateTerm, slots, state, localTypeNames, undefined, "bool");
    }
    return null;
  } catch {
    return null;
  }
}

interface FnParamClassification {
  readonly explicitDataIndices: ReadonlyArray<number>;
  readonly propParamIndices: ReadonlyArray<number>;
  readonly propSet: ReadonlySet<number>;
  readonly sortSet: ReadonlySet<number>;
  readonly erasedTypeSet: ReadonlySet<number>;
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
): FnParamClassification {
  const innerBody = unwrapLamBody(def.body, def.params.length);
  const explicitDataIndices: number[] = [];
  const propParamIndices: number[] = [];
  const propSet = new Set<number>();
  const sortSet = new Set<number>();
  const erasedTypeSet = new Set<number>();
  const normPropTerms = new Map<number, CoreTerm>();
  const env: Value[] = [];
  const paramDomVals: Value[] = [];

  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    const domVal = evalCore(env, fnGlobals, p.ty);
    paramDomVals.push(domVal);
    const isSort = p.ty.tag === "Sort" || domVal.tag === "VSort";
    const isErased = isErasedValue(domVal, enumDefs, i);
    const isProp = !isSort && (p.isProp || (domVal.tag !== "VPi" && isErased) || (domVal.tag === "VPi" && p.isProp));
    if (isSort) {
      sortSet.add(i);
    } else if (isProp) {
      propParamIndices.push(i);
      propSet.add(i);
      normPropTerms.set(i, quote(i, domVal));
    } else if (isErased) {
      erasedTypeSet.add(i);
    } else if (!p.implicit) {
      explicitDataIndices.push(i);
    }
    env.push(makeNeutralVar(i, p.name, domVal));
  }

  const indexConstraintRefs: Array<{ readonly paramIdx: number; readonly typeArg: CoreTerm }> = [];
  for (const pPos of explicitDataIndices) {
    const dp = def.params[pPos]!;
    const unwrapped = unwrapEnumTypeArgs(dp.ty, fnGlobals, enumDefs);
    if (!unwrapped) continue;
    const targetEd = resolveGoEnumDef(fnGlobals, enumDefs, unwrapped.enumName, unwrapped.enumId);
    if (!targetEd || isPropEnumDefGo(targetEd) || targetEd.indices.length === 0) continue;
    const rtArgs = getEnumRuntimeValueArgs(targetEd, fnGlobals, enumDefs, new Map(), new Set());
    for (const rta of rtArgs) {
      if (rta.pos >= targetEd.params.length && unwrapped.typeArgs[rta.pos]) {
        indexConstraintRefs.push({ paramIdx: pPos, typeArg: unwrapped.typeArgs[rta.pos]! });
      }
    }
  }

  const recoveredImplicits = new Map<
    number,
    { readonly sourceParamIdx: number; readonly methodName: string; readonly offset: bigint }
  >();
  const promotedImplicits = new Set<number>();

  for (let i = 0; i < def.params.length; i++) {
    const p = def.params[i]!;
    if (!p.implicit || sortSet.has(i) || propSet.has(i) || erasedTypeSet.has(i)) continue;
    const bodyVarIdx = def.params.length - 1 - i;
    const usedInBody = mentionsVarIndexGo(innerBody, bodyVarIdx);
    let usedInProp = false;
    for (const [pi, normTerm] of normPropTerms) {
      if (pi > i && mentionsVarIndexGo(normTerm, pi - 1 - i)) {
        usedInProp = true;
        break;
      }
    }
    const usedInIdxConstraint = indexConstraintRefs.some(
      (ic) => ic.paramIdx > i && mentionsVarIndexGo(ic.typeArg, ic.paramIdx - 1 - i),
    );
    const usedInDataParamDomain = explicitDataIndices.some(
      (pPos) => pPos > i && valueDomainMentionsLevel(paramDomVals[pPos]!, i, pPos, fnGlobals, enumDefs),
    );
    if (!usedInBody && !usedInProp && !usedInIdxConstraint && !usedInDataParamDomain) continue;

    for (const pPos of explicitDataIndices) {
      if (pPos <= i) continue;
      const dp = def.params[pPos]!;
      const unwrapped = unwrapEnumTypeArgs(dp.ty, fnGlobals, enumDefs);
      if (!unwrapped) continue;
      const targetEd = resolveGoEnumDef(fnGlobals, enumDefs, unwrapped.enumName, unwrapped.enumId);
      if (!targetEd) continue;
      const rtArgs = getEnumRuntimeValueArgs(targetEd, fnGlobals, enumDefs, new Map(), new Set());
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

  return {
    explicitDataIndices,
    propParamIndices,
    propSet,
    sortSet,
    erasedTypeSet,
    recoveredImplicits,
    promotedImplicits,
  };
}

function enumHasProofGatedVariantsGo(
  ed: GlobalEnumDef,
  globals: GlobalEnv,
  enumDefs: ReadonlyMap<string, GlobalEnumDef>,
): boolean {
  return ed.variants.some((v) =>
    classifyEnumVariantFields(ed, v, globals, enumDefs).some((c) => c.isProp),
  );
}

function collectEnumRefsFromValueGo(val: Value, out: Set<string>, depth = 0): void {
  if (depth > 12) return;
  switch (val.tag) {
    case "VEnumType":
      out.add(val.enumId ?? val.enumName);
      for (const ta of val.typeArgs) collectEnumRefsFromValueGo(ta, out, depth + 1);
      break;
    case "VRecordType": {
      const env = [...val.env];
      for (const f of val.fields) {
        let fv: Value | null = null;
        try {
          fv = evalCore(env, val.globals, f.ty);
        } catch {
          fv = null;
        }
        if (fv) collectEnumRefsFromValueGo(fv, out, depth + 1);
        env.push(makeNeutralVar(env.length, f.name, fv ?? { tag: "VSort", level: 1 }));
      }
      break;
    }
    case "VPi": {
      collectEnumRefsFromValueGo(val.domain, out, depth + 1);
      const fresh = makeNeutralVar(depth, val.name, val.domain);
      collectEnumRefsFromValueGo(applyClosure(val.codomain, fresh), out, depth + 1);
      break;
    }
    default:
      break;
  }
}

function enumIsRecursiveGo(
  ed: GlobalEnumDef,
  edGlobals: GlobalEnv,
  state: EmitState,
): boolean {
  const targetKey = ed.enumId ?? ed.name;
  const seen = new Set<string>();
  const queue: Array<{ readonly ed: GlobalEnumDef; readonly globals: GlobalEnv }> = [
    { ed, globals: edGlobals },
  ];
  while (queue.length > 0) {
    const cur = queue.shift()!;
    const curKey = cur.ed.enumId ?? cur.ed.name;
    if (seen.has(curKey)) continue;
    seen.add(curKey);
    const paramEnv: Value[] = [];
    for (const p of cur.ed.params) {
      const pDom = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(paramEnv, cur.globals, p.ty);
      paramEnv.push(makeNeutralVar(paramEnv.length, p.name, pDom));
    }
    for (const v of cur.ed.variants) {
      const fEnv = [...paramEnv];
      for (const f of v.fields) {
        let fVal: Value;
        try {
          fVal = evalCore(fEnv, cur.globals, f.ty);
        } catch {
          fEnv.push(makeNeutralVar(fEnv.length, f.name, { tag: "VSort", level: 1 }));
          continue;
        }
        const refs = new Set<string>();
        collectEnumRefsFromValueGo(fVal, refs);
        for (const refKey of refs) {
          if (refKey === targetKey) return true;
          const refEd =
            state.enumDefs.get(refKey) ??
            Array.from(state.enumDefs.values()).find((cand) => (cand.enumId ?? cand.name) === refKey || cand.name === refKey);
          if (refEd && !seen.has(refEd.enumId ?? refEd.name)) {
            queue.push({ ed: refEd, globals: refEd.moduleGlobals ?? cur.globals });
          }
        }
        fEnv.push(makeNeutralVar(fEnv.length, f.name, fVal));
      }
    }
  }
  return false;
}

function collectEnumChecksGo(
  expr: string,
  enumVal: Extract<Value, { tag: "VEnumType" }>,
  slots: ReadonlyArray<CompileScopeSlot>,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
  outChecks: string[],
  visitedEnums: ReadonlySet<string> = new Set(),
  recSelf?: string,
  recKey?: string,
  recTargetSpec?: string,
  recExpectedParamNames?: ReadonlyArray<string>,
): void {
  const ed = resolveGoEnumDef(state.globals, state.enumDefs, enumVal.enumName, enumVal.enumId);
  if (!ed || isPropEnumDefGo(ed)) return;
  const edGlobals = ed.moduleGlobals ?? state.globals;
  const enumKey = ed.enumId ?? ed.name;

  const rtArgs = getEnumRuntimeValueArgs(
    ed,
    edGlobals,
    state.enumDefs,
    localTypeNames,
    state.emittedDecls,
    state.symMap,
  );
  const switchSortIndices = getEnumSortParamIndices(ed, edGlobals);
  const switchTpArgs = switchSortIndices.map((idx) =>
    idx < enumVal.typeArgs.length
      ? renderValueToGoType(
          enumVal.typeArgs[idx]!,
          localTypeNames,
          state.emittedDecls,
          state.enumDefs,
          slots.length,
          state.symMap,
          edGlobals,
        )
      : "any",
  );
  const switchTpUse = switchTpArgs.length > 0 ? `[${switchTpArgs.join(", ")}]` : "";
  const specKey = `${enumKey}<${switchTpArgs.join(",")}>`;
  const applicableRecSelf = recSelf && recTargetSpec === specKey ? recSelf : undefined;
  const compileExpectedArgs = (): string[] | null => {
    const out: string[] = [];
    for (const rta of rtArgs) {
      const expectedVal = enumVal.typeArgs[rta.pos];
      if (!expectedVal) return null;
      let expCore: CoreTerm;
      try {
        expCore = quote(slots.length, expectedVal);
      } catch {
        return null;
      }
      if (mentionsAnyErasedSlotGo(expCore, slots)) return null;
      try {
        out.push(compileExpr(expCore, slots, state, localTypeNames));
      } catch {
        return null;
      }
    }
    return out;
  };

  if (visitedEnums.has(specKey)) {
    if (applicableRecSelf) {
      if (recKey === specKey) {
        // Building the root body of the recursive validator; continue below.
      } else {
        const expectedArgs = compileExpectedArgs();
        if (expectedArgs === null) {
          outChecks.push("false");
        } else {
          const args = expectedArgs.length > 0 ? `, ${expectedArgs.join(", ")}` : "";
          outChecks.push(`${applicableRecSelf}(${expr}${args})`);
        }
        return;
      }
    } else {
      // A different specialization of an active recursion reached the same type.
      return;
    }
  }

  if (!applicableRecSelf && enumIsRecursiveGo(ed, edGlobals, state)) {
    const enumGoName = getEnumGoName(ed, ed.name, ed.enumId, state.symMap);
    const outerExpectedArgs = compileExpectedArgs();
    if (outerExpectedArgs === null) {
      outChecks.push("false");
      return;
    }
    const recVar = makeFreshLocal("_owlRec", new Set(state.usedScopeNames), state.reservedGlobals);
    const recParam = makeFreshLocal("_owlV", new Set(state.usedScopeNames), state.reservedGlobals);
    const indexParamNames = rtArgs.map((_, idx) =>
      makeFreshLocal(`_owlIdx${idx}`, new Set(state.usedScopeNames), state.reservedGlobals),
    );
    const innerChecks: string[] = [];
    const bodyVisited = new Set(visitedEnums);
    bodyVisited.add(specKey);
    collectEnumChecksGo(
      recParam,
      enumVal,
      slots,
      state,
      localTypeNames,
      innerChecks,
      bodyVisited,
      recVar,
      specKey,
      specKey,
      indexParamNames,
    );
    const combined = innerChecks.length > 0 ? innerChecks.map((c) => `(${c})`).join(" && ") : "true";
    const extraParams = rtArgs
      .map((rta, idx) => `, ${indexParamNames[idx]!} ${rta.goTy}`)
      .join("");
    const outerArgs = outerExpectedArgs.length > 0 ? `, ${outerExpectedArgs.join(", ")}` : "";
    outChecks.push(
      `func() bool { var ${recVar} func(${enumGoName}${switchTpUse}${extraParams}) bool; ${recVar} = func(${recParam} ${enumGoName}${switchTpUse}${extraParams}) bool { return ${combined} }; return ${recVar}(${expr}${outerArgs}) }()`,
    );
    return;
  }
  const nextVisited = new Set(visitedEnums);
  nextVisited.add(specKey);

  const checkState: EmitState = {
    ...makeEmptyFlags(),
    fileSlug: state.fileSlug,
    globals: edGlobals,
    enumDefs: state.enumDefs,
    emittedDecls: state.emittedDecls,
    symMap: state.symMap,
    reservedGlobals: state.reservedGlobals,
    usedScopeNames: new Set(state.usedScopeNames),
    usedLocals: new Set(),
  };
  const caseBlocks: string[] = [];
  for (const v of ed.variants) {
    const fieldCls = classifyEnumVariantFields(ed, v, edGlobals, state.enumDefs);
    const variantFieldGoNames = allocGoVariantFieldNames(v, fieldCls);
    const caseEnv: Value[] = [];
    const caseSlots: CompileScopeSlot[] = [];
    const paramNeutralEnv: Value[] = [];
    for (let pi = 0; pi < ed.params.length; pi++) {
      const p = ed.params[pi]!;
      const pDom = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(paramNeutralEnv, edGlobals, p.ty);
      const concreteParam = pi < enumVal.typeArgs.length ? enumVal.typeArgs[pi] : undefined;
      const paramVal = concreteParam ?? makeNeutralVar(pi, p.name, pDom);
      paramNeutralEnv.push(paramVal);
      const isSort = p.ty.tag === "Sort" || pDom.tag === "VSort";
      const runtimeArg = rtArgs.find((ra) => ra.pos === pi);
      if (isSort || !runtimeArg) {
        caseSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: paramVal, varType: pDom });
      } else {
        caseSlots.push({
          kind: "runtime",
          goExpr: `${expr}.${runtimeArg.methodName}()`,
          nbeVal: paramVal,
          varType: pDom,
        });
      }
    }
    const variantFieldSubst = new Map<number, Value>();
    if (v.returnIndices && v.returnIndices.length > 0) {
      const fieldCount = v.fields.length;
      for (let ri = 0; ri < v.returnIndices.length; ri++) {
        const retTerm = v.returnIndices[ri]!;
        const expectedIdx = enumVal.typeArgs[ed.params.length + ri];
        if (!expectedIdx || retTerm.tag !== "Var") continue;
        if (retTerm.index < 0 || retTerm.index >= fieldCount) continue;
        const fieldIdx = fieldCount - 1 - retTerm.index;
        const fDef = v.fields[fieldIdx]!;
        const fCls = fieldCls[fieldIdx]!;
        if (!fDef.isProp && fCls.isTypeOrPropErased) {
          variantFieldSubst.set(fieldIdx, expectedIdx);
        }
      }
    }
    const fieldValEnv = [...paramNeutralEnv];
    const rawFieldValEnv = [...paramNeutralEnv];
    const fieldGoExprs: Array<string | null> = [];
    const fieldValTys: Value[] = [];
    const rawFieldValTys: Value[] = [];
    for (let fi = 0; fi < v.fields.length; fi++) {
      const f = v.fields[fi]!;
      const fVal = evalCore(fieldValEnv, edGlobals, f.ty);
      const rawFVal = evalCore(rawFieldValEnv, edGlobals, f.ty);
      fieldValTys.push(fVal);
      rawFieldValTys.push(rawFVal);
      const nv = makeNeutralVar(fieldValEnv.length, f.name, fVal);
      const rawNv = makeNeutralVar(rawFieldValEnv.length, f.name, rawFVal);
      fieldValEnv.push(variantFieldSubst.get(fi) ?? nv);
      rawFieldValEnv.push(rawNv);
      const cls = fieldCls[fi]!;
      if (cls.isTypeOrPropErased) {
        fieldGoExprs.push(null);
        caseSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: fVal });
        continue;
      }
      if (cls.isRuntimeParam) {
        const goField = variantFieldGoNames.get(fi) ?? toGoExportedName(f.name);
        const goExpr = `v.${goField}`;
        fieldGoExprs.push(goExpr);
        caseSlots.push({ kind: "runtime", goExpr, rootLocal: "v", nbeVal: nv, varType: fVal });
        continue;
      }
      if (cls.isRecoverableImplicitData) {
        let recoveryExpr: string | null = null;
        for (let fj = fi + 1; fj < v.fields.length; fj++) {
          const ef = v.fields[fj]!;
          if (ef.implicit || fieldCls[fj]!.isTypeOrPropErased) continue;
          const unwrapped = unwrapEnumTypeArgs(ef.ty, edGlobals, state.enumDefs);
          if (!unwrapped) continue;
          const targetEd = resolveGoEnumDef(edGlobals, state.enumDefs, unwrapped.enumName, unwrapped.enumId);
          if (!targetEd) continue;
          const targetRtArgs = getEnumRuntimeValueArgs(targetEd, edGlobals, state.enumDefs, localTypeNames, state.emittedDecls, state.symMap);
          const targetIdx = fj - fi - 1;
          const explicitGoField = variantFieldGoNames.get(fj) ?? toGoExportedName(ef.name);
          for (const rta of targetRtArgs) {
            const pat = unwrapped.typeArgs[rta.pos];
            if (!pat) continue;
            if (pat.tag === "Var" && pat.index === targetIdx) {
              recoveryExpr = `v.${explicitGoField}.${rta.methodName}()`;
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
                if (off > 0n) {
                  if (activeGoIntMode === "big") checkState.needsBigMath = true;
                  else checkState.needsNatSub = true;
                }
                recoveryExpr = off > 0n
                  ? activeGoIntMode === "big"
                    ? `_owlBigNatSub_${state.fileSlug}(v.${explicitGoField}.${rta.methodName}(), big.NewInt(${off}))`
                    : `_owlNatSub_${state.fileSlug}(v.${explicitGoField}.${rta.methodName}(), uint64(${off}))`
                  : `v.${explicitGoField}.${rta.methodName}()`;
                break;
              }
            }
          }
          if (recoveryExpr) break;
        }
        fieldGoExprs.push(recoveryExpr);
        if (recoveryExpr) {
          caseSlots.push({ kind: "runtime", goExpr: recoveryExpr, rootLocal: "v", nbeVal: nv, varType: fVal });
        } else {
          caseSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: fVal });
        }
        continue;
      }
      fieldGoExprs.push(null);
      caseSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: fVal });
    }

    const variantChecks: string[] = [];
    if (fieldCls.some((c) => c.isProp)) {
      variantChecks.push("v._owlValidatedCheck()");
    }
    for (let fi = 0; fi < v.fields.length; fi++) {
      const cls = fieldCls[fi]!;
      if (!cls.isProp) continue;
      const dependsOnCallback = v.fields.some((ef, fj) => {
        if (fj >= fi) return false;
        const fcls = fieldCls[fj]!;
        if (fcls.isTypeOrPropErased || fcls.isProp || ef.implicit) return false;
        return (
          valueContainsFuncGo(fieldValTys[fj]!, edGlobals, state.enumDefs) &&
          mentionsVarIndexGo(v.fields[fi]!.ty, fi - 1 - fj)
        );
      });
      if (dependsOnCallback) {
        variantChecks.push("false");
        continue;
      }
      const lowered = lowerPropTermToGoBool(
        v.fields[fi]!.ty,
        caseSlots.slice(0, ed.params.length + fi),
        checkState,
        localTypeNames,
      );
      variantChecks.push(lowered ?? "false");
    }
    for (let fi = 0; fi < v.fields.length; fi++) {
      const cls = fieldCls[fi]!;
      if (cls.isTypeOrPropErased || cls.isProp) continue;
      const fieldExpr = fieldGoExprs[fi];
      const fVal = fieldValTys[fi]!;
      if (!fieldExpr) continue;
      if (fVal.tag === "VNeutral") {
        collectDependentIfChecksGo(
          v.fields[fi]!.ty,
          caseSlots.slice(0, ed.params.length + fi),
          fieldExpr,
          checkState,
          localTypeNames,
          variantChecks,
        );
      }
      if (fVal.tag === "VRecordType") {
        collectRecordInvariantChecksGo(
          fieldExpr,
          "v",
          fVal,
          caseSlots.slice(0, ed.params.length + fi),
          checkState,
          localTypeNames,
          variantChecks,
          recSelf,
        );
      } else if (fVal.tag === "VEnumType") {
        collectEnumChecksGo(
          fieldExpr,
          fVal,
          caseSlots.slice(0, ed.params.length + fi),
          checkState,
          localTypeNames,
          variantChecks,
          nextVisited,
          recSelf,
          undefined,
          recTargetSpec,
        );
      }
      if (fVal.tag === "VPrimType" && rawFieldValTys[fi]?.tag === "VNeutral") {
        const goTy = renderValueToGoType(
          fVal,
          localTypeNames,
          checkState.emittedDecls,
          checkState.enumDefs,
          caseSlots.slice(0, ed.params.length + fi).length,
          checkState.symMap,
          edGlobals,
        );
        if (goTy !== "any") {
          variantChecks.push(`func() bool { _, ok := any(${fieldExpr}).(${goTy}); return ok }()`);
        }
      }
    }
    const variantGo = `${getVariantGoName(ed, ed.name, ed.enumId, v.name, state.symMap)}${switchTpUse}`;
    const checksExpr = variantChecks.length > 0 ? variantChecks.join(" && ") : "true";
    caseBlocks.push(`case ${variantGo}: _ = v; return ${checksExpr}`);
  }
  mergeFlags(state, checkState);
  for (const used of checkState.usedLocals) {
    if (state.usedScopeNames.has(used)) state.usedLocals.add(used);
  }
  if (caseBlocks.length === 0) {
    outChecks.push("false");
  } else {
    outChecks.push(`func() bool { switch v := any(${expr}).(type) { ${caseBlocks.join("; ")}; default: return false } }()`);
  }
  // GADT static index discriminator checks (e.g. `Expr.B` rejected for `Expr(Nat)`)
  const allBinders = [...ed.params, ...ed.indices];
  const rejectedVariantNames = new Set<string>();
  for (let ai = ed.params.length; ai < allBinders.length; ai++) {
    const binder = allBinders[ai]!;
    const expectedIdx = enumVal.typeArgs[ai];
    if (!expectedIdx) continue;
    if (expectedIdx.tag === "VNeutral") continue;
    const assertIdxVal = expectedIdx;
    const bEnv: Value[] = [];
    for (let bi = 0; bi < ai; bi++) {
      const b = allBinders[bi]!;
      const bDom = b.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(bEnv, edGlobals, b.ty);
      bEnv.push(makeNeutralVar(bi, b.name, bDom));
    }
    const binderDom = binder.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(bEnv, edGlobals, binder.ty);
    if (binderDom.tag !== "VSort") continue;
    for (const vDef of ed.variants) {
      const retIdxTerm = vDef.returnIndices?.[ai - ed.params.length];
      if (!retIdxTerm) continue;
      const vEnv: Value[] = [];
      for (let pi = 0; pi < ed.params.length; pi++) {
        const p = ed.params[pi]!;
        const pDom = p.ty.tag === "Sort" ? ({ tag: "VSort", level: 1 } as const) : evalCore(vEnv, edGlobals, p.ty);
        vEnv.push(
          pi < enumVal.typeArgs.length
            ? enumVal.typeArgs[pi]!
            : makeNeutralVar(pi, p.name, pDom),
        );
      }
      for (const vf of vDef.fields) {
        const fTy = evalCore(vEnv, edGlobals, vf.ty);
        vEnv.push(makeNeutralVar(vEnv.length, vf.name, fTy));
      }
      const cIdxVal = evalCore(vEnv, edGlobals, retIdxTerm);
      if (areDefinitelyDisjoint(assertIdxVal, cIdxVal)) {
        rejectedVariantNames.add(vDef.name);
      }
    }
  }
  if (rejectedVariantNames.size > 0) {
    const allowedVariants = ed.variants.filter((v) => !rejectedVariantNames.has(v.name));
    if (allowedVariants.length === 0) {
      outChecks.push("false");
    } else {
      const allowedCases = allowedVariants
        .map((v) => `${getVariantGoName(ed, ed.name, ed.enumId, v.name, state.symMap)}${switchTpUse}`)
        .join(", ");
      outChecks.push(
        `func() bool { switch any(${expr}).(type) { case ${allowedCases}: return true; default: return false } }()`,
      );
    }
  }
  for (let rtaIdx = 0; rtaIdx < rtArgs.length; rtaIdx++) {
    const rta = rtArgs[rtaIdx]!;
    const expectedVal = enumVal.typeArgs[rta.pos];
    if (!expectedVal) continue;
    let expExpr: string;
    if (
      recExpectedParamNames !== undefined &&
      recSelf !== undefined &&
      recKey === specKey &&
      rtaIdx < recExpectedParamNames.length
    ) {
      expExpr = recExpectedParamNames[rtaIdx]!;
    } else {
      const expCore = quote(slots.length, expectedVal);
      if (mentionsAnyErasedSlotGo(expCore, slots)) {
        outChecks.push("false");
        continue;
      }
      expExpr = compileExpr(expCore, slots, state, localTypeNames);
    }
    const actExpr = `${expr}.${rta.methodName}()`;
    if (
      isErasedValue(expectedVal, state.enumDefs, slots.length) ||
      typeContainsErasedDistinctionGo(expectedVal, state.globals, state.enumDefs) ||
      valueContainsFuncGo(expectedVal, state.globals, state.enumDefs)
    ) {
      state.needsReflect = true;
      state.needsDecidableEq = true;
      outChecks.push(`_owlDecidableEq_${state.fileSlug}(${actExpr}, ${expExpr})`);
    } else if (rta.comparable) {
      outChecks.push(`(${actExpr} == ${expExpr})`);
    } else {
      state.needsReflect = true;
      outChecks.push(`reflect.DeepEqual(${actExpr}, ${expExpr})`);
    }
  }
}

function unfoldGoTypeAliasCore(
  term: CoreTerm,
  globals: GlobalEnv,
  depth = 0,
): CoreTerm {
  if (depth > 16) return term;
  if (term.tag === "Global") {
    const entry = resolveGlobalTerm(globals, term);
    if (entry?.tag === "TypeAlias" && entry.fullTerm) {
      return unfoldGoTypeAliasCore(entry.fullTerm, entry.moduleGlobals ?? globals, depth + 1);
    }
    return term;
  }
  if (term.tag === "App") {
    const { head, args } = flattenAppSpine(term);
    if (head.tag === "Global") {
      const entry = resolveGlobalTerm(globals, head);
      if (entry?.tag === "TypeAlias" && entry.fullTerm) {
        const reduced = betaReduceAliasEntry(entry, args);
        if (reduced) {
          return unfoldGoTypeAliasCore(reduced, entry.moduleGlobals ?? globals, depth + 1);
        }
      }
    }
  }
  return term;
}

function collectDependentIfChecksGo(
  coreTy: CoreTerm,
  slots: ReadonlyArray<CompileScopeSlot>,
  expr: string,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
  outChecks: string[],
): void {
  const unfolded = unfoldGoTypeAliasCore(coreTy, state.globals);
  if (unfolded.tag === "Match") {
    collectDependentMatchChecksGo(unfolded, slots, expr, state, localTypeNames, outChecks);
    return;
  }
  if (unfolded.tag !== "If") return;
  const condExpr = compileExpr(unfolded.cond, slots, state, localTypeNames, undefined, "bool");
  const prefixNbe = slots.map((sl) => sl.nbeVal);
  const branchCheck = (branchCore: CoreTerm): string => {
    let branchVal: Value;
    try {
      branchVal = evalCore(prefixNbe, state.globals, branchCore);
    } catch {
      return "return false";
    }
    return dependentValueCheckCodeGo(branchVal, expr, slots, state, localTypeNames);
  };
  const thenCheck = branchCheck(unfolded.thenBranch);
  const elseCheck = branchCheck(unfolded.elseBranch);
  outChecks.push(`func() bool {\nif ${condExpr} {\n${thenCheck}\n}\n${elseCheck}\n}()`);
}

function dependentValueCheckCodeGo(
  branchVal: Value,
  expr: string,
  slots: ReadonlyArray<CompileScopeSlot>,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
): string {
  if (
    branchVal.tag === "VSort" ||
    branchVal.tag === "VEqType" ||
    branchVal.tag === "VProof" ||
    isErasedValue(branchVal, state.enumDefs, slots.length)
  ) {
    return "return false";
  }
  const branchGoTy = renderValueToGoType(
    branchVal,
    localTypeNames,
    state.emittedDecls,
    state.enumDefs,
    slots.length,
    state.symMap,
    state.globals,
  );
  if (branchGoTy === "any" || branchGoTy === goSortTypeName()) {
    return "return false";
  }
  const vName = makeFreshLocal("_owlDyn", new Set(state.usedScopeNames), state.reservedGlobals);
  const lines: string[] = [
    `${vName}, _owlDynOk := any(${expr}).(${branchGoTy})`,
    "if !_owlDynOk { return false }",
    `_ = ${vName}`,
  ];
  const innerChecks: string[] = [];
  if (branchVal.tag === "VRecordType") {
    const innerState: EmitState = {
      ...state,
      usedScopeNames: new Set(state.usedScopeNames),
      usedLocals: new Set(),
    };
    collectRecordInvariantChecksGo(
      vName,
      vName,
      branchVal,
      slots,
      innerState,
      localTypeNames,
      innerChecks,
    );
    mergeFlags(state, innerState);
    for (const l of innerState.usedLocals) {
      if (state.usedScopeNames.has(l)) state.usedLocals.add(l);
    }
  } else if (branchVal.tag === "VEnumType") {
    const innerState: EmitState = {
      ...state,
      usedScopeNames: new Set(state.usedScopeNames),
      usedLocals: new Set(),
    };
    collectEnumChecksGo(vName, branchVal, slots, innerState, localTypeNames, innerChecks);
    mergeFlags(state, innerState);
    for (const l of innerState.usedLocals) {
      if (state.usedScopeNames.has(l)) state.usedLocals.add(l);
    }
  }
  if (innerChecks.length > 0) {
    lines.push(`if !(${innerChecks.join(" && ")}) { return false }`);
  }
  lines.push("return true");
  return lines.join("\n");
}

function collectDependentMatchChecksGo(
  matchTerm: Extract<CoreTerm, { tag: "Match" }>,
  slots: ReadonlyArray<CompileScopeSlot>,
  expr: string,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
  outChecks: string[],
): void {
  if (matchTerm.enumName === "Nat") {
    const zeroCase = matchTerm.cases.find((c) => c.variant === "Zero");
    const succCase = matchTerm.cases.find((c) => c.variant === "Succ");
    if (!zeroCase || !succCase) {
      outChecks.push("false");
      return;
    }
    const scrutExpr = compileExpr(matchTerm.scrutinee, slots, state, localTypeNames, undefined, "uint64");
    const nVar = makeFreshLocal("_owlDynN", new Set(state.usedScopeNames), state.reservedGlobals);
    state.usedScopeNames.add(nVar);
    let zeroVal: Value;
    try {
      zeroVal = evalCore(slots.map((s) => s.nbeVal), state.globals, zeroCase.body);
    } catch {
      outChecks.push("false");
      return;
    }
    const zeroCheck = dependentValueCheckCodeGo(zeroVal, expr, slots, state, localTypeNames);
    const kNameRaw = succCase.bindings[0] ?? "k";
    const kVar = makeFreshLocal(kNameRaw, new Set([...state.usedScopeNames, nVar]), state.reservedGlobals);
    state.usedScopeNames.add(kVar);
    const natTy: Value = { tag: "VPrimType", kind: "Nat" };
    const succSlot: CompileScopeSlot = {
      kind: "runtime",
      goExpr: kVar,
      rootLocal: kVar,
      nbeVal: makeNeutralVar(slots.length, kNameRaw, natTy),
      varType: natTy,
    };
    const succSlots = [...slots, succSlot];
    let succVal: Value;
    try {
      succVal = evalCore(succSlots.map((s) => s.nbeVal), state.globals, succCase.body);
    } catch {
      outChecks.push("false");
      return;
    }
    const succCheck = dependentValueCheckCodeGo(succVal, expr, succSlots, state, localTypeNames);
    outChecks.push(
      `func() bool { ${nVar} := ${scrutExpr}; if ${nVar} == 0 { ${zeroCheck} }; ${kVar} := ${nVar} - 1; _ = ${kVar}; ${succCheck} }()`,
    );
    return;
  }
  outChecks.push("false");
}

function collectRecordInvariantChecksGo(
  targetExpr: string,
  rootLocal: string,
  valTy: Value,
  baseSlots: ReadonlyArray<CompileScopeSlot>,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
  outChecks: string[],
  recSelf?: string,
): void {
  if (valTy.tag !== "VRecordType") return;
  const slots: CompileScopeSlot[] = [...baseSlots];
  const baseDepth = slots.length;
  const nbeEnv = [...valTy.env];
  const fieldGoNames = allocGoStructFieldNames(valTy.fields.map((f) => f.name));
  const recState: EmitState = { ...state, globals: valTy.globals };
  const funcFieldIndices: number[] = [];
  for (let i = 0; i < valTy.fields.length; i++) {
    const f = valTy.fields[i]!;
    const fVal = evalCore(nbeEnv, valTy.globals, f.ty);
    const isSort = f.ty.tag === "Sort" || fVal.tag === "VSort";
    const isErased = isErasedValue(fVal, state.enumDefs, baseDepth + i);
    const isProp = !isSort && (Boolean(f.isProp) || (fVal.tag !== "VPi" && isErased));
    const nv = makeNeutralVar(baseDepth + i, f.name, fVal);
    if (isProp) {
      const dependsOnCallback = funcFieldIndices.some((fi) => mentionsVarIndexGo(f.ty, i - 1 - fi));
      if (dependsOnCallback) {
        state.usedLocals.add(rootLocal);
        outChecks.push("false");
        nbeEnv.push(nv);
        slots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: fVal });
        continue;
      }
      const normProp = quote(baseDepth + i, fVal);
      const lowered = lowerPropTermToGoBool(normProp, slots, recState, localTypeNames);
      if (lowered) {
        state.usedLocals.add(rootLocal);
        mergeFlags(state, recState);
        outChecks.push(lowered);
      } else {
        state.usedLocals.add(rootLocal);
        outChecks.push("false");
      }
      nbeEnv.push(nv);
      slots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: fVal });
    } else if (isSort || isErased) {
      nbeEnv.push(nv);
      slots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: fVal });
    } else {
      const fieldExpr = `${targetExpr}.${fieldGoNames.get(f.name) ?? toGoExportedName(f.name)}`;
      if (fVal.tag === "VPi") {
        state.usedLocals.add(rootLocal);
        outChecks.push(`${fieldExpr} != nil`);
      }
      if (valueContainsFuncGo(fVal, valTy.globals, state.enumDefs)) funcFieldIndices.push(i);
      if (fVal.tag === "VNeutral") {
        const beforeDyn = outChecks.length;
        collectDependentIfChecksGo(f.ty, slots, fieldExpr, state, localTypeNames, outChecks);
        if (outChecks.length > beforeDyn) state.usedLocals.add(rootLocal);
      }
      if (fVal.tag === "VRecordType") {
        collectRecordInvariantChecksGo(fieldExpr, rootLocal, fVal, slots, state, localTypeNames, outChecks, recSelf);
      } else if (fVal.tag === "VEnumType") {
        collectEnumChecksGo(fieldExpr, fVal, slots, state, localTypeNames, outChecks, new Set(), recSelf);
      }
      nbeEnv.push(nv);
      slots.push({ kind: "runtime", goExpr: fieldExpr, rootLocal, nbeVal: nv, varType: fVal });
    }
  }
}

function collectParamDomainChecksGo(
  dataParams: ReadonlyArray<{
    readonly index: number;
    readonly goParam: string;
    readonly valTy: Value;
    readonly coreTy: CoreTerm;
  }>,
  recoveredImplicits: ReadonlyArray<{
    readonly paramIdx: number;
    readonly goLocal: string;
    readonly sourceParamIdx: number;
    readonly methodName: string;
    readonly offset: bigint;
  }>,
  paramIndexToGoName: ReadonlyMap<number, string>,
  paramSlots: ReadonlyArray<CompileScopeSlot>,
  state: EmitState,
  localTypeNames: ReadonlyMap<number, string>,
): string[] {
  const checks: string[] = [];

  // 1. Offset underflow checks on recovered Nat implicits (`Ix(n + 1n)` -> `src._owlTypeArg0() >= 1`)
  for (const ri of recoveredImplicits) {
    if (ri.offset > 0n) {
      const srcGo = paramIndexToGoName.get(ri.sourceParamIdx)!;
      state.usedLocals.add(srcGo);
      checks.push(`(${srcGo}.${ri.methodName}() >= uint64(${ri.offset.toString()}))`);
    }
  }

  for (const dp of dataParams) {
    const beforeCount = checks.length;
    const prefixSlots = paramSlots.slice(0, dp.index);
    // 2. Dependent record / refinement invariant checks (`type Pos = { n: Nat, p: n > 0n }`)
    if (dp.valTy.tag === "VRecordType") {
      collectRecordInvariantChecksGo(
        dp.goParam,
        dp.goParam,
        dp.valTy,
        prefixSlots,
        state,
        localTypeNames,
        checks,
      );
    } else if (dp.valTy.tag === "VEnumType") {
      // 3. Concrete / constrained index checks and proof-variant validation on enum params
      collectEnumChecksGo(dp.goParam, dp.valTy, prefixSlots, state, localTypeNames, checks);
    } else if (dp.valTy.tag === "VPi") {
      checks.push(`${dp.goParam} != nil`);
    } else if (dp.valTy.tag === "VNeutral") {
      const coreTag = unfoldGoTypeAliasCore(dp.coreTy, state.globals).tag;
      if (coreTag === "If" || coreTag === "Match") {
        collectDependentIfChecksGo(dp.coreTy, prefixSlots, dp.goParam, state, localTypeNames, checks);
      }
    }
    if (checks.length > beforeCount) {
      state.usedLocals.add(dp.goParam);
    }
  }

  return checks;
}

function emitFnGo(
  def: GlobalFnDef,
  emittedDecls: ReadonlySet<string>,
  reservedGlobals: ReadonlySet<string>,
  globalEnumDefs: ReadonlyMap<string, GlobalEnumDef>,
  fileSlug: string,
  sharedStateFlags: SharedGoFlags,
  symMap: GoSymbolMap,
): string[] {
  const fnGlobals = def.moduleGlobals ?? new Map<string, GlobalEntry>();
  const env: Value[] = [];
  const localTypeNames = new Map<number, string>();
  const typeParamNames: string[] = [];
  const usedScopeNames = new Set<string>();
  const classified = classifyFnParamsForGo(def, fnGlobals, globalEnumDefs);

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
    if (classified.sortSet.has(i)) {
      const tp = makeFreshTypeParamName(p.name, typeParamNames, reservedGlobals);
      typeParamNames.push(tp);
      localTypeNames.set(i, tp);
      const nv = makeNeutralVar(i, tp, domVal);
      env.push(nv);
      paramSlots.push({ kind: "typeParam", goExpr: tp, nbeVal: nv, varType: domVal });
    } else if (classified.propSet.has(i)) {
      propParams.push({ index: i, ty: p.ty });
      const nv = makeNeutralVar(i, p.name, domVal);
      env.push(nv);
      paramSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: domVal });
    } else if (p.implicit && classified.recoveredImplicits.has(i)) {
      const rec = classified.recoveredImplicits.get(i)!;
      const goLocal = makeFreshLocal(p.name, usedScopeNames, reservedGlobals);
      const nv = makeNeutralVar(i, p.name, domVal);
      env.push(nv);
      paramSlots.push({ kind: "runtime", goExpr: goLocal, rootLocal: goLocal, nbeVal: nv, varType: domVal });
      recoveredImplicits.push({
        paramIdx: i,
        goLocal,
        sourceParamIdx: rec.sourceParamIdx,
        methodName: rec.methodName,
        offset: rec.offset,
      });
    } else if ((p.implicit && !classified.promotedImplicits.has(i)) || isErasedValue(domVal, globalEnumDefs, i)) {
      const nv = makeNeutralVar(i, p.name, domVal);
      env.push(nv);
      paramSlots.push({ kind: "erased", goExpr: goSortEmptyValue(), nbeVal: nv, varType: domVal });
    } else {
      const goParam = makeFreshLocal(p.name, usedScopeNames, reservedGlobals);
      const goTy = renderCoreToGoType(
        p.ty,
        env,
        localTypeNames,
        emittedDecls,
        fnGlobals,
        globalEnumDefs,
        symMap,
      );
      const nv = makeNeutralVar(i, p.name, domVal);
      env.push(nv);
      paramSlots.push({
        kind: "runtime",
        goExpr: goParam,
        rootLocal: goParam,
        nbeVal: nv,
        varType: domVal,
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

  let propDependsOnCallback = false;
  for (const pp of propParams) {
    for (let j = 0; j < pp.index; j++) {
      const slot = paramSlots[j]!;
      if (
        (slot.varType.tag === "VPi" ||
          slot.varType.tag === "VRecordType" ||
          slot.varType.tag === "VEnumType") &&
        !isErasedValue(slot.varType, globalEnumDefs, j) &&
        containsRuntimeCallbackGo(slot.varType, fnGlobals, globalEnumDefs) &&
        mentionsVarIndexGo(pp.ty, pp.index - 1 - j)
      ) {
        propDependsOnCallback = true;
        break;
      }
    }
    if (propDependsOnCallback) break;
  }

  const retVal = evalCore(env, fnGlobals, def.retType);
  if (retVal.tag === "VSort" || isErasedValue(retVal, globalEnumDefs, env.length)) {
    return [];
  }

  const retGo = renderCoreToGoType(
    def.retType,
    env,
    localTypeNames,
    emittedDecls,
    fnGlobals,
    globalEnumDefs,
    symMap,
  );
  const goName = getDeclGoName(def, symMap);
  const internalName = getFnInternalGoName(def, symMap);
  const tpDecl = typeParamNames.length > 0 ? `[${typeParamNames.map((t) => `${t} any`).join(", ")}]` : "";
  const tpUse = typeParamNames.length > 0 ? `[${typeParamNames.join(", ")}]` : "";

  const emitState: EmitState = {
    ...makeEmptyFlags(),
    fileSlug,
    globals: fnGlobals,
    enumDefs: globalEnumDefs,
    emittedDecls,
    symMap,
    reservedGlobals,
    usedScopeNames,
    usedLocals: new Set(),
  };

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
      if (activeGoIntMode === "big") {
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
  const recoverySourceParams = Array.from(new Set(recoveredImplicits.map((ri) => ri.sourceParamIdx)));
  const nilGuardPanicLines = recoverySourceParams.map((srcIdx) => {
    const srcGo = paramIndexToGoName.get(srcIdx)!;
    return `\tif ${srcGo} == nil {\n\t\tpanic("[Owl Runtime Guard] nil argument to ${goName}")\n\t}`;
  });
  const finalBodyLines = [...nilGuardPanicLines, ...recoveredPrelude, ...bodyLines];
  for (const dp of dataParams) {
    if (!emitState.usedLocals.has(dp.goParam)) {
      finalBodyLines.unshift(`\t_ = ${dp.goParam}`);
    }
  }

  const paramSig = dataParams.map((dp) => `${dp.goParam} ${dp.goTy}`).join(", ");
  const lines: string[] = [];

  if (propParams.length === 0) {
    const domState: EmitState = {
      ...emitState,
      usedScopeNames: new Set(usedScopeNames),
      usedLocals: new Set(),
    };
    const domainChecks = collectParamDomainChecksGo(
      dataParams,
      recoveredImplicits,
      paramIndexToGoName,
      paramSlots,
      domState,
      localTypeNames,
    );
    mergeFlags(emitState, domState);

    const domRecPrelude: string[] = [];
    for (const ri of recoveredImplicits) {
      if (!domState.usedLocals.has(ri.goLocal) || emitState.usedLocals.has(ri.goLocal)) continue;
      const srcGo = paramIndexToGoName.get(ri.sourceParamIdx)!;
      domState.usedLocals.add(srcGo);
      if (ri.offset > 0n) {
        if (activeGoIntMode === "big") {
          emitState.needsBigMath = true;
          domRecPrelude.push(
            `\t${ri.goLocal} := _owlBigNatSub_${fileSlug}(${srcGo}.${ri.methodName}(), big.NewInt(${ri.offset}))`,
          );
        } else {
          emitState.needsNatSub = true;
          domRecPrelude.push(
            `\t${ri.goLocal} := _owlNatSub_${fileSlug}(${srcGo}.${ri.methodName}(), uint64(${ri.offset}))`,
          );
        }
      } else {
        domRecPrelude.push(`\t${ri.goLocal} := ${srcGo}.${ri.methodName}()`);
      }
    }

    const publicBodyLines = [...nilGuardPanicLines, ...recoveredPrelude, ...domRecPrelude];
    if (domainChecks.length > 0) {
      publicBodyLines.push(`\tif !(${domainChecks.join(" && ")}) {`);
      publicBodyLines.push(
        `\t\tpanic(${JSON.stringify(`[Owl Runtime Guard] argument invariant failed for ${goName}`)})`,
      );
      publicBodyLines.push("\t}");
    }
    publicBodyLines.push(...bodyLines);
    for (const dp of dataParams) {
      if (!emitState.usedLocals.has(dp.goParam) && !domState.usedLocals.has(dp.goParam)) {
        publicBodyLines.unshift(`\t_ = ${dp.goParam}`);
      }
    }

    lines.push(`func ${goName}${tpDecl}(${paramSig}) ${retGo} {`);
    lines.push(...publicBodyLines);
    lines.push("}");
  } else {
    // 1. Unexported verified kernel implementation (called directly between verified Owl functions)
    lines.push(`func ${internalName}${tpDecl}(${paramSig}) ${retGo} {`);
    lines.push(...finalBodyLines);
    lines.push("}");
    lines.push("");

    // 2. Argument-bound zero-forgery proof token struct with function-unique brand & unexported snapshot fields
    const proofName = `${goName}Proof`;
    const brandField = `_owlBrand_${toGoPrivateName(goName)}`;
    lines.push(`type ${proofName}${tpDecl} struct {`);
    lines.push(`\t${brandField} [0]struct{}`);
    lines.push("\t_owlVerifiedByKernel bool");
    for (const dp of dataParams) {
      lines.push(`\t${dp.proofField} ${dp.goTy}`);
    }
    lines.push("}");
    lines.push("");

    // Compile decidable Prop checks + domain checks for both Check<Fn> and runtime defense-in-depth inside <Fn>
    const propState: EmitState = {
      ...emitState,
      usedScopeNames: new Set(usedScopeNames),
      usedLocals: new Set(),
    };
    const domainChecks = collectParamDomainChecksGo(
      dataParams,
      recoveredImplicits,
      paramIndexToGoName,
      paramSlots,
      propState,
      localTypeNames,
    );
    const boolChecks: string[] = [...domainChecks];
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
      } else {
        boolChecks.push(lowered);
      }
    }

    const nilGuardFalseLines = recoverySourceParams.map((srcIdx) => {
      const srcGo = paramIndexToGoName.get(srcIdx)!;
      return `\tif ${srcGo} == nil {\n\t\treturn ${proofName}${tpUse}{}, false\n\t}`;
    });
    const propRecoveredPrelude: string[] = [];
    for (const ri of recoveredImplicits) {
      if (!propState.usedLocals.has(ri.goLocal)) continue;
      const srcGo = paramIndexToGoName.get(ri.sourceParamIdx)!;
      propState.usedLocals.add(srcGo);
      if (ri.offset > 0n) {
        if (activeGoIntMode === "big") {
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
    const prfParam = makeFreshLocal(
      "prf",
      new Set([...dataParams.map((d) => d.goParam), ...usedScopeNames]),
      reservedGlobals,
    );
    const gatedParams = paramSig ? `${paramSig}, ${prfParam} ${proofName}${tpUse}` : `${prfParam} ${proofName}${tpUse}`;
    lines.push(`func ${goName}${tpDecl}(${gatedParams}) ${retGo} {`);
    if (nilGuardPanicLines.length > 0) {
      lines.push(...nilGuardPanicLines);
    }
    const mismatchConds: string[] = [`!${prfParam}._owlVerifiedByKernel`];
    if (propDependsOnCallback) {
      mismatchConds.unshift("true");
    }
    const natValidConds: string[] = [];
    for (const dp of dataParams) {
      if (activeGoIntMode === "big" && dp.valTy.tag === "VPrimType" && dp.valTy.kind === "Nat") {
        emitState.needsBigMath = true;
        propState.needsBigMath = true;
        natValidConds.push(`_owlBigValidNat_${fileSlug}(${dp.goParam})`);
        mismatchConds.push(`!_owlBigValidNat_${fileSlug}(${dp.goParam})`);
      }
      if (
        activeGoIntMode === "big" &&
        dp.valTy.tag === "VPrimType" &&
        (dp.valTy.kind === "Nat" || dp.valTy.kind === "Int")
      ) {
        emitState.needsBigMath = true;
        mismatchConds.push(`_owlBigCmp_${fileSlug}(${prfParam}.${dp.proofField}, ${dp.goParam}) != 0`);
      } else if (isComparableValue(dp.valTy, fnGlobals, globalEnumDefs)) {
        mismatchConds.push(`${prfParam}.${dp.proofField} != ${dp.goParam}`);
      } else if (valueContainsFuncGo(dp.valTy, fnGlobals, globalEnumDefs)) {
        emitState.needsReflect = true;
        emitState.needsFuncSafeEqual = true;
        mismatchConds.push(`!_owlEqual_${fileSlug}(${prfParam}.${dp.proofField}, ${dp.goParam})`);
      } else if (activeGoIntMode === "big") {
        emitState.needsBigDeepEqual = true;
        mismatchConds.push(`!_owlBigDeepEqual_${fileSlug}(${prfParam}.${dp.proofField}, ${dp.goParam})`);
      } else {
        emitState.needsReflect = true;
        mismatchConds.push(`!reflect.DeepEqual(${prfParam}.${dp.proofField}, ${dp.goParam})`);
      }
    }
    if (boolChecks.length > 0) {
      mergeFlags(emitState, propState);
      lines.push(...propRecoveredPrelude);
      mismatchConds.push(`!(${boolChecks.join(" && ")})`);
    }
    lines.push(`\tif ${mismatchConds.join(" || ")} {`);
    const panicMsg = allDecidable
      ? `[Owl Runtime Guard] invalid or mismatched ${proofName}; call Check${goName} or Try${goName}`
      : `[Owl Runtime Guard] invalid or mismatched ${proofName}`;
    lines.push(`\t\tpanic(${JSON.stringify(panicMsg)})`);
    lines.push("\t}");
    lines.push(`\treturn ${internalName}${tpUse}(${dataParams.map((d) => d.goParam).join(", ")})`);
    lines.push("}");

    if (allDecidable) {
      mergeFlags(emitState, propState);

      lines.push("");
      lines.push(`func Check${goName}${tpDecl}(${paramSig}) (${proofName}${tpUse}, bool) {`);
      if (propDependsOnCallback) {
        lines.push(...nilGuardFalseLines);
        for (const dp of dataParams) {
          lines.push(`\t_ = ${dp.goParam}`);
        }
        lines.push(`\treturn ${proofName}${tpUse}{}, false`);
        lines.push("}");
      } else {
        lines.push(...nilGuardFalseLines);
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
              activeGoIntMode === "big" &&
              d.valTy.tag === "VPrimType" &&
              (d.valTy.kind === "Nat" || d.valTy.kind === "Int")
            ) {
              emitState.needsBigMath = true;
              return `${d.proofField}: _owlBigClone_${fileSlug}(${d.goParam})`;
            }
            if (activeGoIntMode === "big" && !isComparableValue(d.valTy, fnGlobals, globalEnumDefs)) {
              emitState.needsBigDeepEqual = true;
              return `${d.proofField}: _owlBigCloneAny_${fileSlug}(${d.goParam})`;
            }
            const comparable = isComparableValue(d.valTy, fnGlobals, globalEnumDefs);
            if (!comparable) {
              emitState.needsArgClone = true;
              emitState.needsReflect = true;
            }
            return `${d.proofField}: ${comparable ? d.goParam : `_owlClone_${fileSlug}(${d.goParam})`}`;
          }),
        ];
        lines.push(`\treturn ${proofName}${tpUse}{${fieldInits.join(", ")}}, true`);
        lines.push("}");
      }

      lines.push("");
      const usedTryLocals = new Set([...dataParams.map((d) => d.goParam), ...usedScopeNames]);
      const tryPrf = makeFreshLocal("prf", usedTryLocals, reservedGlobals);
      const tryOk = makeFreshLocal("ok", usedTryLocals, reservedGlobals);
      lines.push(`func Try${goName}${tpDecl}(${paramSig}) (${retGo}, bool) {`);
      const callArgs = dataParams.map((d) => d.goParam).join(", ");
      lines.push(`\t${tryPrf}, ${tryOk} := Check${goName}${tpUse}(${callArgs})`);
      lines.push(`\tif !${tryOk} {`);
      lines.push(`\t\tvar zero ${retGo}`);
      lines.push("\t\treturn zero, false");
      lines.push("\t}");
      lines.push(`\treturn ${goName}${tpUse}(${callArgs ? `${callArgs}, ${tryPrf}` : tryPrf}), true`);
      lines.push("}");
    }
  }

  mergeFlags(sharedStateFlags, emitState);
  return lines;
}

function buildGoSymbolMap(
  collected: CollectedDecls,
  emittedDecls: ReadonlySet<string>,
  reservedGlobals: Set<string>,
  externalGoNames?: ReadonlyMap<string, GoNameBinding>,
): GoSymbolMap {
  const declGoNames = new Map<GlobalEntry, string>();
  const declGoNamesByCanonKey = new Map<string, string>();
  const fnInternalNames = new Map<GlobalFnDef, string>();
  const fnInternalNamesByCanonKey = new Map<string, string>();
  const enumGoNamesById = new Map<string, string>();
  const variantFallbackIdxFields = new Map<string, Map<number, string>>();
  const variantGoNames = new Map<string, string>();
  const externalReservedNames = new Set<string>();
  const registerEnumVariants = (
    ed: GlobalEnumDef,
    goName: string,
    record?: Set<string>,
    presetVariantNames?: ReadonlyMap<string, string>,
  ): void => {
    const usedSuffixes = new Set<string>();
    const namesForVariant = (suffix: string): string[] => {
      const vn = `${goName}${suffix}`;
      return [vn, `New${vn}`, `${vn}Proof`, `CheckNew${vn}`, `TryNew${vn}`];
    };
    const reserveVn = (vn: string): void => {
      for (const nm of [vn, `New${vn}`, `${vn}Proof`, `CheckNew${vn}`, `TryNew${vn}`]) {
        reservedGlobals.add(nm);
        record?.add(nm);
      }
    };
    for (const v of ed.variants) {
      const preset = presetVariantNames?.get(v.name);
      if (preset) {
        variantGoNames.set(`${ed.enumId ?? ed.name}::${v.name}`, preset);
        reserveVn(preset);
        continue;
      }
      const baseName = toGoExportedName(v.name);
      let suffix = baseName;
      let idx = 1;
      const collides = (cand: string): boolean =>
        usedSuffixes.has(cand) ||
        namesForVariant(cand).some((nm) => reservedGlobals.has(nm) || Boolean(record?.has(nm)));
      while (collides(suffix)) {
        suffix = `${baseName}_${idx}`;
        idx += 1;
      }
      usedSuffixes.add(suffix);
      const vn = `${goName}${suffix}`;
      variantGoNames.set(`${ed.enumId ?? ed.name}::${v.name}`, vn);
      reserveVn(vn);
    }
  };
  const emittedEntries = new Set<GlobalEntry>(collected.allKnownEntries);
  const recordAliasNames = new Set<string>();

  const allocExported = (
    preferredRaw: string,
    withProofHelpers = false,
    extraCollisionCheck?: (candidate: string) => boolean,
  ): string => {
    const base = toGoExportedName(preferredRaw);
    let candidate = base;
    let idx = 1;
    const collides = (c: string): boolean => {
      if (reservedGlobals.has(c) || GO_KEYWORDS.has(c)) return true;
      if (withProofHelpers) {
        if (
          reservedGlobals.has(`Check${c}`) ||
          reservedGlobals.has(`Try${c}`) ||
          reservedGlobals.has(`${c}Proof`)
        ) {
          return true;
        }
      }
      if (extraCollisionCheck && extraCollisionCheck(c)) {
        return true;
      }
      return false;
    };
    while (collides(candidate)) {
      candidate = `${base}_${idx}`;
      idx += 1;
    }
    reservedGlobals.add(candidate);
    if (withProofHelpers) {
      reservedGlobals.add(`Check${candidate}`);
      reservedGlobals.add(`Try${candidate}`);
      reservedGlobals.add(`${candidate}Proof`);
    }
    return candidate;
  };

  const allocPrivate = (preferredRaw: string): string => {
    const base = `_owl_${toGoPrivateName(preferredRaw)}`;
    let candidate = base;
    let idx = 1;
    while (reservedGlobals.has(candidate) || GO_KEYWORDS.has(candidate)) {
      candidate = `${base}_${idx}`;
      idx += 1;
    }
    reservedGlobals.add(candidate);
    return candidate;
  };

  const fnNeedsProof = (fn: GlobalFnDef): boolean => {
    const fnG = fn.moduleGlobals ?? collected.globals;
    return classifyFnParamsForGo(fn, fnG, collected.enumDefs).propParamIndices.length > 0;
  };

  // Allocate names for local declarations before imported dependencies, types/enums before fns,
  // and plain fns before proof-guarded fns so `Check<Fn>` never collides with an explicit `fn check<Fn>()`!
  const orderedForNaming = [
    ...collected.emitEntries.filter((e) => collected.localDeclaredEntries.has(e) && (e.tag === "TypeAlias" || e.tag === "Enum")),
    ...collected.emitEntries.filter((e) => !collected.localDeclaredEntries.has(e) && (e.tag === "TypeAlias" || e.tag === "Enum")),
    ...collected.emitEntries.filter((e): e is GlobalFnDef => collected.localDeclaredEntries.has(e) && e.tag === "Fn" && !fnNeedsProof(e)),
    ...collected.emitEntries.filter((e): e is GlobalFnDef => !collected.localDeclaredEntries.has(e) && e.tag === "Fn" && !fnNeedsProof(e)),
    ...collected.emitEntries.filter((e): e is GlobalFnDef => collected.localDeclaredEntries.has(e) && e.tag === "Fn" && fnNeedsProof(e)),
    ...collected.emitEntries.filter((e): e is GlobalFnDef => !collected.localDeclaredEntries.has(e) && e.tag === "Fn" && fnNeedsProof(e)),
  ];

  for (const entry of orderedForNaming) {
    if (entry.tag === "Enum" && isPropEnumDefGo(entry)) {
      continue;
    }
    if (entry.tag === "TypeAlias" && entry.value.tag === "VSort") {
      continue;
    }
    if (entry.tag === "TypeAlias" && isTransparentGenericAliasGo(entry)) {
      continue;
    }
    if (entry.tag === "Fn" && fnHasErasedReturn(entry, entry.moduleGlobals ?? collected.globals, collected.enumDefs)) {
      continue;
    }
    const hasProof = entry.tag === "Fn" && fnNeedsProof(entry);
    const baseConflict =
      reservedGlobals.has(toGoExportedName(entry.name)) ||
      (hasProof &&
        (reservedGlobals.has(`Check${toGoExportedName(entry.name)}`) ||
          reservedGlobals.has(`Try${toGoExportedName(entry.name)}`) ||
          reservedGlobals.has(`${toGoExportedName(entry.name)}Proof`)));
    const preferred =
      baseConflict && collected.aliasHints.has(entry)
        ? collected.aliasHints.get(entry)!
        : entry.name;
    const variantCollisionCheck =
      entry.tag === "Enum"
        ? (candidate: string): boolean => {
            for (const v of entry.variants) {
              const vn = `${candidate}${toGoExportedName(v.name)}`;
              if (
                reservedGlobals.has(vn) ||
                reservedGlobals.has(`New${vn}`) ||
                reservedGlobals.has(`${vn}Proof`) ||
                reservedGlobals.has(`CheckNew${vn}`) ||
                reservedGlobals.has(`TryNew${vn}`)
              ) {
                return true;
              }
            }
            return false;
          }
        : undefined;
    const goName = allocExported(preferred, hasProof, variantCollisionCheck);
    declGoNames.set(entry, goName);
    declGoNamesByCanonKey.set(entryCanonicalKey(entry), goName);

    if (entry.tag === "Enum") {
      if (entry.enumId) {
        enumGoNamesById.set(entry.enumId, goName);
      }
      registerEnumVariants(entry, goName);
      const fb = computeVariantFallbackIdxFields(
        entry,
        entry.moduleGlobals ?? collected.globals,
        collected.enumDefs,
        emittedDecls,
      );
      for (const [vk, vm] of fb) {
        variantFallbackIdxFields.set(vk, vm);
      }
    } else if (entry.tag === "Fn") {
      const internalName = allocPrivate(preferred);
      fnInternalNames.set(entry, internalName);
      fnInternalNamesByCanonKey.set(entryCanonicalKey(entry), internalName);
    } else if (entry.tag === "TypeAlias") {
      if (entry.value.tag === "VRecordType") {
        recordAliasNames.add(goName);
      }
    }
  }

  // Also register external same-package entries under their standard Go names
  for (const entry of collected.allKnownEntries) {
    if (declGoNames.has(entry)) continue;
    if (entry.tag === "TypeAlias" && isTransparentGenericAliasGo(entry)) continue;
    const canon = entryCanonicalKey(entry);
    const existingName = declGoNamesByCanonKey.get(canon);
    if (existingName) {
      declGoNames.set(entry, existingName);
      if (entry.tag === "Enum" && entry.enumId) {
        enumGoNamesById.set(entry.enumId, existingName);
      } else if (entry.tag === "Fn") {
        const extInternal = fnInternalNamesByCanonKey.get(canon);
        if (extInternal) fnInternalNames.set(entry, extInternal);
      }
      continue;
    }
    const extBinding = externalGoNames?.get(canon) ?? externalGoNames?.get(entry.name);
    const goName = extBinding?.goName ?? toGoExportedName(entry.name);
    declGoNames.set(entry, goName);
    declGoNamesByCanonKey.set(canon, goName);
    if (entry.tag === "Enum") {
      if (entry.enumId) {
        enumGoNamesById.set(entry.enumId, goName);
      }
      registerEnumVariants(entry, goName, externalReservedNames, extBinding?.variantNames);
      const fb = computeVariantFallbackIdxFields(
        entry,
        entry.moduleGlobals ?? collected.globals,
        collected.enumDefs,
        emittedDecls,
      );
      for (const [vk, vm] of fb) {
        if (!variantFallbackIdxFields.has(vk)) {
          variantFallbackIdxFields.set(vk, vm);
        }
      }
    } else if (entry.tag === "Fn") {
      const internalName = extBinding?.internalName ?? `_owl_${toGoPrivateName(entry.name)}`;
      fnInternalNames.set(entry, internalName);
      fnInternalNamesByCanonKey.set(canon, internalName);
      externalReservedNames.add(internalName);
    } else if (entry.tag === "TypeAlias" && entry.value.tag === "VRecordType") {
      recordAliasNames.add(goName);
    }
    reservedGlobals.add(goName);
    externalReservedNames.add(goName);
  }

  return {
    declGoNames,
    declGoNamesByCanonKey,
    fnInternalNames,
    fnInternalNamesByCanonKey,
    enumGoNamesById,
    variantFallbackIdxFields,
    variantGoNames,
    externalReservedNames,
    emittedEntries,
    recordAliasNames,
  };
}

export function generateGoFromPrograms(
  programs: ReadonlyArray<CheckedProgram>,
  options?: GenerateGoOptions,
): string {
  const pkgName = sanitizeGoPackageIdent(options?.packageName ?? "owlgen");
  activeGoIntMode = options?.intMode ?? "fixed";
  const baseFileSlug = (options?.fileSlug ?? sanitizeFileSlug(options?.sourceName ?? "owl")).replace(
    /[^A-Za-z0-9_]/g,
    "_",
  );
  const externalSamePkgNames = options?.externalSamePkgNames ?? new Set<string>();
  const reservedSamePkgNames = options?.reservedSamePkgNames ?? externalSamePkgNames;
  const userReservedGoNames = new Set<string>();
  for (const ext of reservedSamePkgNames) {
    if (ext.startsWith(GO_SYMBOL_META_PREFIX)) continue;
    const simple = ext.includes("::") ? ext.slice(ext.lastIndexOf("::") + 2) : ext;
    userReservedGoNames.add(simple);
    if (GO_IDENT_RE.test(simple)) userReservedGoNames.add(simple);
  }
  let fileSlug = baseFileSlug;
  let slugSuffix = 0;
  while (GO_HELPER_PREFIXES.some((prefix) => userReservedGoNames.has(`${prefix}_${fileSlug}`))) {
    slugSuffix += 1;
    fileSlug = `${baseFileSlug}_${slugSuffix}`;
  }
  activeGoFileSlug = fileSlug;
  const collected = collectMergedProgramDecls(programs, externalSamePkgNames);
  if (programs.length === 1) {
    validateIntraModuleGoCollisions(collected, pkgName, collected.enumDefs);
  }

  const emittedDecls = new Set<string>();
  for (const e of collected.emitEntries) {
    emittedDecls.add(e.name);
    emittedDecls.add(entryCanonicalKey(e));
  }
  for (const ext of externalSamePkgNames) {
    if (ext.startsWith(GO_SYMBOL_META_PREFIX)) continue;
    emittedDecls.add(ext);
  }

  const reservedGlobals = new Set<string>();
  for (const ext of reservedSamePkgNames) {
    if (ext.startsWith(GO_SYMBOL_META_PREFIX)) continue;
    const simpleName = ext.includes("::") ? ext.slice(ext.lastIndexOf("::") + 2) : ext;
    const exp = toGoExportedName(simpleName);
    reservedGlobals.add(exp);
    if (GO_IDENT_RE.test(simpleName)) reservedGlobals.add(simpleName);
  }
  for (const prefix of GO_HELPER_PREFIXES) {
    reservedGlobals.add(`${prefix}_${fileSlug}`);
  }
  const reservedBeforeBuild = new Set(reservedGlobals);
  const symMap = buildGoSymbolMap(
    collected,
    emittedDecls,
    reservedGlobals,
    options?.externalSamePkgGoNames,
  );

  const sharedFlags: SharedGoFlags = makeEmptyFlags();

  const declChunks: string[][] = [];
  for (const entry of collected.emitEntries) {
    if (entry.tag === "TypeAlias") {
      const lines = emitTypeAliasGo(
        entry,
        emittedDecls,
        entry.moduleGlobals ?? collected.globals,
        collected.enumDefs,
        reservedGlobals,
        sharedFlags,
        fileSlug,
        symMap,
      );
      if (lines.length > 0) declChunks.push(lines);
    } else if (entry.tag === "Enum") {
      const lines = emitEnumGo(
        entry,
        emittedDecls,
        entry.moduleGlobals ?? collected.globals,
        collected.enumDefs,
        fileSlug,
        reservedGlobals,
        sharedFlags,
        symMap,
      );
      if (lines.length > 0) declChunks.push(lines);
    } else if (entry.tag === "Fn") {
      const lines = emitFnGo(
        entry,
        emittedDecls,
        reservedGlobals,
        collected.enumDefs,
        fileSlug,
        sharedFlags,
        symMap,
      );
      if (lines.length > 0) declChunks.push(lines);
    }
  }

  if (options?.symbolSink) {
    const names = new Set<string>();
    for (const n of reservedGlobals) {
      if (!reservedBeforeBuild.has(n) && !symMap.externalReservedNames.has(n)) names.add(n);
    }
    const entries = new Map<string, GoNameBinding>();
    for (const entry of collected.emitEntries) {
      if (entry.tag === "Law") continue;
      if (entry.tag === "Enum" && isPropEnumDefGo(entry)) continue;
      if (entry.tag === "TypeAlias" && entry.value.tag === "VSort") continue;
      if (entry.tag === "TypeAlias" && isTransparentGenericAliasGo(entry)) continue;
      if (entry.tag === "Fn" && fnHasErasedReturn(entry, entry.moduleGlobals ?? collected.globals, collected.enumDefs)) {
        continue;
      }
      const goName = getDeclGoName(entry, symMap);
      let variantNames: Map<string, string> | undefined;
      if (entry.tag === "Enum") {
        variantNames = new Map<string, string>();
        for (const v of entry.variants) {
          variantNames.set(
            v.name,
            getVariantGoName(entry, entry.name, entry.enumId, v.name, symMap),
          );
        }
      }
      const binding: GoNameBinding =
        entry.tag === "Fn"
          ? { goName, internalName: getFnInternalGoName(entry, symMap) }
          : variantNames
            ? { goName, variantNames }
            : { goName };
      entries.set(entryCanonicalKey(entry), binding);
      if (!entries.has(entry.name)) entries.set(entry.name, binding);
    }
    options.symbolSink.names = names;
    options.symbolSink.entries = entries;
  }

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
  if (options?.buildConstraints && options.buildConstraints.length > 0) {
    headerLines.push(...options.buildConstraints);
  }
  headerLines.push("");
  headerLines.push(`package ${pkgName}`);

  const usedImportAliases = new Set<string>();
  const allocImportAlias = (base: string): string => {
    let candidate = base;
    let idx = 1;
    while (
      GO_KEYWORDS.has(candidate) ||
      reservedGlobals.has(candidate) ||
      usedImportAliases.has(candidate)
    ) {
      candidate = idx === 1 ? `${base}_owl` : `${base}_owl${idx}`;
      idx += 1;
    }
    usedImportAliases.add(candidate);
    return candidate;
  };
  const bitsAlias = sharedFlags.needsNatAdd || sharedFlags.needsNatMul ? allocImportAlias("bits") : "bits";
  const bigAlias =
    sharedFlags.needsBigMath || sharedFlags.needsBigDeepEqual ? allocImportAlias("big") : "big";
  const reflectAlias =
    sharedFlags.needsReflect || sharedFlags.needsBigDeepEqual ? allocImportAlias("reflect") : "reflect";
  const unsafeAlias = sharedFlags.needsArgClone ? allocImportAlias("unsafe") : "unsafe";
  const imports: string[] = [];
  if (sharedFlags.needsBigMath || sharedFlags.needsBigDeepEqual) {
    imports.push(bigAlias === "big" ? '"math/big"' : `${bigAlias} "math/big"`);
  }
  if (sharedFlags.needsNatAdd || sharedFlags.needsNatMul) {
    imports.push(bitsAlias === "bits" ? '"math/bits"' : `${bitsAlias} "math/bits"`);
  }
  if (sharedFlags.needsReflect || sharedFlags.needsBigDeepEqual) {
    imports.push(reflectAlias === "reflect" ? '"reflect"' : `${reflectAlias} "reflect"`);
  }
  if (sharedFlags.needsArgClone) {
    imports.push(unsafeAlias === "unsafe" ? '"unsafe"' : `${unsafeAlias} "unsafe"`);
  }
  if (imports.length > 0) {
    headerLines.push("");
    for (const imp of imports) {
      headerLines.push(`import ${imp}`);
    }
  }

  if (sharedFlags.needsArgClone) {
    const slug = fileSlug;
    headerLines.push("");
    headerLines.push(
      `type _owlCloneKey_${slug} struct {`,
      "\ttyp reflect.Type",
      "\tptr uintptr",
      "\tlen int",
      "}",
      "",
      `func _owlCloneVal_${slug}(v reflect.Value, seen map[_owlCloneKey_${slug}]reflect.Value) reflect.Value {`,
      "\tif !v.IsValid() {",
      "\t\treturn v",
      "\t}",
      "\tswitch v.Kind() {",
      "\tcase reflect.Interface:",
      "\t\tif v.IsNil() {",
      "\t\t\treturn reflect.Zero(v.Type())",
      "\t\t}",
      `\t\tinner := _owlCloneVal_${slug}(v.Elem(), seen)`,
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tout.Set(inner)",
      "\t\treturn out",
      "\tcase reflect.Slice:",
      "\t\tif v.IsNil() {",
      "\t\t\treturn reflect.Zero(v.Type())",
      "\t\t}",
      "\t\tif v.Len() == 0 {",
      "\t\t\treturn reflect.MakeSlice(v.Type(), 0, 0)",
      "\t\t}",
      `\t\tkey := _owlCloneKey_${slug}{typ: v.Type(), ptr: uintptr(v.UnsafePointer()), len: v.Len()}`,
      "\t\tif prev, ok := seen[key]; ok {",
      "\t\t\treturn prev",
      "\t\t}",
      "\t\tout := reflect.MakeSlice(v.Type(), v.Len(), v.Len())",
      "\t\tseen[key] = out",
      "\t\tfor i := 0; i < v.Len(); i++ {",
      `\t\t\tout.Index(i).Set(_owlCloneVal_${slug}(v.Index(i), seen))`,
      "\t\t}",
      "\t\treturn out",
      "\tcase reflect.Array:",
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tfor i := 0; i < v.Len(); i++ {",
      `\t\t\tout.Index(i).Set(_owlCloneVal_${slug}(v.Index(i), seen))`,
      "\t\t}",
      "\t\treturn out",
      "\tcase reflect.Map:",
      "\t\tif v.IsNil() {",
      "\t\t\treturn reflect.Zero(v.Type())",
      "\t\t}",
      `\t\tkey := _owlCloneKey_${slug}{typ: v.Type(), ptr: uintptr(v.UnsafePointer()), len: 0}`,
      "\t\tif prev, ok := seen[key]; ok {",
      "\t\t\treturn prev",
      "\t\t}",
      "\t\tout := reflect.MakeMapWithSize(v.Type(), v.Len())",
      "\t\tseen[key] = out",
      "\t\titer := v.MapRange()",
      "\t\tfor iter.Next() {",
      `\t\t\tout.SetMapIndex(iter.Key(), _owlCloneVal_${slug}(iter.Value(), seen))`,
      "\t\t}",
      "\t\treturn out",
      "\tcase reflect.Pointer:",
      "\t\tif v.IsNil() {",
      "\t\t\treturn reflect.Zero(v.Type())",
      "\t\t}",
      `\t\tkey := _owlCloneKey_${slug}{typ: v.Type(), ptr: uintptr(v.UnsafePointer()), len: 0}`,
      "\t\tif prev, ok := seen[key]; ok {",
      "\t\t\treturn prev",
      "\t\t}",
      "\t\tbase := reflect.New(v.Type().Elem())",
      "\t\tout := base.Convert(v.Type())",
      "\t\tseen[key] = out",
      `\t\tbase.Elem().Set(_owlCloneVal_${slug}(v.Elem(), seen))`,
      "\t\treturn out",
      "\tcase reflect.Struct:",
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tfor i := 0; i < v.NumField(); i++ {",
      `\t\t\tcloned := _owlCloneVal_${slug}(v.Field(i), seen)`,
      "\t\t\tsettable := reflect.NewAt(out.Field(i).Type(), unsafe.Pointer(out.Field(i).UnsafeAddr())).Elem()",
      "\t\t\tsettable.Set(cloned)",
      "\t\t}",
      "\t\treturn out",
      "\tcase reflect.Bool:",
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tout.SetBool(v.Bool())",
      "\t\treturn out",
      "\tcase reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:",
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tout.SetInt(v.Int())",
      "\t\treturn out",
      "\tcase reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:",
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tout.SetUint(v.Uint())",
      "\t\treturn out",
      "\tcase reflect.Float32, reflect.Float64:",
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tout.SetFloat(v.Float())",
      "\t\treturn out",
      "\tcase reflect.Complex64, reflect.Complex128:",
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tout.SetComplex(v.Complex())",
      "\t\treturn out",
      "\tcase reflect.String:",
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tout.SetString(v.String())",
      "\t\treturn out",
      "\tcase reflect.Func, reflect.Chan, reflect.UnsafePointer:",
      "\t\tif v.CanAddr() {",
      "\t\t\treturn reflect.NewAt(v.Type(), unsafe.Pointer(v.UnsafeAddr())).Elem()",
      "\t\t}",
      "\t\tif v.IsNil() {",
      "\t\t\treturn reflect.Zero(v.Type())",
      "\t\t}",
      "\t\tout := reflect.New(v.Type()).Elem()",
      "\t\tif v.CanInterface() {",
      "\t\t\tout.Set(v)",
      "\t\t}",
      "\t\treturn out",
      "\tdefault:",
      "\t\treturn v",
      "\t}",
      "}",
      "",
      `func _owlClone_${slug}[T any](v T) T {`,
      `\trv0 := reflect.ValueOf(v)`,
      "\tif rv0.IsValid() && rv0.Kind() == reflect.Struct {",
      "\t\tptr := reflect.New(rv0.Type())",
      "\t\tptr.Elem().Set(rv0)",
      "\t\trv0 = ptr.Elem()",
      "\t}",
      `\trv := _owlCloneVal_${slug}(rv0, map[_owlCloneKey_${slug}]reflect.Value{})`,
      "\tif !rv.IsValid() {",
      "\t\tvar zero T",
      "\t\treturn zero",
      "\t}",
      "\treturn rv.Interface().(T)",
      "}",
    );
  }

  headerLines.push("");
  headerLines.push(
    `type ${goSortTypeName()} struct{}`,
    `func (${goSortTypeName()}) _owlHasErasedType() {}`,
  );

  if (sharedFlags.needsDecidableEq) {
    headerLines.push("");
    headerLines.push(
      `var _owlErasedMarker_${fileSlug} = reflect.TypeOf((*interface{ _owlHasErasedType() })(nil)).Elem()`,
      "",
      `type _owlUndecidableKey_${fileSlug} struct {`,
      "\tptr uintptr",
      "\tlen int",
      "\ttyp reflect.Type",
      "}",
      "",
      `func _owlHasUndecidable_${fileSlug}(v reflect.Value, seen map[_owlUndecidableKey_${fileSlug}]bool) bool {`,
      "\tif !v.IsValid() {",
      "\t\treturn false",
      "\t}",
      `\tif v.Type().Implements(_owlErasedMarker_${fileSlug}) {`,
      "\t\treturn true",
      "\t}",
      "\tswitch v.Kind() {",
      "\tcase reflect.Func:",
      "\t\treturn true",
      "\tcase reflect.Interface:",
      "\t\tif v.IsNil() {",
      "\t\t\treturn false",
      "\t\t}",
      `\t\treturn _owlHasUndecidable_${fileSlug}(v.Elem(), seen)`,
      "\tcase reflect.Pointer:",
      "\t\tif v.IsNil() {",
      "\t\t\treturn false",
      "\t\t}",
      "\t\tp := v.Pointer()",
      `\t\tk := _owlUndecidableKey_${fileSlug}{ptr: p, len: 0, typ: v.Type()}`,
      "\t\tif seen[k] {",
      "\t\t\treturn false",
      "\t\t}",
      "\t\tseen[k] = true",
      `\t\treturn _owlHasUndecidable_${fileSlug}(v.Elem(), seen)`,
      "\tcase reflect.Struct:",
      "\t\tfor i := 0; i < v.NumField(); i++ {",
      `\t\t\tif _owlHasUndecidable_${fileSlug}(v.Field(i), seen) {`,
      "\t\t\t\treturn true",
      "\t\t\t}",
      "\t\t}",
      "\t\treturn false",
      "\tcase reflect.Array:",
      "\t\tfor i := 0; i < v.Len(); i++ {",
      `\t\t\tif _owlHasUndecidable_${fileSlug}(v.Index(i), seen) {`,
      "\t\t\t\treturn true",
      "\t\t\t}",
      "\t\t}",
      "\t\treturn false",
      "\tcase reflect.Slice:",
      "\t\tif v.IsNil() || v.Len() == 0 {",
      "\t\t\treturn false",
      "\t\t}",
      "\t\tp := v.Pointer()",
      `\t\tk := _owlUndecidableKey_${fileSlug}{ptr: p, len: v.Len(), typ: v.Type()}`,
      "\t\tif seen[k] {",
      "\t\t\treturn false",
      "\t\t}",
      "\t\tseen[k] = true",
      "\t\tfor i := 0; i < v.Len(); i++ {",
      `\t\t\tif _owlHasUndecidable_${fileSlug}(v.Index(i), seen) {`,
      "\t\t\t\treturn true",
      "\t\t\t}",
      "\t\t}",
      "\t\treturn false",
      "\tcase reflect.Map:",
      "\t\tif v.IsNil() || v.Len() == 0 {",
      "\t\t\treturn false",
      "\t\t}",
      "\t\tp := v.Pointer()",
      `\t\tk := _owlUndecidableKey_${fileSlug}{ptr: p, len: v.Len(), typ: v.Type()}`,
      "\t\tif seen[k] {",
      "\t\t\treturn false",
      "\t\t}",
      "\t\tseen[k] = true",
      "\t\titer := v.MapRange()",
      "\t\tfor iter.Next() {",
      `\t\t\tif _owlHasUndecidable_${fileSlug}(iter.Key(), seen) || _owlHasUndecidable_${fileSlug}(iter.Value(), seen) {`,
      "\t\t\t\treturn true",
      "\t\t\t}",
      "\t\t}",
      "\t\treturn false",
      "\tdefault:",
      "\t\treturn false",
      "\t}",
      "}",
      "",
      `func _owlDecidableEq_${fileSlug}(a, b any) bool {`,
      `\tif _owlHasUndecidable_${fileSlug}(reflect.ValueOf(a), map[_owlUndecidableKey_${fileSlug}]bool{}) || _owlHasUndecidable_${fileSlug}(reflect.ValueOf(b), map[_owlUndecidableKey_${fileSlug}]bool{}) {`,
      "\t\treturn false",
      "\t}",
      "\treturn reflect.DeepEqual(a, b)",
      "}",
    );
  }

  if (sharedFlags.needsFuncSafeEqual) {
    headerLines.push("");
    headerLines.push(
      `func _owlValEqual_${fileSlug}(va, vb reflect.Value, visited map[[2]uintptr]bool) bool {`,
      "\tif !va.IsValid() || !vb.IsValid() {",
      "\t\treturn va.IsValid() == vb.IsValid()",
      "\t}",
      "\tif va.Type() != vb.Type() {",
      "\t\treturn false",
      "\t}",
      "\tswitch va.Kind() {",
      "\tcase reflect.Bool:",
      "\t\treturn va.Bool() == vb.Bool()",
      "\tcase reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:",
      "\t\treturn va.Int() == vb.Int()",
      "\tcase reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:",
      "\t\treturn va.Uint() == vb.Uint()",
      "\tcase reflect.Float32, reflect.Float64:",
      "\t\treturn va.Float() == vb.Float() || (va.Float() != va.Float() && vb.Float() != vb.Float())",
      "\tcase reflect.Complex64, reflect.Complex128:",
      "\t\treturn va.Complex() == vb.Complex() || (va.Complex() != va.Complex() && vb.Complex() != vb.Complex())",
      "\tcase reflect.String:",
      "\t\treturn va.String() == vb.String()",
      "\tcase reflect.Chan, reflect.UnsafePointer:",
      "\t\treturn va.Pointer() == vb.Pointer()",
      "\tcase reflect.Func:",
      "\t\tif va.IsNil() || vb.IsNil() {",
      "\t\t\treturn va.IsNil() == vb.IsNil()",
      "\t\t}",
      "\t\treturn va.Pointer() == vb.Pointer()",
      "\tcase reflect.Interface:",
      "\t\tif va.IsNil() || vb.IsNil() {",
      "\t\t\treturn va.IsNil() == vb.IsNil()",
      "\t\t}",
      `\t\treturn _owlValEqual_${fileSlug}(va.Elem(), vb.Elem(), visited)`,
      "\tcase reflect.Pointer:",
      "\t\tif va.IsNil() || vb.IsNil() {",
      "\t\t\treturn va.IsNil() == vb.IsNil()",
      "\t\t}",
      "\t\tif va.Pointer() == vb.Pointer() {",
      "\t\t\treturn true",
      "\t\t}",
      "\t\tk := [2]uintptr{va.Pointer(), vb.Pointer()}",
      "\t\tif visited[k] {",
      "\t\t\treturn true",
      "\t\t}",
      "\t\tvisited[k] = true",
      `\t\treturn _owlValEqual_${fileSlug}(va.Elem(), vb.Elem(), visited)`,
      "\tcase reflect.Array:",
      "\t\tfor i := 0; i < va.Len(); i++ {",
      `\t\t\tif !_owlValEqual_${fileSlug}(va.Index(i), vb.Index(i), visited) {`,
      "\t\t\t\treturn false",
      "\t\t\t}",
      "\t\t}",
      "\t\treturn true",
      "\tcase reflect.Slice:",
      "\t\tif va.IsNil() != vb.IsNil() || va.Len() != vb.Len() {",
      "\t\t\treturn false",
      "\t\t}",
      "\t\tif va.Len() == 0 || va.Pointer() == vb.Pointer() {",
      "\t\t\treturn true",
      "\t\t}",
      "\t\tk := [2]uintptr{va.Pointer(), vb.Pointer()}",
      "\t\tif visited[k] {",
      "\t\t\treturn true",
      "\t\t}",
      "\t\tvisited[k] = true",
      "\t\tfor i := 0; i < va.Len(); i++ {",
      `\t\t\tif !_owlValEqual_${fileSlug}(va.Index(i), vb.Index(i), visited) {`,
      "\t\t\t\treturn false",
      "\t\t\t}",
      "\t\t}",
      "\t\treturn true",
      "\tcase reflect.Struct:",
      "\t\tfor i := 0; i < va.NumField(); i++ {",
      `\t\t\tif !_owlValEqual_${fileSlug}(va.Field(i), vb.Field(i), visited) {`,
      "\t\t\t\treturn false",
      "\t\t\t}",
      "\t\t}",
      "\t\treturn true",
      "\tcase reflect.Map:",
      "\t\tif va.IsNil() != vb.IsNil() || va.Len() != vb.Len() {",
      "\t\t\treturn false",
      "\t\t}",
      "\t\tif va.Len() == 0 || va.Pointer() == vb.Pointer() {",
      "\t\t\treturn true",
      "\t\t}",
      "\t\tk := [2]uintptr{va.Pointer(), vb.Pointer()}",
      "\t\tif visited[k] {",
      "\t\t\treturn true",
      "\t\t}",
      "\t\tvisited[k] = true",
      "\t\titer := va.MapRange()",
      "\t\tfor iter.Next() {",
      "\t\t\tbv := vb.MapIndex(iter.Key())",
      `\t\t\tif !bv.IsValid() || !_owlValEqual_${fileSlug}(iter.Value(), bv, visited) {`,
      "\t\t\t\treturn false",
      "\t\t\t}",
      "\t\t}",
      "\t\treturn true",
      "\tdefault:",
      "\t\treturn false",
      "\t}",
      "}",
      "",
      `func _owlEqual_${fileSlug}(a, b any) bool {`,
      "\tif reflect.DeepEqual(a, b) {",
      "\t\treturn true",
      "\t}",
      `\treturn _owlValEqual_${fileSlug}(reflect.ValueOf(a), reflect.ValueOf(b), map[[2]uintptr]bool{})`,
      "}",
    );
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

  let result = parts.join("\n\n").replace(/\n{3,}/g, "\n\n").trimEnd() + "\n";
  const pkgMembers: Record<string, ReadonlySet<string>> = {
    big: new Set(["Int", "NewInt"]),
    bits: new Set(["Add64", "Mul64"]),
    reflect: new Set([
      "Array", "Bool", "Chan", "Complex128", "Complex64", "DeepEqual", "Float32", "Float64",
      "Func", "Int", "Int16", "Int32", "Int64", "Int8", "Interface", "MakeMapWithSize",
      "MakeSlice", "Map", "New", "NewAt", "Pointer", "Slice", "String", "Struct", "Type",
      "TypeOf", "Uint", "Uint16", "Uint32", "Uint64", "Uint8", "Uintptr", "UnsafePointer",
      "Value", "ValueOf", "Zero",
    ]),
    unsafe: new Set(["Pointer"]),
  };
  const rewritePkgAlias = (code: string, base: string, alias: string): string => {
    if (alias === base) return code;
    const members = pkgMembers[base]!;
    let out = "";
    let i = 0;
    while (i < code.length) {
      const ch = code[i]!;
      if (ch === "/" && code[i + 1] === "/") {
        const end = code.indexOf("\n", i + 2);
        const stop = end < 0 ? code.length : end;
        out += code.slice(i, stop);
        i = stop;
        continue;
      }
      if (ch === "/" && code[i + 1] === "*") {
        const end = code.indexOf("*/", i + 2);
        const stop = end < 0 ? code.length : end + 2;
        out += code.slice(i, stop);
        i = stop;
        continue;
      }
      if (ch === '"' || ch === "'" || ch === "`") {
        const q = ch;
        let j = i + 1;
        while (j < code.length) {
          if (q !== "`" && code[j] === "\\") { j += 2; continue; }
          if (code[j] === q) { j += 1; break; }
          j += 1;
        }
        out += code.slice(i, j);
        i = j;
        continue;
      }
      if (/[A-Za-z_]/.test(ch)) {
        let j = i + 1;
        while (j < code.length && /[A-Za-z0-9_]/.test(code[j]!)) j += 1;
        const word = code.slice(i, j);
        if (word === base && code[j] === ".") {
          let k = j + 1;
          while (k < code.length && /[A-Za-z0-9_]/.test(code[k]!)) k += 1;
          const member = code.slice(j + 1, k);
          if (members.has(member)) {
            out += `${alias}.${member}`;
            i = k;
            continue;
          }
        }
        out += word;
        i = j;
        continue;
      }
      out += ch;
      i += 1;
    }
    return out;
  };
  result = rewritePkgAlias(result, "big", bigAlias);
  result = rewritePkgAlias(result, "bits", bitsAlias);
  result = rewritePkgAlias(result, "reflect", reflectAlias);
  result = rewritePkgAlias(result, "unsafe", unsafeAlias);
  return result;
}

export function generateHooGo(meta: OwlModuleMeta, options?: GenerateGoOptions): string {
  return generateGoFromPrograms([meta.checked], {
    ...options,
    sourceName: options?.sourceName ?? path.basename(meta.filePath),
    fileSlug: options?.fileSlug ?? sanitizeFileSlug(meta.filePath),
  });
}

export function collectEmittedGoSymbols(
  programs: ReadonlyArray<CheckedProgram>,
  externalSamePkgNames: ReadonlySet<string> = new Set(),
): Set<string> {
  const out = new Set<string>();
  const collected = collectMergedProgramDecls(programs, externalSamePkgNames);
  for (const e of collected.emitEntries) {
    out.add(e.name);
    out.add(entryCanonicalKey(e));
  }
  return out;
}

function collectSiblingHooPackageSymbols(
  dir: string,
  targetPkgName: string,
  excludeAbsPath: string | null,
  explicitPkgOverride?: string,
  peerHooFiles?: ReadonlySet<string>,
  sourceOverrides?: ReadonlyMap<string, string>,
  selfDeclSymbols?: ReadonlySet<string>,
): { readonly suppress: Set<string>; readonly reserve: Set<string> } {
  const suppress = new Set<string>();
  const reserve = new Set<string>();
  const transitiveSuppress = new Set<string>(selfDeclSymbols ?? []);
  let entries: string[];
  try {
    entries = fs.readdirSync(dir).filter((f) => f.endsWith(".hoo")).sort();
  } catch {
    return { suppress, reserve };
  }

  const excludedResolved = excludeAbsPath ? path.resolve(excludeAbsPath) : null;
  const activePeers: Array<{ readonly abs: string; readonly meta: OwlModuleMeta; readonly isEarlier: boolean }> = [];

  for (const file of entries) {
    const abs = path.resolve(dir, file);
    if (excludedResolved && abs === excludedResolved) {
      continue;
    }
    const src = sourceOverrides?.get(abs) ?? fs.readFileSync(abs, "utf8");
    const isPeer = peerHooFiles ? peerHooFiles.has(abs) : shouldAutoSyncHooGo(abs, src);
    if (!isPeer) {
      continue;
    }
    const siblingPkg = resolveGoPackageName(abs, src, explicitPkgOverride);
    if (siblingPkg !== targetPkgName) {
      continue;
    }
    try {
      const meta = loadHooModule(abs, sourceOverrides ? { sourceOverrides } : undefined);
      const isEarlier = !excludedResolved || abs.localeCompare(excludedResolved) < 0;
      activePeers.push({ abs, meta, isEarlier });
      for (const name of meta.checked.declOrder) {
        const entry = meta.checked.globals.get(name);
        if (entry && entry.tag !== "Law") {
          suppress.add(entry.name);
          suppress.add(entryCanonicalKey(entry));
          transitiveSuppress.add(entry.name);
          transitiveSuppress.add(entryCanonicalKey(entry));
          if (isEarlier) {
            reserve.add(entry.name);
            reserve.add(entryCanonicalKey(entry));
          }
        }
      }
    } catch {
      // Ignore broken sibling during partial edit
    }
  }

  // For lexicographically earlier sibling .hoo files in the same Go package,
  // include only transitive non-sibling dependencies they actually emit.
  for (const peer of activePeers) {
    if (peer.isEarlier) {
      for (const sym of collectEmittedGoSymbols([peer.meta.checked], transitiveSuppress)) {
        suppress.add(sym);
        reserve.add(sym);
        transitiveSuppress.add(sym);
      }
    }
  }
  return { suppress, reserve };
}

const GO_SYMBOL_META = Symbol.for("owl.goSymbolMeta");
const GO_SYMBOL_META_PREFIX = "\u0000owl-go-symbol-meta\u0000";

interface GoSymbolMeta {
  readonly names: ReadonlySet<string>;
  readonly entries: ReadonlyMap<string, GoNameBinding>;
}

function encodeGoSymbolMeta(names: ReadonlySet<string>, entries: ReadonlyMap<string, GoNameBinding>): string {
  return (
    GO_SYMBOL_META_PREFIX +
    JSON.stringify({
      names: [...names],
      entries: [...entries.entries()].map(([k, v]) => [
        k,
        v.goName,
        v.internalName ?? null,
        v.variantNames ? [...v.variantNames.entries()] : null,
      ]),
    })
  );
}

function readGoSymbolMeta(source: ReadonlySet<string> | undefined): GoSymbolMeta | undefined {
  if (!source) return undefined;
  const names = new Set<string>();
  const entries = new Map<string, GoNameBinding>();
  let found = false;
  const decorated = (source as unknown as Record<PropertyKey, unknown>)[GO_SYMBOL_META] as GoSymbolMeta | undefined;
  if (decorated && decorated.names && decorated.entries) {
    found = true;
    for (const n of decorated.names) names.add(n);
    for (const [k, v] of decorated.entries) entries.set(k, v);
  }
  for (const item of source) {
    if (!item.startsWith(GO_SYMBOL_META_PREFIX)) continue;
    try {
      const parsed = JSON.parse(item.slice(GO_SYMBOL_META_PREFIX.length)) as {
        names?: string[];
        entries?: Array<[string, string, string | null, Array<[string, string]> | null]>;
      };
      found = true;
      for (const n of parsed.names ?? []) names.add(n);
      for (const ent of parsed.entries ?? []) {
        if (Array.isArray(ent) && ent.length >= 2) {
          const variantNames =
            Array.isArray(ent[3]) && ent[3].length > 0 ? new Map<string, string>(ent[3]) : undefined;
          const binding: GoNameBinding =
            ent[2] || variantNames
              ? { goName: ent[1], ...(ent[2] ? { internalName: ent[2] } : {}), ...(variantNames ? { variantNames } : {}) }
              : { goName: ent[1] };
          entries.set(ent[0], binding);
        }
      }
    } catch {
      // ignore malformed metadata marker
    }
  }
  return found ? { names, entries } : undefined;
}

function attachGoSymbolMeta(
  target: Set<string>,
  names: ReadonlySet<string>,
  entries: ReadonlyMap<string, GoNameBinding>,
): void {
  Object.defineProperty(target, GO_SYMBOL_META, {
    value: { names, entries },
    enumerable: false,
    configurable: false,
    writable: false,
  });
  target.add(encodeGoSymbolMeta(names, entries));
}

export function compileHooFileToGo(
  hooFilePath: string,
  options?: {
    readonly packageName?: string;
    readonly sourceOverrides?: ReadonlyMap<string, string>;
    readonly peerHooFiles?: ReadonlySet<string>;
    readonly siblingHooFiles?: ReadonlyArray<string>;
    readonly externalSamePkgNames?: ReadonlySet<string>;
    readonly externalSamePkgGoNames?: ReadonlyMap<string, GoNameBinding>;
    readonly externalSamePkgGoSymbols?: ReadonlyMap<string, GoSymbolOrigin>;
    readonly reservedSamePkgNames?: Iterable<string>;
    readonly intMode?: GoIntMode;
  },
): HooToGoCompileResult {
  const absPath = path.resolve(hooFilePath);
  const sourceText = options?.sourceOverrides?.get(absPath) ?? fs.readFileSync(absPath, "utf8");
  const pkgName = resolveGoPackageName(absPath, sourceText, options?.packageName);
  const intMode = options?.intMode ?? resolveGoIntMode(sourceText);
  const meta = loadHooModule(
    absPath,
    options?.sourceOverrides ? { sourceOverrides: options.sourceOverrides } : undefined,
  );
  const selfDeclSymbols = new Set<string>();
  for (const name of meta.checked.declOrder) {
    const entry = meta.checked.globals.get(name);
    if (entry && entry.tag !== "Law") {
      selfDeclSymbols.add(entry.name);
      selfDeclSymbols.add(entryCanonicalKey(entry));
    }
  }
  const peerSetForSync = (() => {
    if (options?.peerHooFiles === undefined && options?.siblingHooFiles === undefined) return undefined;
    const set = new Set<string>();
    for (const p of options?.peerHooFiles ?? []) set.add(path.resolve(p));
    for (const p of options?.siblingHooFiles ?? []) set.add(path.resolve(p));
    return set;
  })();
  const sibling = collectSiblingHooPackageSymbols(
    path.dirname(absPath),
    pkgName,
    absPath,
    options?.packageName,
    peerSetForSync,
    options?.sourceOverrides,
    selfDeclSymbols,
  );
  const suppressSet = sibling.suppress;
  const reserveSet = sibling.reserve;
  const externalMeta = readGoSymbolMeta(options?.externalSamePkgNames);
  const externalGoNames = new Map<string, GoNameBinding>(externalMeta?.entries ?? []);
  if (options?.externalSamePkgGoNames) {
    for (const [k, v] of options.externalSamePkgGoNames) externalGoNames.set(k, v);
  }
  if (options?.externalSamePkgNames) {
    for (const ext of options.externalSamePkgNames) {
      if (ext.startsWith(GO_SYMBOL_META_PREFIX)) continue;
      suppressSet.add(ext);
      reserveSet.add(ext);
    }
  }
  if (externalMeta) {
    for (const key of externalMeta.entries.keys()) suppressSet.add(key);
    for (const name of externalMeta.names) reserveSet.add(name);
  }
  if (options?.reservedSamePkgNames) {
    for (const name of options.reservedSamePkgNames) reserveSet.add(name);
  }
  const userGoDeclNames = collectUserGoDeclarationNames(
    path.dirname(absPath),
    pkgName,
    options?.sourceOverrides,
  );
  if (userGoDeclNames.has("any")) {
    throw new OwlError(
      "Go",
      "Package declaration 'any' shadows the predeclared type used by generated Go code",
    );
  }
  for (const nm of userGoDeclNames) reserveSet.add(nm);
  const emittedSymbols = collectEmittedGoSymbols([meta.checked], suppressSet);
  const sink: GoSymbolSink = { names: new Set(), entries: new Map() };
  const goCode = generateHooGo(meta, {
    packageName: pkgName,
    sourceName: path.basename(absPath),
    fileSlug: sanitizeFileSlug(absPath),
    intMode,
    externalSamePkgNames: suppressSet,
    reservedSamePkgNames: reserveSet,
    externalSamePkgGoNames: externalGoNames,
    symbolSink: sink,
  });
  attachGoSymbolMeta(emittedSymbols, sink.names, sink.entries);
  return {
    goCode,
    outPath: getHooGoOutPath(absPath),
    packageName: pkgName,
    emittedSymbols,
    generatedGoNames: sink.names,
    generatedGoEntries: sink.entries,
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

type GoBuildTagExpr =
  | { readonly tag: "ident"; readonly name: string }
  | { readonly tag: "not"; readonly inner: GoBuildTagExpr }
  | { readonly tag: "and"; readonly left: GoBuildTagExpr; readonly right: GoBuildTagExpr }
  | { readonly tag: "or"; readonly left: GoBuildTagExpr; readonly right: GoBuildTagExpr };

function parseGoBuildTagExpr(text: string): GoBuildTagExpr | null {
  const tokens: string[] = [];
  let i = 0;
  while (i < text.length) {
    const c = text[i]!;
    if (/\s/.test(c)) { i += 1; continue; }
    if (c === "(" || c === ")" || c === "!") { tokens.push(c); i += 1; continue; }
    if ((c === "&" && text[i + 1] === "&") || (c === "|" && text[i + 1] === "|")) {
      tokens.push(text.slice(i, i + 2));
      i += 2;
      continue;
    }
    if (/[A-Za-z0-9_.]/.test(c)) {
      let j = i + 1;
      while (j < text.length && /[A-Za-z0-9_.]/.test(text[j]!)) j += 1;
      tokens.push(text.slice(i, j));
      i = j;
      continue;
    }
    return null;
  }
  let pos = 0;
  const parseUnary = (): GoBuildTagExpr | null => {
    const tok = tokens[pos];
    if (tok === "!") {
      pos += 1;
      const inner = parseUnary();
      return inner ? { tag: "not", inner } : null;
    }
    if (tok === "(") {
      pos += 1;
      const inner = parseOr();
      if (!inner || tokens[pos] !== ")") return null;
      pos += 1;
      return inner;
    }
    if (tok && /^[A-Za-z0-9_.]+$/.test(tok)) {
      pos += 1;
      return { tag: "ident", name: tok };
    }
    return null;
  };
  const parseAnd = (): GoBuildTagExpr | null => {
    let left = parseUnary();
    if (!left) return null;
    while (tokens[pos] === "&&") {
      pos += 1;
      const right = parseUnary();
      if (!right) return null;
      left = { tag: "and", left, right };
    }
    return left;
  };
  const parseOr = (): GoBuildTagExpr | null => {
    let left = parseAnd();
    if (!left) return null;
    while (tokens[pos] === "||") {
      pos += 1;
      const right = parseAnd();
      if (!right) return null;
      left = { tag: "or", left, right };
    }
    return left;
  };
  const expr = parseOr();
  if (!expr || pos !== tokens.length) return null;
  return expr;
}

const GO_UNIX_OS_TOKENS = new Set([
  "aix", "android", "darwin", "dragonfly", "freebsd", "hurd", "illumos", "ios",
  "linux", "netbsd", "openbsd", "solaris",
]);

function evalGoBuildTagExpr(
  expr: GoBuildTagExpr,
  goos: string,
  goarch: string,
  extraTags?: ReadonlySet<string>,
): boolean {
  switch (expr.tag) {
    case "ident": {
      const name = expr.name;
      if (name === goos || name === goarch) return true;
      if (goos === "android" && name === "linux") return true;
      if (goos === "illumos" && name === "solaris") return true;
      if (goos === "ios" && name === "darwin") return true;
      if (name === "unix") return GO_UNIX_OS_TOKENS.has(goos);
      if (extraTags?.has(name)) return true;
      return false;
    }
    case "not":
      return !evalGoBuildTagExpr(expr.inner, goos, goarch, extraTags);
    case "and":
      return (
        evalGoBuildTagExpr(expr.left, goos, goarch, extraTags) &&
        evalGoBuildTagExpr(expr.right, goos, goarch, extraTags)
      );
    case "or":
      return (
        evalGoBuildTagExpr(expr.left, goos, goarch, extraTags) ||
        evalGoBuildTagExpr(expr.right, goos, goarch, extraTags)
      );
  }
}

function goBuildExprToText(expr: GoBuildTagExpr, parentPrec = 0): string {
  const prec = expr.tag === "or" ? 1 : expr.tag === "and" ? 2 : 3;
  const inner =
    expr.tag === "ident"
      ? expr.name
      : expr.tag === "not"
        ? `!${goBuildExprToText(expr.inner, 3)}`
        : expr.tag === "and"
          ? `${goBuildExprToText(expr.left, 2)} && ${goBuildExprToText(expr.right, 2)}`
          : `${goBuildExprToText(expr.left, 1)} || ${goBuildExprToText(expr.right, 1)}`;
  return prec < parentPrec ? `(${inner})` : inner;
}

function collectGoBuildExprTags(expr: GoBuildTagExpr | null, out: Set<string>): void {
  if (!expr) return;
  switch (expr.tag) {
    case "ident":
      out.add(expr.name);
      return;
    case "not":
      collectGoBuildExprTags(expr.inner, out);
      return;
    case "and":
    case "or":
      collectGoBuildExprTags(expr.left, out);
      collectGoBuildExprTags(expr.right, out);
      return;
  }
}

interface GoFilePlatformCondition {
  readonly expr: GoBuildTagExpr | null;
  readonly display: string | null;
  readonly active: (goos: string, goarch: string, extraTags?: ReadonlySet<string>) => boolean;
}

function parseOldPlusBuildLine(line: string): GoBuildTagExpr | null {
  const body = line.replace(/^\/\/\s*\+build\s*/, "").trim();
  if (!body) return null;
  const options = body.split(/\s+/).filter(Boolean);
  let lineExpr: GoBuildTagExpr | null = null;
  for (const option of options) {
    const terms = option.split(",").filter(Boolean);
    let termExpr: GoBuildTagExpr | null = null;
    for (const rawTerm of terms) {
      const neg = rawTerm.startsWith("!");
      const name = neg ? rawTerm.slice(1) : rawTerm;
      const atom: GoBuildTagExpr = { tag: "ident", name };
      const term: GoBuildTagExpr = neg ? { tag: "not", inner: atom } : atom;
      termExpr = termExpr ? { tag: "and", left: termExpr, right: term } : term;
    }
    if (termExpr) {
      lineExpr = lineExpr ? { tag: "or", left: lineExpr, right: termExpr } : termExpr;
    }
  }
  return lineExpr;
}

function combineGoBuildExpr(left: GoBuildTagExpr | null, right: GoBuildTagExpr | null): GoBuildTagExpr | null {
  if (!left) return right;
  if (!right) return left;
  return { tag: "and", left, right };
}

function getGoFilePlatformCondition(fileName: string, source: string): GoFilePlatformCondition {
  const stem = fileName.endsWith(".go") ? fileName.slice(0, -3) : fileName;
  const testless = stem.endsWith("_test") ? stem.slice(0, -5) : stem;
  const { platform } = splitGoPlatformSuffix(testless);
  let filenameExpr: GoBuildTagExpr | null = null;
  let filenameDisplay: string | null = null;
  if (platform) {
    const tokens = platform.split("_");
    if (tokens.length === 1) {
      filenameExpr = { tag: "ident", name: tokens[0]! };
      filenameDisplay = tokens[0]!;
    } else if (tokens.length >= 2) {
      const osTok = tokens[0]!;
      const archTok = tokens[1]!;
      filenameExpr = {
        tag: "and",
        left: { tag: "ident", name: osTok },
        right: { tag: "ident", name: archTok },
      };
      filenameDisplay = `${osTok} && ${archTok}`;
    }
  }
  const goBuildLines: string[] = [];
  const plusBuildLines: string[] = [];
  for (const rawBuildLine of extractGoPreambleBuildLines(source)) {
    const trimmed = rawBuildLine.trim();
    if (/^\/\/go:build\b/.test(trimmed)) goBuildLines.push(trimmed);
    else if (/^\/\/\s*\+build\b/.test(trimmed)) plusBuildLines.push(trimmed);
  }
  let sourceExpr: GoBuildTagExpr | null = null;
  let sourceDisplay: string | null = null;
  if (goBuildLines.length > 0) {
    for (const line of goBuildLines) {
      const parsedText = line.replace(/^\/\/go:build\b/, "").trim();
      const parsed = parseGoBuildTagExpr(parsedText);
      if (!parsed) {
        sourceExpr = null;
        sourceDisplay = parsedText || null;
        break;
      }
      sourceExpr = combineGoBuildExpr(sourceExpr, parsed);
      const left: string | null = sourceDisplay && /[&|]/.test(sourceDisplay) ? `(${sourceDisplay})` : sourceDisplay;
      sourceDisplay = left ? `${left} && (${parsedText})` : parsedText;
    }
  } else if (plusBuildLines.length > 0) {
    for (const line of plusBuildLines) {
      const parsed = parseOldPlusBuildLine(line);
      if (!parsed) continue;
      sourceExpr = combineGoBuildExpr(sourceExpr, parsed);
      const display = goBuildExprToText(parsed);
      const left: string | null = sourceDisplay && /[&|]/.test(sourceDisplay) ? `(${sourceDisplay})` : sourceDisplay;
      sourceDisplay = left ? `${left} && ${display}` : display;
    }
  }
  const combinedExpr = combineGoBuildExpr(filenameExpr, sourceExpr);
  let combinedDisplay: string | null = null;
  if (filenameDisplay && sourceDisplay) combinedDisplay = `(${filenameDisplay}) && (${sourceDisplay})`;
  else combinedDisplay = filenameDisplay ?? sourceDisplay;
  const active = (goos: string, goarch: string, extraTags?: ReadonlySet<string>): boolean =>
    combinedExpr ? evalGoBuildTagExpr(combinedExpr, goos, goarch, extraTags) : true;
  return { expr: combinedExpr, display: combinedDisplay, active };
}

function analyzeHooInlineStubNeed(
  dir: string,
  packageName: string,
  sourceOverrides?: ReadonlyMap<string, string>,
): {
  readonly needs: boolean;
  readonly constraint: string | null;
  readonly conflict: string | null;
  readonly prodUsesAny: boolean;
} {
  const entries: Array<{
    readonly isTest: boolean;
    readonly uses: boolean;
    readonly custom: boolean;
    readonly condition: GoFilePlatformCondition;
  }> = [];
  try {
    for (const f of fs.readdirSync(dir).sort()) {
      if (!f.endsWith(".go") || isGeneratedGoFilename(f)) continue;
      if (f.startsWith("_") || f.startsWith(".")) continue;
      const absFile = path.resolve(dir, f);
      const source = sourceOverrides?.get(absFile) ?? sourceOverrides?.get(path.join(dir, f)) ?? fs.readFileSync(absFile, "utf8");
      if (extractGoPackageDecl(source) !== packageName) continue;
      const isTest = f.endsWith("_test.go");
      const uses = extractHooRegions(source, { language: "go" }).some((r) => r.callee === "hooInline");
      const custom = scanGoTopLevel(source).declNames.has("hooInline");
      entries.push({
        isTest,
        uses,
        custom,
        condition: getGoFilePlatformCondition(f, source),
      });
    }
  } catch {
    return { needs: false, constraint: null, conflict: null, prodUsesAny: false };
  }
  if (!entries.some((e) => e.uses)) {
    return { needs: false, constraint: null, conflict: null, prodUsesAny: false };
  }
  const osList = Array.from(GO_OS_TOKENS);
  const archList = Array.from(GO_ARCH_TOKENS);
  const knownTags = new Set<string>([
    ...GO_OS_TOKENS,
    ...GO_ARCH_TOKENS,
    "unix",
  ]);
  const userTags = new Set<string>();
  for (const e of entries) {
    const tags = new Set<string>();
    collectGoBuildExprTags(e.condition.expr, tags);
    for (const tag of tags) {
      if (!knownTags.has(tag)) userTags.add(tag);
    }
  }
  const userTagList = Array.from(userTags).slice(0, 12);
  const tagAssignments: Array<ReadonlySet<string>> = [];
  const assignmentCount = 1 << userTagList.length;
  for (let mask = 0; mask < assignmentCount; mask++) {
    const set = new Set<string>();
    for (let bi = 0; bi < userTagList.length; bi++) {
      if (mask & (1 << bi)) set.add(userTagList[bi]!);
    }
    tagAssignments.push(set);
  }
  if (userTagList.length === 0) tagAssignments.push(new Set());
  let needs = false;
  let anyProdUses = false;
  let conflict: string | null = null;
  for (const goos of osList) {
    for (const goarch of archList) {
      for (const extraTags of tagAssignments) {
        let prodUses = false;
        let prodCustom = false;
        let testUses = false;
        let testCustom = false;
        for (const e of entries) {
          if (!e.condition.active(goos, goarch, extraTags)) continue;
          if (e.isTest) {
            if (e.uses) testUses = true;
            if (e.custom) testCustom = true;
          } else {
            if (e.uses) prodUses = true;
            if (e.custom) prodCustom = true;
          }
        }
        if (prodUses) anyProdUses = true;
        if (prodUses && !prodCustom && testCustom && conflict === null) {
          conflict = "production hooInline calls require a generated stub, but same-package test files define hooInline";
        }
        const platformNeeds = (prodUses && !prodCustom) || (testUses && !prodCustom && !testCustom);
        if (platformNeeds) needs = true;
      }
    }
  }
  if (!needs) return { needs: false, constraint: null, conflict, prodUsesAny: anyProdUses };
  const relevantCustoms = entries.filter((e) => e.custom);
  if (conflict !== null) {
    return { needs: true, constraint: null, conflict, prodUsesAny: anyProdUses };
  }
  if (relevantCustoms.length === 0) return { needs: true, constraint: null, conflict: null, prodUsesAny: anyProdUses };
  if (relevantCustoms.some((e) => e.condition.display === null)) {
    return { needs: false, constraint: null, conflict: null, prodUsesAny: anyProdUses };
  }
  const conds = Array.from(
    new Set(relevantCustoms.map((e) => e.condition.display).filter((x): x is string => Boolean(x))),
  );
  if (conds.length === 0) return { needs: true, constraint: null, conflict: null, prodUsesAny: anyProdUses };
  const allSimple = conds.every((c) => /^[A-Za-z0-9_]+$/.test(c));
  const constraint = allSimple
    ? conds.map((c) => `!${c}`).join(" && ")
    : conds.length === 1
      ? `!(${conds[0]})`
      : `!(${conds.map((c) => (/[&|]/.test(c) ? `(${c})` : c)).join(" || ")})`;
  return { needs: true, constraint, conflict: null, prodUsesAny: anyProdUses };
}

export function isHooInlineStubNeeded(dir: string, packageName: string): boolean {
  return analyzeHooInlineStubNeed(dir, packageName).needs;
}

interface GoTopLevelScan {
  readonly declNames: ReadonlySet<string>;
  readonly importNames: ReadonlySet<string>;
}

function scanGoTopLevel(source: string): GoTopLevelScan {
  const declNames = new Set<string>();
  const importNames = new Set<string>();

  const addImportSpec = (spec: string): void => {
    const m = /^((?:[A-Za-z_][A-Za-z0-9_]*|\.)\s+)?(?:"([^"]*)"|`([^`]*)`)/.exec(spec.trim());
    if (!m) return;
    const aliasRaw = m[1]?.trim();
    if (aliasRaw === "_" || aliasRaw === ".") return;
    if (aliasRaw) {
      importNames.add(aliasRaw);
      return;
    }
    const importPath = m[2] ?? m[3] ?? "";
    const base = importPath.split("/").pop() ?? "";
    const clean = base.replace(/[^A-Za-z0-9_]/g, "");
    if (clean) importNames.add(clean);
  };
  const commentStripped = stripGoComments(source);
  let inImportBlock = false;
  for (const rawLine of commentStripped.split(/\r?\n/)) {
    const trimmed = rawLine.trim();
    if (inImportBlock) {
      if (trimmed.startsWith(")")) {
        inImportBlock = false;
        continue;
      }
      for (const part of trimmed.split(";")) addImportSpec(part);
      continue;
    }
    if (/^import\s*\(/.test(trimmed)) {
      inImportBlock = true;
      const afterOpen = trimmed.slice(trimmed.indexOf("(") + 1).trim();
      if (afterOpen && !afterOpen.startsWith(")")) {
        for (const part of afterOpen.split(";")) addImportSpec(part);
      }
      continue;
    }
    if (/^import\s+/.test(trimmed)) {
      addImportSpec(trimmed.slice("import".length).trim());
    }
  }

  const addDeclSpec = (kind: "var" | "const" | "type", spec: string): void => {
    const trimmed = spec.trim();
    if (!trimmed) return;
    if (kind === "type") {
      const m = /^([\p{L}_][\p{L}\p{N}_]*)/u.exec(trimmed);
      if (m) declNames.add(m[1]!);
      return;
    }
    const beforeEq = trimmed.split("=")[0]!.trim();
    const namesM = /^([\p{L}_][\p{L}\p{N}_]*(?:\s*,\s*[\p{L}_][\p{L}\p{N}_]*)*)/u.exec(beforeEq);
    if (!namesM) return;
    for (const nm of namesM[1]!.split(",")) {
      const clean = nm.trim();
      if (clean) declNames.add(clean);
    }
  };

  const stripped = stripGoCommentsAndStringLiterals(source);
  let depth = 0;
  let group: "var" | "const" | "type" | null = null;
  let groupParenDepth = 0;
  let groupSpec = "";
  const flushGroupSpec = (): void => {
    if (group !== null && groupSpec.trim()) addDeclSpec(group, groupSpec);
    groupSpec = "";
  };
  const processGroupLine = (content: string): void => {
    if (group === null) return;
    for (let i = 0; i < content.length; i++) {
      const ch = content[i]!;
      if (ch === "(") {
        groupParenDepth += 1;
        groupSpec += ch;
      } else if (ch === ")") {
        if (groupParenDepth > 0) {
          groupParenDepth -= 1;
          groupSpec += ch;
        } else {
          flushGroupSpec();
          group = null;
          return;
        }
      } else if (ch === ";" && groupParenDepth === 0) {
        flushGroupSpec();
      } else {
        groupSpec += ch;
      }
    }
    if (group !== null && groupParenDepth === 0) flushGroupSpec();
  };
  const splitTopLevelSemis = (text: string): string[] => {
    const parts: string[] = [];
    let cur = "";
    let b = 0;
    let p = 0;
    let q = 0;
    for (let i = 0; i < text.length; i++) {
      const ch = text[i]!;
      if (ch === "{") b += 1;
      else if (ch === "}") b = Math.max(0, b - 1);
      else if (ch === "(") p += 1;
      else if (ch === ")") p = Math.max(0, p - 1);
      else if (ch === "[") q += 1;
      else if (ch === "]") q = Math.max(0, q - 1);
      if (ch === ";" && b === 0 && p === 0 && q === 0) {
        parts.push(cur);
        cur = "";
        continue;
      }
      cur += ch;
    }
    parts.push(cur);
    return parts;
  };
  for (const rawLine of stripped.split(/\r?\n/)) {
    const line = rawLine.trim();
    if (group !== null) {
      processGroupLine(line);
    } else if (depth === 0 && line) {
      const groupStart = /^(var|const|type)\s*\((.*)$/.exec(line);
      if (groupStart) {
        group = groupStart[1] as "var" | "const" | "type";
        groupParenDepth = 0;
        groupSpec = "";
        processGroupLine(groupStart[2] ?? "");
      } else {
        for (const partRaw of splitTopLevelSemis(line)) {
          const part = partRaw.trim();
          if (!part) continue;
          const fnM = /^func\s+([\p{L}_][\p{L}\p{N}_]*)/u.exec(part);
          if (fnM) {
            declNames.add(fnM[1]!);
          } else {
            const declM = /^(var|const|type)\s+(.*)$/.exec(part);
            if (declM) addDeclSpec(declM[1] as "var" | "const" | "type", declM[2]!);
          }
        }
      }
    }
    for (const ch of line) {
      if (ch === "{") depth += 1;
      else if (ch === "}") depth = Math.max(0, depth - 1);
    }
  }
  return { declNames, importNames };
}

function collectUserGoDeclarationNames(
  dir: string,
  packageName: string,
  sourceOverrides?: ReadonlyMap<string, string>,
): Set<string> {
  const out = new Set<string>();
  try {
    for (const f of fs.readdirSync(dir)) {
      if (!f.endsWith(".go") || isGeneratedGoFilename(f)) continue;
      if (f.startsWith("_") || f.startsWith(".")) continue;
      const absFile = path.resolve(dir, f);
      const source = sourceOverrides?.get(absFile) ?? sourceOverrides?.get(path.join(dir, f)) ?? fs.readFileSync(absFile, "utf8");
      if (extractGoPackageDecl(source) !== packageName) continue;
      const info = scanGoTopLevel(source);
      for (const nm of info.declNames) out.add(nm);
      for (const nm of info.importNames) out.add(nm);
    }
  } catch {
    // Ignore directory read errors
  }
  return out;
}

export function generateGoInlineStub(packageName: string, buildConstraint?: string | null): string {
  const lines = [
    "// Code generated by Owl (hoo -> go). DO NOT EDIT.",
    "",
  ];
  if (buildConstraint) {
    lines.push(`//go:build ${buildConstraint}`, "");
  }
  lines.push(
    `package ${sanitizeGoPackageIdent(packageName)}`,
    "",
    "func hooInline(string) struct{} { return struct{}{} }",
    "",
  );
  return lines.join("\n");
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

  for (let regionIdx = 0; regionIdx < regions.length; regionIdx++) {
    const region = regions[regionIdx]!;
    const regionCode = region.cookedCode ?? region.code;
    const modules = new Map<string, ImportedModuleInfo>();
    for (const dep of region.deps) {
      const mod = priorModules.get(dep.sourceIdent);
      if (mod) {
        modules.set(dep.alias, mod);
      }
    }
    const checkOptions: CheckOptions = {
      moduleId: `${absPath}#region${regionIdx}`,
      ...(modules.size > 0 ? { modules } : {}),
      importResolver,
    };
    const analysis = analyzeHoo(regionCode, checkOptions);
    if (analysis.diagnostics.length > 0) {
      const first = analysis.diagnostics[0]!;
      throw new OwlError(first.phase, first.message, regionCode, first.span);
    }
    const checked = checkProgram(parseProgram(regionCode), regionCode, undefined, checkOptions);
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
    readonly peerHooFiles?: ReadonlySet<string>;
    readonly siblingHooFiles?: ReadonlyArray<string>;
    readonly externalSamePkgNames?: ReadonlySet<string>;
    readonly externalSamePkgGoNames?: ReadonlyMap<string, GoNameBinding>;
    readonly externalSamePkgGoSymbols?: ReadonlyMap<string, GoSymbolOrigin>;
    readonly reservedSamePkgNames?: Iterable<string>;
    readonly intMode?: GoIntMode;
  },
): GoInlineCompileResult {
  const absPath = path.resolve(goFilePath);
  const baseDir = path.dirname(absPath);
  const goSource = options?.sourceOverrides?.get(absPath) ?? fs.readFileSync(absPath, "utf8");
  const pkgName = resolveGoPackageName(absPath, goSource, options?.packageName);
  const { regions, programs } = analyzeGoInlineRegions(absPath, goSource, options?.sourceOverrides);
  const intMode = resolveGoIntMode(
    `${regions.map((r) => r.cookedCode ?? r.code).join("\n")}\n${goSource}`,
    options?.intMode,
  );
  const selfDeclSymbols = new Set<string>();
  for (const prog of programs) {
    for (const name of prog.declOrder) {
      const entry = prog.globals.get(name);
      if (entry && entry.tag !== "Law") {
        selfDeclSymbols.add(entry.name);
        selfDeclSymbols.add(entryCanonicalKey(entry));
      }
    }
  }
  const peerSetForSync = (() => {
    if (options?.peerHooFiles === undefined && options?.siblingHooFiles === undefined) return undefined;
    const set = new Set<string>();
    for (const p of options?.peerHooFiles ?? []) set.add(path.resolve(p));
    for (const p of options?.siblingHooFiles ?? []) set.add(path.resolve(p));
    return set;
  })();
  const sibling = collectSiblingHooPackageSymbols(
    baseDir,
    pkgName,
    null,
    options?.packageName,
    peerSetForSync,
    options?.sourceOverrides,
    selfDeclSymbols,
  );
  const suppressSet = sibling.suppress;
  const reserveSet = sibling.reserve;
  const externalMeta = readGoSymbolMeta(options?.externalSamePkgNames);
  const externalGoNames = new Map<string, GoNameBinding>(externalMeta?.entries ?? []);
  if (options?.externalSamePkgGoNames) {
    for (const [k, v] of options.externalSamePkgGoNames) externalGoNames.set(k, v);
  }
  if (options?.externalSamePkgNames) {
    for (const ext of options.externalSamePkgNames) {
      if (ext.startsWith(GO_SYMBOL_META_PREFIX)) continue;
      suppressSet.add(ext);
      reserveSet.add(ext);
    }
  }
  if (externalMeta) {
    for (const key of externalMeta.entries.keys()) suppressSet.add(key);
    for (const name of externalMeta.names) reserveSet.add(name);
  }
  if (options?.reservedSamePkgNames) {
    for (const name of options.reservedSamePkgNames) reserveSet.add(name);
  }
  const userGoDeclNames = collectUserGoDeclarationNames(
    baseDir,
    pkgName,
    options?.sourceOverrides,
  );
  if (userGoDeclNames.has("any")) {
    throw new OwlError(
      "Go",
      "Package declaration 'any' shadows the predeclared type used by generated Go code",
    );
  }
  for (const nm of userGoDeclNames) reserveSet.add(nm);

  const emittedSymbols = collectEmittedGoSymbols(programs, suppressSet);
  const sink: GoSymbolSink = { names: new Set(), entries: new Map() };
  const buildConstraints = extractGoBuildConstraints(goSource);
  const goCode = generateGoFromPrograms(programs, {
    packageName: pkgName,
    sourceName: path.basename(absPath),
    fileSlug: sanitizeFileSlug(absPath),
    intMode,
    ...(buildConstraints.length > 0 ? { buildConstraints } : {}),
    externalSamePkgNames: suppressSet,
    reservedSamePkgNames: reserveSet,
    externalSamePkgGoNames: externalGoNames,
    symbolSink: sink,
  });
  attachGoSymbolMeta(emittedSymbols, sink.names, sink.entries);

  const stubNeed = analyzeHooInlineStubNeed(baseDir, pkgName, options?.sourceOverrides);
  if (stubNeed.conflict !== null) {
    throw new OwlError("Go", stubNeed.conflict);
  }
  const needsInlineStub = stubNeed.needs;
  const isExternalTestOnly = pkgName.endsWith("_test") && !stubNeed.prodUsesAny;
  const stubFileName = isExternalTestOnly
    ? `hoo_inline_${pkgName.replace(/[^A-Za-z0-9_]/g, "_")}.gen_test.go`
    : "hoo_inline.gen.go";

  return {
    goCode,
    outPath: getHooGoOutPath(absPath),
    packageName: pkgName,
    regionCount: regions.length,
    needsInlineStub,
    emittedSymbols,
    generatedGoNames: sink.names,
    generatedGoEntries: sink.entries,
    ...(needsInlineStub
      ? {
          inlineStubCode: generateGoInlineStub(pkgName, stubNeed.constraint),
          inlineStubPath: path.join(baseDir, stubFileName),
        }
      : {}),
  };
}
