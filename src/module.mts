import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import {
  checkProgram,
  type AnalysisCollector,
  type CheckedProgram,
  type ImportedModuleInfo,
} from "./check.mts";
import { compileCheckedProgram } from "./codegen.mts";
import { OwlError, type Span } from "./errors.mts";
import { parseProgram } from "./parser.mts";

export const OWL_META = Symbol.for("owl.module.meta");

export interface OwlModuleMeta {
  readonly filePath: string;
  readonly uri: string;
  readonly checked: CheckedProgram;
  readonly runtimeExports: Record<string, unknown>;
  readonly defSpans: ReadonlyMap<string, Span>;
  readonly defUris: ReadonlyMap<string, string>;
  readonly recordFieldSpans: ReadonlyMap<string, ReadonlyMap<string, Span>>;
  readonly fieldDefUris: ReadonlyMap<string, ReadonlyMap<string, string>>;
  readonly enumVariantSpans: ReadonlyMap<string, ReadonlyMap<string, Span>>;
  readonly enumVariantDefUris: ReadonlyMap<string, ReadonlyMap<string, string>>;
  readonly revision?: string;
}

export interface LoadHooOptions {
  readonly sourceOverrides?: ReadonlyMap<string, string>;
  readonly stack?: ReadonlyArray<string>;
}

const moduleCache = new Map<
  string,
  {
    readonly depMtimes: ReadonlyMap<string, number>;
    readonly depHashes: ReadonlyMap<string, string>;
    readonly sourceHash: string;
    readonly meta: OwlModuleMeta;
  }
>();

function hashOwlText(text: string): string {
  let h = 2166136261;
  for (let i = 0; i < text.length; i++) {
    h ^= text.charCodeAt(i);
    h = Math.imul(h, 16777619) >>> 0;
  }
  return `${text.length}:${h.toString(36)}`;
}

function isGenuineOwlMeta(candidate: unknown): candidate is OwlModuleMeta {
  if (typeof candidate !== "object" || candidate === null) {
    return false;
  }
  const c = candidate as Partial<OwlModuleMeta>;
  return Boolean(
    c.checked &&
      typeof c.checked === "object" &&
      c.checked.globals instanceof Map &&
      c.checked.enumDefs instanceof Map,
  );
}

const linkedHooMetaByToken = new Map<string, OwlModuleMeta>();

export function bindLinkedHooModule(token: string, meta: OwlModuleMeta): void {
  linkedHooMetaByToken.set(token, meta);
}

export function loadLinkedHooModule(token: string, filePath: string): OwlModuleMeta {
  const linked = linkedHooMetaByToken.get(token);
  if (linked) {
    linkedHooMetaByToken.delete(token);
    return linked;
  }
  return loadHooModule(filePath);
}

export function extractOwlMeta(mod: unknown): OwlModuleMeta | null {
  if (typeof mod !== "object" || mod === null) {
    return null;
  }
  const rec = mod as Record<PropertyKey, unknown>;
  const direct = rec[OWL_META];
  if (isGenuineOwlMeta(direct)) {
    return direct;
  }
  const def = rec.default;
  if (typeof def === "object" && def !== null) {
    const nested = (def as Record<PropertyKey, unknown>)[OWL_META];
    if (isGenuineOwlMeta(nested)) {
      return nested;
    }
  }
  const named = rec.__owlMeta;
  if (isGenuineOwlMeta(named)) {
    return named;
  }
  return null;
}

export function attachOwlMeta<T extends Record<string, unknown>>(obj: T, meta: OwlModuleMeta): T {
  Object.defineProperty(obj, OWL_META, {
    value: meta,
    enumerable: false,
    configurable: false,
    writable: false,
  });
  return obj;
}

export function metaToImportedInfo(meta: OwlModuleMeta): ImportedModuleInfo {
  return {
    checked: meta.checked,
    uri: meta.uri,
    defSpans: meta.defSpans,
    defUris: meta.defUris,
    recordFieldSpans: meta.recordFieldSpans,
    fieldDefUris: meta.fieldDefUris,
    enumVariantSpans: meta.enumVariantSpans,
    enumVariantDefUris: meta.enumVariantDefUris,
  };
}

function createStrictSpanCollector(): AnalysisCollector {
  return {
    diagnostics: [],
    hovers: [],
    defSpans: new Map(),
    defUris: new Map(),
    recordFieldSpans: new Map(),
    fieldDefUris: new Map(),
    enumVariantSpans: new Map(),
    enumVariantDefUris: new Map(),
    completionToken: "__owl_unused_token__",
    completionHit: null,
    moduleCompletionHit: null,
    scopeAtCompletion: [],
  };
}

function isCachedEntryFresh(
  depMtimes: ReadonlyMap<string, number>,
  depHashes: ReadonlyMap<string, string>,
): boolean {
  for (const [depPath, expectedMtime] of depMtimes) {
    try {
      if (fs.statSync(depPath).mtimeMs !== expectedMtime) {
        return false;
      }
    } catch {
      return false;
    }
  }
  for (const [depPath, expectedHash] of depHashes) {
    try {
      if (hashOwlText(fs.readFileSync(depPath, "utf8")) !== expectedHash) {
        return false;
      }
    } catch {
      return false;
    }
  }
  return true;
}

function checkProgramStrictWithSpans(
  source: string,
  moduleId: string,
  importResolver: (specifier: string, span: Span) => ImportedModuleInfo,
  preParsedDecls?: ReturnType<typeof parseProgram>,
): {
  readonly checked: CheckedProgram;
  readonly spans: AnalysisCollector;
} {
  const collector = createStrictSpanCollector();
  const decls = preParsedDecls ?? parseProgram(source);
  const checked = checkProgram(decls, source, collector, { moduleId, importResolver });
  if (collector.diagnostics.length > 0) {
    const first = collector.diagnostics[0]!;
    throw new OwlError(first.phase, first.message, source, first.span);
  }
  return { checked, spans: collector };
}

export interface LoadHooInternalOptions extends LoadHooOptions {
  readonly collectDepMtimes?: Map<string, number>;
  readonly collectDepHashes?: Map<string, string>;
}

export function loadHooModule(filePath: string, options?: LoadHooInternalOptions): OwlModuleMeta {
  const absPath = path.resolve(filePath);
  const stack = options?.stack ?? [];
  if (stack.includes(absPath)) {
    const cycle = [...stack, absPath].map((p) => path.basename(p)).join(" -> ");
    throw new OwlError("Module", `Circular Owl import detected: ${cycle}`);
  }

  const useCache = !options?.sourceOverrides || options.sourceOverrides.size === 0;
  let mtimeMs = -1;
  let sourceHash = "";
  let source = options?.sourceOverrides?.get(absPath);

  if (source === undefined) {
    const stat = fs.statSync(absPath);
    mtimeMs = stat.mtimeMs;
    options?.collectDepMtimes?.set(absPath, mtimeMs);
    const cached = useCache ? moduleCache.get(absPath) : undefined;
    if (cached && isCachedEntryFresh(cached.depMtimes, cached.depHashes)) {
      if (options?.collectDepMtimes) {
        for (const [dp, mt] of cached.depMtimes) {
          options.collectDepMtimes.set(dp, mt);
        }
      }
      if (options?.collectDepHashes) {
        for (const [dp, hash] of cached.depHashes) {
          options.collectDepHashes.set(dp, hash);
        }
      }
      return cached.meta;
    }
    source = fs.readFileSync(absPath, "utf8");
    sourceHash = hashOwlText(source);
    options?.collectDepHashes?.set(absPath, sourceHash);
  }

  const uri = pathToFileURL(absPath).href;
  const nextStack = [...stack, absPath];
  const depMtimes = new Map<string, number>();
  if (mtimeMs >= 0) {
    depMtimes.set(absPath, mtimeMs);
  }
  const depHashes = new Map<string, string>();
  if (sourceHash) {
    depHashes.set(absPath, sourceHash);
  }
  const decls = parseProgram(source);
  const preloadedBySpecifier = new Map<string, ImportedModuleInfo>();
  const preloadedByPath = new Map<string, OwlModuleMeta>();
  const depRevisions: string[] = [];
  const loadImported = (specifier: string, span: Span): OwlModuleMeta => {
    const resolved = path.resolve(path.dirname(absPath), specifier);
    const existing = preloadedByPath.get(resolved);
    if (existing) return existing;
    try {
      const childMeta = loadHooModule(resolved, {
        ...(options?.sourceOverrides ? { sourceOverrides: options.sourceOverrides } : {}),
        stack: nextStack,
        collectDepMtimes: depMtimes,
        collectDepHashes: depHashes,
      });
      preloadedByPath.set(resolved, childMeta);
      return childMeta;
    } catch (err) {
      if (err instanceof OwlError) {
        throw err;
      }
      const msg = err instanceof Error ? err.message : String(err);
      throw new OwlError("Module", `Failed to import '${specifier}': ${msg}`, source, span);
    }
  };
  for (const decl of decls) {
    if (decl.tag !== "ImportDecl") continue;
    const childMeta = loadImported(decl.specifier, decl.specifierSpan);
    if (!preloadedBySpecifier.has(decl.specifier)) {
      preloadedBySpecifier.set(decl.specifier, metaToImportedInfo(childMeta));
    }
    depRevisions.push(`${path.resolve(path.dirname(absPath), decl.specifier)}\u0000${childMeta.revision ?? childMeta.uri}`);
  }
  let sourceRevision = 0;
  {
    let h = 2166136261;
    const revisionInput = `${source}\u0000${depRevisions.slice().sort().join("\u0000")}`;
    for (let i = 0; i < revisionInput.length; i++) {
      h ^= revisionInput.charCodeAt(i);
      h = Math.imul(h, 16777619) >>> 0;
    }
    sourceRevision = h;
  }
  const moduleIdentity = `${uri}#rev-${sourceRevision.toString(36)}`;

  const { checked, spans } = checkProgramStrictWithSpans(
    source,
    moduleIdentity,
    (specifier, span) => {
      const existing = preloadedBySpecifier.get(specifier);
      if (existing) return existing;
      return metaToImportedInfo(loadImported(specifier, span));
    },
    decls,
  );

  if (options?.collectDepMtimes) {
    for (const [dp, mt] of depMtimes) {
      options.collectDepMtimes.set(dp, mt);
    }
  }
  if (options?.collectDepHashes) {
    for (const [dp, hash] of depHashes) {
      options.collectDepHashes.set(dp, hash);
    }
  }

  const runtimeExports = compileCheckedProgram(checked);
  const meta: OwlModuleMeta = {
    filePath: absPath,
    uri,
    checked,
    runtimeExports,
    defSpans: spans.defSpans,
    defUris: spans.defUris,
    recordFieldSpans: spans.recordFieldSpans,
    fieldDefUris: spans.fieldDefUris,
    enumVariantSpans: spans.enumVariantSpans,
    enumVariantDefUris: spans.enumVariantDefUris,
    revision: moduleIdentity,
  };
  attachOwlMeta(runtimeExports, meta);

  if (useCache && mtimeMs >= 0) {
    moduleCache.set(absPath, { depMtimes, depHashes, sourceHash: hashOwlText(source), meta });
  }
  return meta;
}
