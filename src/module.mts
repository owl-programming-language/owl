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
}

export interface LoadHooOptions {
  readonly sourceOverrides?: ReadonlyMap<string, string>;
  readonly stack?: ReadonlyArray<string>;
}

const moduleCache = new Map<
  string,
  { readonly depMtimes: ReadonlyMap<string, number>; readonly meta: OwlModuleMeta }
>();

export function extractOwlMeta(mod: unknown): OwlModuleMeta | null {
  if (typeof mod !== "object" || mod === null) {
    return null;
  }
  const rec = mod as Record<PropertyKey, unknown>;
  const direct = rec[OWL_META];
  if (direct && typeof direct === "object") {
    return direct as OwlModuleMeta;
  }
  const named = rec.__owlMeta;
  if (named && typeof named === "object") {
    return named as OwlModuleMeta;
  }
  const def = rec.default;
  if (typeof def === "object" && def !== null) {
    const nested = (def as Record<PropertyKey, unknown>)[OWL_META];
    if (nested && typeof nested === "object") {
      return nested as OwlModuleMeta;
    }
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

function isCachedEntryFresh(depMtimes: ReadonlyMap<string, number>): boolean {
  for (const [depPath, expectedMtime] of depMtimes) {
    try {
      if (fs.statSync(depPath).mtimeMs !== expectedMtime) {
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
): {
  readonly checked: CheckedProgram;
  readonly spans: AnalysisCollector;
} {
  const collector = createStrictSpanCollector();
  const decls = parseProgram(source);
  const checked = checkProgram(decls, source, collector, { moduleId, importResolver });
  if (collector.diagnostics.length > 0) {
    const first = collector.diagnostics[0]!;
    throw new OwlError(first.phase, first.message, source, first.span);
  }
  return { checked, spans: collector };
}

export interface LoadHooInternalOptions extends LoadHooOptions {
  readonly collectDepMtimes?: Map<string, number>;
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
  let source = options?.sourceOverrides?.get(absPath);

  if (source === undefined) {
    const stat = fs.statSync(absPath);
    mtimeMs = stat.mtimeMs;
    options?.collectDepMtimes?.set(absPath, mtimeMs);
    const cached = useCache ? moduleCache.get(absPath) : undefined;
    if (cached && isCachedEntryFresh(cached.depMtimes)) {
      if (options?.collectDepMtimes) {
        for (const [dp, mt] of cached.depMtimes) {
          options.collectDepMtimes.set(dp, mt);
        }
      }
      return cached.meta;
    }
    source = fs.readFileSync(absPath, "utf8");
  }

  const uri = pathToFileURL(absPath).href;
  const nextStack = [...stack, absPath];
  const depMtimes = new Map<string, number>();
  if (mtimeMs >= 0) {
    depMtimes.set(absPath, mtimeMs);
  }

  const { checked, spans } = checkProgramStrictWithSpans(source, uri, (specifier, span) => {
    const resolved = path.resolve(path.dirname(absPath), specifier);
    try {
      const childMeta = loadHooModule(resolved, {
        ...(options?.sourceOverrides ? { sourceOverrides: options.sourceOverrides } : {}),
        stack: nextStack,
        collectDepMtimes: depMtimes,
      });
      return metaToImportedInfo(childMeta);
    } catch (err) {
      if (err instanceof OwlError) {
        throw err;
      }
      const msg = err instanceof Error ? err.message : String(err);
      throw new OwlError("Module", `Failed to import '${specifier}': ${msg}`, source, span);
    }
  });

  if (options?.collectDepMtimes) {
    for (const [dp, mt] of depMtimes) {
      options.collectDepMtimes.set(dp, mt);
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
  };
  attachOwlMeta(runtimeExports, meta);

  if (useCache && mtimeMs >= 0) {
    moduleCache.set(absPath, { depMtimes, meta });
  }
  return meta;
}
