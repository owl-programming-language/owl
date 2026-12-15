import {
  checkProgram,
  type CheckOptions,
  type CheckedProgram,
  type ImportedModuleInfo,
} from "./check.mts";
import { compileCheckedProgram } from "./codegen.mts";
import { generateHooDts } from "./dts_gen.mts";
import { OwlError } from "./errors.mts";
import {
  analyzeGoInlineRegions,
  compileGoInlineFileToGo,
  compileHooFileToGo,
  generateGoFromPrograms,
  generateGoInlineStub,
  generateHooGo,
  getHooGoOutPath,
  resolveGoIntMode,
  resolveGoPackageName,
  shouldAutoSyncHooGo,
  type GenerateGoOptions,
  type GoInlineCompileResult,
  type GoIntMode,
  type GoSymbolOrigin,
  type HooToGoCompileResult,
} from "./go_gen.mts";
import {
  compileHooFileToLean,
  generateLeanFromHoo,
  resolveLeanBin,
  verifyLeanCode,
  type GenerateLeanOptions,
  type HooToLeanResult,
  type LeanVerifyResult,
} from "./lean_gen.mts";
import {
  attachOwlMeta,
  extractOwlMeta,
  loadHooModule,
  metaToImportedInfo,
  OWL_META,
  type OwlModuleMeta,
} from "./module.mts";
import { owlIntDiv, owlIntMod, owlNatDiv, owlNatMod } from "./nbe.mts";
import { parseProgram } from "./parser.mts";
import {
  DEFAULT_ROOST_TOML,
  loadRoostConfig,
  parseRoostToml,
  type LoadedRoost,
  type RoostConfig,
} from "./roost.mts";
import {
  compileHooFileToTs,
  generateHooTs,
  getHooTsOutPath,
  type HooToTsCompileResult,
} from "./ts_gen.mts";
import { OWL_TYPE_MAP } from "./ts_types.mts";
import type { HooModule, InferTypes, OwlPhantom, OwlProof } from "./ts_types.mts";

export {
  DEFAULT_ROOST_TOML,
  OWL_META,
  OWL_TYPE_MAP,
  OwlError,
  analyzeGoInlineRegions,
  compileGoInlineFileToGo,
  compileHooFileToGo,
  compileHooFileToLean,
  compileHooFileToTs,
  generateGoFromPrograms,
  generateGoInlineStub,
  generateHooDts,
  generateHooGo,
  generateHooTs,
  generateLeanFromHoo,
  getHooGoOutPath,
  getHooTsOutPath,
  loadHooModule,
  loadRoostConfig,
  owlIntDiv,
  owlIntMod,
  owlNatDiv,
  owlNatMod,
  parseRoostToml,
  resolveGoIntMode,
  resolveGoPackageName,
  resolveLeanBin,
  shouldAutoSyncHooGo,
  verifyLeanCode,
  type GenerateGoOptions,
  type GenerateLeanOptions,
  type GoInlineCompileResult,
  type GoIntMode,
  type GoSymbolOrigin,
  type HooModule,
  type HooToGoCompileResult,
  type HooToLeanResult,
  type HooToTsCompileResult,
  type InferTypes,
  type LeanVerifyResult,
  type LoadedRoost,
  type OwlModuleMeta,
  type OwlPhantom,
  type OwlProof,
  type RoostConfig,
};

export function inspectHoo(code: string, options?: CheckOptions): CheckedProgram {
  const decls = parseProgram(code);
  return checkProgram(decls, code, undefined, options);
}

export function hoo<const Code extends string>(code: Code): HooModule<Code>;
export function hoo<const Deps extends Record<string, object>, const Code extends string>(
  deps: Deps,
  code: Code,
): HooModule<Code, Deps>;
export function hoo(
  codeOrDeps: string | Record<string, object>,
  maybeCode?: string,
): unknown {
  let code: string;
  const modules = new Map<string, ImportedModuleInfo>();

  if (typeof codeOrDeps === "string") {
    code = codeOrDeps;
  } else {
    code = maybeCode ?? "";
    for (const [alias, depObj] of Object.entries(codeOrDeps)) {
      const depMeta = extractOwlMeta(depObj);
      if (!depMeta) {
        throw new OwlError(
          "Module",
          `Dependency '${alias}' passed to hoo(deps, code) is not an Owl module or .hoo import`,
        );
      }
      modules.set(alias, metaToImportedInfo(depMeta));
    }
  }

  const options: CheckOptions | undefined = modules.size > 0 ? { modules } : undefined;
  const checked = inspectHoo(code, options);
  const runtimeExports = compileCheckedProgram(checked);
  const meta: OwlModuleMeta = {
    filePath: "<inline>",
    uri: "",
    checked,
    runtimeExports,
    defSpans: new Map(),
    defUris: new Map(),
    recordFieldSpans: new Map(),
    fieldDefUris: new Map(),
    enumVariantSpans: new Map(),
    enumVariantDefUris: new Map(),
  };
  return attachOwlMeta(runtimeExports, meta);
}
