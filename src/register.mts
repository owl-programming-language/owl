import { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { bindLinkedHooModule, loadHooModule, type OwlModuleMeta } from "./module.mts";

const selfPath = fileURLToPath(import.meta.url);
const moduleExt = selfPath.endsWith(".mts") ? ".mts" : ".mjs";
const moduleUrl = pathToFileURL(path.resolve(path.dirname(selfPath), `module${moduleExt}`)).href;

let registered = false;
let linkedModuleTokenCounter = 0;

const JS_RESERVED_EXPORTS = new Set([
  "break", "case", "catch", "class", "const", "continue", "debugger", "default",
  "delete", "do", "else", "enum", "export", "extends", "false", "finally", "for",
  "function", "if", "import", "in", "instanceof", "new", "null", "return", "super",
  "switch", "this", "throw", "true", "try", "typeof", "var", "void", "while",
  "with", "yield", "let", "static", "implements", "interface", "package",
  "private", "protected", "public", "await", "eval", "arguments",
  "undefined", "NaN", "Infinity",
]);

function makeFreshHelperIdent(base: string, forbidden: Set<string>): string {
  let candidate = base;
  let idx = 1;
  while (forbidden.has(candidate) || JS_RESERVED_EXPORTS.has(candidate)) {
    candidate = `${base}_${idx}`;
    idx += 1;
  }
  forbidden.add(candidate);
  return candidate;
}

function compileHooToEsm(filePath: string, meta: OwlModuleMeta): string {
  linkedModuleTokenCounter += 1;
  const linkedToken = `owl-link-${process.pid}-${linkedModuleTokenCounter}-${Date.now()}-${Math.random().toString(36).slice(2)}`;
  bindLinkedHooModule(linkedToken, meta);
  const exportNames = Object.keys(meta.runtimeExports);
  const usedIdents = new Set<string>(exportNames);
  const loadFnIdent = makeFreshHelperIdent("__owlLoadHooModule__", usedIdents);
  const metaIdent = makeFreshHelperIdent("__owlLoadedMeta__", usedIdents);
  const exportLines: string[] = [];
  if (!exportNames.includes("__owlMeta")) {
    exportLines.push(`export const __owlMeta = ${metaIdent};`);
  }
  if (!exportNames.includes("$types")) {
    exportLines.push(`export const $types = undefined;`);
  }
  exportNames.forEach((name, idx) => {
    if (name === "default") {
      return;
    }
    // Avoid exporting a callable `then` on the ESM namespace so dynamic `await import(...)`
    // does not trigger Promise thenable assimilation (accessible via `M.default.then`).
    if (name === "then" && typeof meta.runtimeExports[name] === "function") {
      return;
    }
    if (JS_RESERVED_EXPORTS.has(name) || !/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(name)) {
      const localTmp = makeFreshHelperIdent(`__owl_exp_${idx}__`, usedIdents);
      exportLines.push(`const ${localTmp} = ${metaIdent}.runtimeExports[${JSON.stringify(name)}];`);
      exportLines.push(`export { ${localTmp} as ${JSON.stringify(name)} };`);
    } else {
      exportLines.push(`export const ${name} = ${metaIdent}.runtimeExports[${JSON.stringify(name)}];`);
    }
  });
  return [
    `import { loadLinkedHooModule as ${loadFnIdent} } from ${JSON.stringify(moduleUrl)};`,
    `const ${metaIdent} = ${loadFnIdent}(${JSON.stringify(linkedToken)}, ${JSON.stringify(filePath)});`,
    ...exportLines,
    `export default ${metaIdent}.runtimeExports;`,
  ].join("\n");
}

interface BunLike {
  readonly plugin?: (plugin: {
    readonly name: string;
    readonly setup: (build: {
      readonly onLoad: (
        opts: { readonly filter: RegExp },
        cb: (args: { readonly path: string }) => { readonly contents: string; readonly loader: "js" },
      ) => void;
    }) => void;
  }) => void;
}

export function registerHooLoader(): void {
  if (registered) {
    return;
  }
  registered = true;

  const bun = (globalThis as { readonly Bun?: BunLike }).Bun;
  if (bun && typeof bun.plugin === "function") {
    bun.plugin({
      name: "owl-hoo-loader",
      setup(build) {
        build.onLoad({ filter: /\.hoo$/ }, ({ path: filePath }) => ({
          contents: compileHooToEsm(filePath, loadHooModule(filePath)),
          loader: "js",
        }));
      },
    });
    return;
  }

  const req = createRequire(import.meta.url);
  const nodeModule = req("node:module") as {
    readonly registerHooks?: (hooks: {
      readonly load: (
        url: string,
        context: unknown,
        nextLoad: (url: string, context: unknown) => unknown,
      ) => unknown;
    }) => void;
  };
  if (typeof nodeModule.registerHooks === "function") {
    nodeModule.registerHooks({
      load(url, context, nextLoad) {
        let filePath: string | null = null;
        if (url.startsWith("file://")) {
          try {
            const parsed = new URL(url);
            const decodedPathname = decodeURIComponent(parsed.pathname);
            if (decodedPathname.endsWith(".hoo")) {
              filePath = fileURLToPath(parsed);
            }
          } catch {
            filePath = null;
          }
        }
        if (filePath !== null) {
          const importAttrs = (context as { readonly importAttributes?: Readonly<Record<string, string>> }).importAttributes;
          if (importAttrs && typeof importAttrs === "object") {
            for (const [key, value] of Object.entries(importAttrs)) {
              if (key === "type" && value === "json") {
                const err = new Error(`Module ${JSON.stringify(url)} is not of type "json"`) as Error & { code?: string };
                err.code = "ERR_IMPORT_ATTRIBUTE_TYPE_INCOMPATIBLE";
                throw err;
              }
              const err = new Error(
                `Import attribute "${key}" with value "${value}" is not supported in ${url}`,
              ) as Error & { code?: string };
              err.code = "ERR_IMPORT_ATTRIBUTE_UNSUPPORTED";
              throw err;
            }
          }
          const meta = loadHooModule(filePath);
          return {
            format: "module",
            shortCircuit: true,
            source: compileHooToEsm(filePath, meta),
          };
        }
        return nextLoad(url, context);
      },
    });
  }
}

registerHooLoader();
