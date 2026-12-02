import { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { loadHooModule } from "./module.mts";

const selfPath = fileURLToPath(import.meta.url);
const moduleExt = selfPath.endsWith(".mts") ? ".mts" : ".mjs";
const moduleUrl = pathToFileURL(path.resolve(path.dirname(selfPath), `module${moduleExt}`)).href;

let registered = false;

function compileHooToEsm(filePath: string): string {
  const meta = loadHooModule(filePath);
  const exportNames = Object.keys(meta.runtimeExports);
  return [
    `import { loadHooModule } from ${JSON.stringify(moduleUrl)};`,
    `const __meta = loadHooModule(${JSON.stringify(filePath)});`,
    `export const __owlMeta = __meta;`,
    `export const $types = undefined;`,
    ...exportNames.map(
      (name) => `export const ${name} = __meta.runtimeExports[${JSON.stringify(name)}];`,
    ),
    `export default __meta.runtimeExports;`,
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
          contents: compileHooToEsm(filePath),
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
        if (url.startsWith("file://") && url.endsWith(".hoo")) {
          const filePath = fileURLToPath(url);
          return {
            format: "module",
            shortCircuit: true,
            source: compileHooToEsm(filePath),
          };
        }
        return nextLoad(url, context);
      },
    });
  }
}

registerHooLoader();
