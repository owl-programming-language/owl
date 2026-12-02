import { registerHooks } from "node:module";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { loadHooModule } from "./module.mts";

const selfPath = fileURLToPath(import.meta.url);
const moduleExt = selfPath.endsWith(".mts") ? ".mts" : ".mjs";
const moduleUrl = pathToFileURL(path.resolve(path.dirname(selfPath), `module${moduleExt}`)).href;

let registered = false;

export function registerHooLoader(): void {
  if (registered) {
    return;
  }
  registered = true;
  registerHooks({
    load(url, context, nextLoad) {
      if (url.startsWith("file://") && url.endsWith(".hoo")) {
        const filePath = fileURLToPath(url);
        const meta = loadHooModule(filePath);
        const exportNames = Object.keys(meta.runtimeExports);
        const lines = [
          `import { loadHooModule } from ${JSON.stringify(moduleUrl)};`,
          `const __meta = loadHooModule(${JSON.stringify(filePath)});`,
          `export const __owlMeta = __meta;`,
          `export const $types = undefined;`,
          ...exportNames.map(
            (name) => `export const ${name} = __meta.runtimeExports[${JSON.stringify(name)}];`,
          ),
          `export default __meta.runtimeExports;`,
        ];
        return {
          format: "module",
          shortCircuit: true,
          source: lines.join("\n"),
        };
      }
      return nextLoad(url, context);
    },
  });
}

registerHooLoader();
