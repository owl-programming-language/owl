import fs from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const rootDir = path.resolve(__dirname, "..");
const extDir = path.join(rootDir, "editors", "vscode");
const distDir = path.join(extDir, "dist");

await fs.mkdir(distDir, { recursive: true });
await fs.copyFile(path.join(rootDir, "LICENSE"), path.join(extDir, "LICENSE"));

await Promise.all([
  build({
    entryPoints: [path.join(extDir, "src", "extension.mts")],
    outfile: path.join(distDir, "extension.cjs"),
    bundle: true,
    platform: "node",
    format: "cjs",
    target: "node20",
    external: ["vscode"],
    sourcemap: true,
  }),
  build({
    entryPoints: [path.join(rootDir, "src", "lsp", "server.mts")],
    outfile: path.join(distDir, "server.cjs"),
    bundle: true,
    platform: "node",
    format: "cjs",
    target: "node20",
    sourcemap: true,
  }),
]);

console.log("Built VS Code extension and Owl LSP server into editors/vscode/dist/");
