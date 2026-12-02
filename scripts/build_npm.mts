import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const rootDir = path.resolve(__dirname, "..");
const distDir = path.join(rootDir, "dist");
const owlLangDir = path.join(rootDir, "packages", "owl-lang");

fs.rmSync(distDir, { recursive: true, force: true });

const tscBin = path.join(
  rootDir,
  "node_modules",
  ".bin",
  process.platform === "win32" ? "tsc.cmd" : "tsc",
);
const tscRes = spawnSync(tscBin, ["-p", path.join(rootDir, "tsconfig.build.json")], {
  cwd: rootDir,
  stdio: "inherit",
});
if (tscRes.status !== 0) {
  process.exit(tscRes.status ?? 1);
}

const rootCliPath = path.join(distDir, "cli.mjs");
const mirrorCliPath = path.join(owlLangDir, "cli.mjs");
if (fs.existsSync(rootCliPath)) {
  fs.chmodSync(rootCliPath, 0o755);
}
if (fs.existsSync(mirrorCliPath)) {
  fs.chmodSync(mirrorCliPath, 0o755);
}

// Mirror LICENSE, README.md, and std/ into packages/owl-lang
fs.copyFileSync(path.join(rootDir, "LICENSE"), path.join(owlLangDir, "LICENSE"));
fs.copyFileSync(path.join(rootDir, "README.md"), path.join(owlLangDir, "README.md"));

const mirrorStdDir = path.join(owlLangDir, "std");
fs.rmSync(mirrorStdDir, { recursive: true, force: true });
fs.mkdirSync(mirrorStdDir, { recursive: true });
for (const entry of fs.readdirSync(path.join(rootDir, "std"), { withFileTypes: true })) {
  if (!entry.isFile()) continue;
  const srcPath = path.join(rootDir, "std", entry.name);
  const dstPath = path.join(mirrorStdDir, entry.name);
  if (entry.name.endsWith(".d.hoo.ts")) {
    const content = fs.readFileSync(srcPath, "utf8");
    fs.writeFileSync(dstPath, content.replaceAll('"@owl-lang/owl"', '"owl-lang"'), "utf8");
  } else {
    fs.copyFileSync(srcPath, dstPath);
  }
}

console.log("Built @owl-lang/owl into dist/ and synced packages/owl-lang/");
