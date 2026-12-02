import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { generateHooDts } from "../src/dts_gen.mts";
import { loadHooModule } from "../src/module.mts";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const rootDir = path.resolve(__dirname, "..");

function collectHooFiles(dir: string, out: string[]): void {
  if (!fs.existsSync(dir)) return;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === "node_modules" || entry.name === "dist" || entry.name === ".git") {
      continue;
    }
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      collectHooFiles(full, out);
    } else if (entry.isFile() && entry.name.endsWith(".hoo")) {
      out.push(full);
    }
  }
}

const args = process.argv.slice(2);
const targets: string[] = [];

if (args.length > 0) {
  for (const arg of args) {
    const abs = path.resolve(arg);
    if (fs.existsSync(abs) && fs.statSync(abs).isDirectory()) {
      collectHooFiles(abs, targets);
    } else {
      targets.push(abs);
    }
  }
} else {
  collectHooFiles(path.join(rootDir, "std"), targets);
  collectHooFiles(path.join(rootDir, "examples"), targets);
  collectHooFiles(path.join(rootDir, "test"), targets);
}

for (const hooPath of targets) {
  const meta = loadHooModule(hooPath);
  const dts = generateHooDts(meta, hooPath);
  const dtsPath = path.join(path.dirname(hooPath), `${path.basename(hooPath, ".hoo")}.d.hoo.ts`);
  fs.writeFileSync(dtsPath, dts, "utf8");
  console.log(`Generated ${path.relative(rootDir, dtsPath)}`);
}
