import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  compileGoInlineFileToGo,
  compileHooFileToGo,
  shouldAutoSyncHooGo,
} from "../src/go_gen.mts";
import { extractHooRegions } from "../src/lsp/regions.mts";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const rootDir = path.resolve(__dirname, "..");

interface ParsedArgs {
  readonly check: boolean;
  readonly packageName?: string;
  readonly inputs: string[];
}

function parseCliArgs(argv: ReadonlyArray<string>): ParsedArgs {
  let check = false;
  let packageName: string | undefined;
  const inputs: string[] = [];

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === "--") {
      continue;
    } else if (arg === "--check") {
      check = true;
    } else if (arg === "--package") {
      const next = argv[i + 1];
      if (!next) {
        throw new Error("--package requires a Go package name argument");
      }
      packageName = next;
      i += 1;
    } else if (arg.startsWith("--package=")) {
      packageName = arg.slice("--package=".length);
    } else {
      inputs.push(arg);
    }
  }

  return {
    check,
    ...(packageName !== undefined ? { packageName } : {}),
    inputs,
  };
}

function collectDirTargets(
  dir: string,
  hooFiles: string[],
  goFiles: string[],
): void {
  if (!fs.existsSync(dir)) return;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === "node_modules" || entry.name === "dist" || entry.name === ".git") {
      continue;
    }
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      collectDirTargets(full, hooFiles, goFiles);
    } else if (entry.isFile()) {
      if (entry.name.endsWith(".hoo")) {
        const src = fs.readFileSync(full, "utf8");
        if (shouldAutoSyncHooGo(full, src)) {
          hooFiles.push(full);
        }
      } else if (
        entry.name.endsWith(".go") &&
        !/_hoo\.gen(?:_[A-Za-z0-9_]+)*\.go$/.test(entry.name) &&
        !/_inline_hoo(?:_[A-Za-z0-9_]+)*\.gen(?:_[A-Za-z0-9_]+)*\.go$/.test(entry.name) &&
        entry.name !== "hoo_inline.gen.go" &&
        !/^hoo_inline(?:_.+)?\.gen_test\.go$/.test(entry.name)
      ) {
        const src = fs.readFileSync(full, "utf8");
        if (extractHooRegions(src, { language: "go" }).length > 0) {
          goFiles.push(full);
        }
      }
    }
  }
}

const parsed = parseCliArgs(process.argv.slice(2));
const explicitHooFiles: string[] = [];
const goFiles: string[] = [];

if (parsed.inputs.length > 0) {
  for (const raw of parsed.inputs) {
    const abs = path.resolve(raw);
    if (!fs.existsSync(abs)) {
      throw new Error(`Path not found: ${raw}`);
    }
    if (fs.statSync(abs).isDirectory()) {
      collectDirTargets(abs, explicitHooFiles, goFiles);
    } else if (abs.endsWith(".hoo")) {
      explicitHooFiles.push(abs);
    } else if (abs.endsWith(".go")) {
      goFiles.push(abs);
    } else {
      throw new Error(`Unsupported file extension for hoo:go: ${raw}`);
    }
  }
} else {
  collectDirTargets(path.join(rootDir, "examples"), explicitHooFiles, goFiles);
  collectDirTargets(path.join(rootDir, "test"), explicitHooFiles, goFiles);
}

const pendingWrites = new Map<string, string>();

for (const hooPath of explicitHooFiles) {
  const res = compileHooFileToGo(hooPath, {
    ...(parsed.packageName !== undefined ? { packageName: parsed.packageName } : {}),
    siblingHooFiles: explicitHooFiles,
  });
  pendingWrites.set(res.outPath, res.goCode);
}

for (const goPath of goFiles) {
  const src = fs.readFileSync(goPath, "utf8");
  if (extractHooRegions(src, { language: "go" }).length === 0) {
    continue;
  }
  const res = compileGoInlineFileToGo(goPath, {
    ...(parsed.packageName !== undefined ? { packageName: parsed.packageName } : {}),
    siblingHooFiles: explicitHooFiles,
  });
  pendingWrites.set(res.outPath, res.goCode);
  if (res.needsInlineStub && res.inlineStubPath && res.inlineStubCode) {
    pendingWrites.set(res.inlineStubPath, res.inlineStubCode);
  }
}

let staleCount = 0;
for (const [outPath, content] of pendingWrites) {
  const prev = fs.existsSync(outPath) ? fs.readFileSync(outPath, "utf8") : null;
  const rel = path.relative(rootDir, outPath) || outPath;
  if (parsed.check) {
    if (prev !== content) {
      staleCount += 1;
      console.error(`Out of date: ${rel}`);
    }
  } else {
    if (prev !== content) {
      fs.writeFileSync(outPath, content, "utf8");
      console.log(`Generated ${rel}`);
    } else {
      console.log(`Up to date: ${rel}`);
    }
  }
}

if (parsed.check && staleCount > 0) {
  console.error(`${staleCount} generated Go file(s) out of date. Run 'pnpm run hoo:go'.`);
  process.exit(1);
}
if (parsed.check) {
  console.log(`Verified ${pendingWrites.size} generated Go file(s) up to date.`);
}
