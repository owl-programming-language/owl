#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { checkProgram, type ImportedModuleInfo } from "./check.mts";
import { generateHooDts } from "./dts_gen.mts";
import { OwlError } from "./errors.mts";
import {
  analyzeGoInlineRegions,
  compileGoInlineFileToGo,
  compileHooFileToGo,
  resolveGoIntMode,
  shouldAutoSyncHooGo,
  type GoIntMode,
} from "./go_gen.mts";
import {
  compileHooFileToLean,
  generateLeanFromHoo,
  resolveLeanBin,
  verifyLeanCode,
} from "./lean_gen.mts";
import { extractHooRegions, extractTsImports } from "./lsp/regions.mts";
import { loadHooModule, metaToImportedInfo } from "./module.mts";
import { parseProgram } from "./parser.mts";
import { DEFAULT_ROOST_TOML, loadRoostConfig } from "./roost.mts";
import { compileHooFileToTs } from "./ts_gen.mts";

function readCliVersion(): string {
  let dir = path.dirname(fileURLToPath(import.meta.url));
  for (let i = 0; i < 6; i++) {
    const pkgPath = path.join(dir, "package.json");
    if (fs.existsSync(pkgPath)) {
      try {
        const parsed = JSON.parse(fs.readFileSync(pkgPath, "utf8")) as { version?: string };
        if (parsed.version) return parsed.version;
      } catch {
        // ignore and continue searching
      }
    }
    const parent = path.dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return "0.2.0";
}

function printHelp(): void {
  console.log(`owl v${readCliVersion()} — The Owl Programming Language

Usage:
  owl init [--force]               Create a Roost.toml manifest in the current directory
  owl check [paths...]             Verify .hoo files and inline TS/Go Owl blocks
  owl cast [paths...] [options]    Cast verified pellets (.d.hoo.ts, *_hoo.gen.mts, *_hoo.gen.go, .pellet.json, .lean)
  owl build [paths...] [options]   Alias for 'owl cast'
  owl verify [paths...]            Cross-verify .hoo and inline TS/Go laws against Lean 4
  owl --version                    Print version
  owl --help                       Show this help

Cast options:
  --dts                            Emit TypeScript declaration pellets (*.d.hoo.ts)
  --ts                             Emit standalone TypeScript runtime pellets (*_hoo.gen.mts)
  --go                             Emit Go guardrail pellets (*_hoo.gen.go, *_inline_hoo.gen.go)
  --go-bigint                      Use math/big (*big.Int) in emitted Go pellets
  --ir                             Emit normalized JSON IR pellets (*.pellet.json)
  --lean                           Emit Lean 4 cross-verification files (*.lean)
  --package <name>                 Override generated Go package name
  --check                          Verify existing pellets are up to date without writing`);
}

interface CollectedFiles {
  readonly hooFiles: string[];
  readonly goFiles: string[];
  readonly tsFiles: string[];
}

function isGeneratedGoFile(name: string): boolean {
  return (
    name.endsWith("_hoo.gen.go") ||
    name.endsWith("_inline_hoo.gen.go") ||
    name === "hoo_inline.gen.go"
  );
}

function isGeneratedTsFile(name: string): boolean {
  return (
    name.endsWith(".d.ts") ||
    name.endsWith(".d.mts") ||
    name.endsWith(".d.cts") ||
    name.endsWith(".d.hoo.ts") ||
    name.endsWith("_hoo.gen.mts") ||
    name.endsWith("_hoo.gen.ts")
  );
}

function walkScanDir(dir: string, out: CollectedFiles): void {
  if (!fs.existsSync(dir)) return;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    if (
      entry.name === "node_modules" ||
      entry.name === "dist" ||
      entry.name === ".git" ||
      entry.name === "packages"
    ) {
      continue;
    }
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      walkScanDir(full, out);
    } else if (entry.isFile()) {
      if (entry.name.endsWith(".hoo")) {
        out.hooFiles.push(full);
      } else if (entry.name.endsWith(".go") && !isGeneratedGoFile(entry.name)) {
        const src = fs.readFileSync(full, "utf8");
        if (extractHooRegions(src, { language: "go" }).length > 0) {
          out.goFiles.push(full);
        }
      } else if (
        (entry.name.endsWith(".ts") || entry.name.endsWith(".tsx") || entry.name.endsWith(".mts")) &&
        !isGeneratedTsFile(entry.name)
      ) {
        const src = fs.readFileSync(full, "utf8");
        if (extractHooRegions(src, { language: "ts" }).length > 0) {
          out.tsFiles.push(full);
        }
      }
    }
  }
}

function collectInputFiles(
  rawPaths: ReadonlyArray<string>,
  baseDir: string,
): { readonly files: CollectedFiles; readonly explicitHooSet: Set<string> } {
  const out: CollectedFiles = { hooFiles: [], goFiles: [], tsFiles: [] };
  const explicitHooSet = new Set<string>();
  const inputs = rawPaths.length > 0 ? rawPaths : ["."];

  for (const raw of inputs) {
    const abs = path.resolve(baseDir, raw);
    if (!fs.existsSync(abs)) {
      throw new Error(`Path not found: ${raw}`);
    }
    const st = fs.statSync(abs);
    if (st.isDirectory()) {
      walkScanDir(abs, out);
    } else if (st.isFile()) {
      if (abs.endsWith(".hoo")) {
        out.hooFiles.push(abs);
        explicitHooSet.add(abs);
      } else if (abs.endsWith(".go")) {
        out.goFiles.push(abs);
      } else if (abs.endsWith(".ts") || abs.endsWith(".tsx") || abs.endsWith(".mts")) {
        out.tsFiles.push(abs);
      } else {
        throw new Error(`Unsupported file extension: ${raw}`);
      }
    }
  }

  return {
    files: {
      hooFiles: Array.from(new Set(out.hooFiles)).sort(),
      goFiles: Array.from(new Set(out.goFiles)).sort(),
      tsFiles: Array.from(new Set(out.tsFiles)).sort(),
    },
    explicitHooSet,
  };
}

function checkTsInlineFile(tsPath: string): { readonly regions: number; readonly laws: number } {
  const src = fs.readFileSync(tsPath, "utf8");
  const regions = extractHooRegions(src, { language: "ts" });
  if (regions.length === 0) return { regions: 0, laws: 0 };

  const tsImports = extractTsImports(src);
  const loadedImports = new Map<string, ImportedModuleInfo>();
  for (const imp of tsImports) {
    if (imp.specifier.startsWith(".") && imp.specifier.endsWith(".hoo")) {
      const target = path.resolve(path.dirname(tsPath), imp.specifier);
      if (fs.existsSync(target)) {
        loadedImports.set(imp.localName, metaToImportedInfo(loadHooModule(target)));
      }
    }
  }

  let laws = 0;
  for (let i = 0; i < regions.length; i++) {
    const r = regions[i]!;
    const modules = new Map<string, ImportedModuleInfo>();
    let missingDep = false;
    for (const dep of r.deps) {
      const info = loadedImports.get(dep.sourceIdent);
      if (!info) {
        missingDep = true;
        break;
      }
      modules.set(dep.alias, info);
    }
    if (missingDep) {
      continue;
    }
    const decls = parseProgram(r.code);
    const checked = checkProgram(decls, r.code, undefined, {
      moduleId: `${tsPath}#region${i}`,
      ...(modules.size > 0 ? { modules } : {}),
    });
    laws += checked.laws.length;
  }
  return { regions: regions.length, laws };
}

function handleInit(args: ReadonlyArray<string>): void {
  const force = args.includes("--force");
  const outPath = path.join(process.cwd(), "Roost.toml");
  if (fs.existsSync(outPath) && !force) {
    throw new Error("Roost.toml already exists (use --force to overwrite)");
  }
  const projectName = path.basename(process.cwd()) || "owl-project";
  fs.writeFileSync(outPath, DEFAULT_ROOST_TOML(projectName), "utf8");
  console.log(`🦉 Initialized ${path.relative(process.cwd(), outPath)}`);
}

function handleCheck(rawArgs: ReadonlyArray<string>): void {
  const t0 = performance.now();
  const loaded = loadRoostConfig(process.cwd());
  const baseDir = rawArgs.length === 0 && loaded ? path.dirname(loaded.path) : process.cwd();
  const scanPaths = rawArgs.length === 0 && loaded ? loaded.config.roost.include : rawArgs;
  const { files } = collectInputFiles(scanPaths, baseDir);

  let moduleCount = 0;
  let lawCount = 0;

  for (const hooPath of files.hooFiles) {
    const meta = loadHooModule(hooPath);
    moduleCount += 1;
    lawCount += meta.checked.laws.length;
  }

  for (const goPath of files.goFiles) {
    const src = fs.readFileSync(goPath, "utf8");
    const analysis = analyzeGoInlineRegions(goPath, src);
    for (const prog of analysis.programs) {
      moduleCount += 1;
      lawCount += prog.laws.length;
    }
  }

  for (const tsPath of files.tsFiles) {
    const res = checkTsInlineFile(tsPath);
    moduleCount += res.regions;
    lawCount += res.laws;
  }

  const elapsed = Math.max(1, Math.round(performance.now() - t0));
  console.log(`🦉 Checked ${moduleCount} module(s), ${lawCount} law(s) verified in ${elapsed}ms.`);
}

function serializePelletIr(hooPath: string): string {
  const meta = loadHooModule(hooPath);
  const payload = {
    format: "owl-pellet/v1",
    module: path.basename(hooPath),
    declOrder: meta.checked.declOrder,
    laws: meta.checked.laws,
  };
  return (
    JSON.stringify(
      payload,
      (_k, v) => (typeof v === "bigint" ? { $bigint: v.toString() } : v),
      2,
    ) + "\n"
  );
}

function syncPelletFile(
  outPath: string,
  content: string,
  checkOnly: boolean,
  stale: string[],
  labelPrefix: string,
): number {
  const rel = path.relative(process.cwd(), outPath);
  const existing = fs.existsSync(outPath) ? fs.readFileSync(outPath, "utf8") : null;
  if (checkOnly) {
    if (existing !== content) {
      stale.push(rel);
      return 0;
    }
    return 1;
  }
  if (existing !== content) {
    fs.writeFileSync(outPath, content, "utf8");
    console.log(`${labelPrefix} ${rel}`);
  } else {
    console.log(`Up to date: ${rel}`);
  }
  return 1;
}

function handleCast(rawArgs: ReadonlyArray<string>): void {
  const t0 = performance.now();
  let checkOnly = false;
  let wantDts = false;
  let wantTs = false;
  let wantGo = false;
  let wantIr = false;
  let wantLean = false;
  let goBigIntFlag = false;
  let packageName: string | undefined;
  const inputs: string[] = [];

  for (let i = 0; i < rawArgs.length; i++) {
    const arg = rawArgs[i]!;
    if (arg === "--check") checkOnly = true;
    else if (arg === "--dts") wantDts = true;
    else if (arg === "--ts") wantTs = true;
    else if (arg === "--go") wantGo = true;
    else if (arg === "--go-bigint") goBigIntFlag = true;
    else if (arg === "--ir") wantIr = true;
    else if (arg === "--lean") wantLean = true;
    else if (arg === "--package") {
      const next = rawArgs[i + 1];
      if (!next) throw new Error("--package requires a Go package name");
      packageName = next;
      i += 1;
    } else if (arg.startsWith("--package=")) {
      packageName = arg.slice("--package=".length);
    } else {
      inputs.push(arg);
    }
  }

  const loaded = loadRoostConfig(process.cwd());
  const explicitTargetFlag = wantDts || wantTs || wantGo || wantIr || wantLean;
  const cfgCast = loaded?.config.cast;
  const emitDts = explicitTargetFlag ? wantDts : (cfgCast?.dts ?? true);
  const emitTs = explicitTargetFlag ? wantTs : (cfgCast?.ts ?? false);
  const emitGo = explicitTargetFlag ? wantGo : (cfgCast?.go ?? true);
  const emitIr = explicitTargetFlag ? wantIr : (cfgCast?.pelletIr ?? false);
  const emitLean = explicitTargetFlag ? wantLean : (cfgCast?.lean ?? false);
  const goPkgOverride = packageName ?? cfgCast?.goPackage;
  const goIntOverride: GoIntMode | undefined = goBigIntFlag ? "big" : cfgCast?.goInt;

  const baseDir = inputs.length === 0 && loaded ? path.dirname(loaded.path) : process.cwd();
  const scanPaths = inputs.length === 0 && loaded ? loaded.config.roost.include : inputs;
  const { files, explicitHooSet } = collectInputFiles(scanPaths, baseDir);

  let pelletCount = 0;
  const stale: string[] = [];

  if (emitDts) {
    for (const hooPath of files.hooFiles) {
      const meta = loadHooModule(hooPath);
      const dts = generateHooDts(meta, hooPath);
      const outPath = path.join(path.dirname(hooPath), `${path.basename(hooPath, ".hoo")}.d.hoo.ts`);
      pelletCount += syncPelletFile(outPath, dts, checkOnly, stale, "Cast pellet:");
    }
  }

  if (emitTs) {
    for (const hooPath of files.hooFiles) {
      const res = compileHooFileToTs(hooPath);
      pelletCount += syncPelletFile(res.outPath, res.tsCode, checkOnly, stale, "Cast pellet:");
    }
  }

  if (emitIr) {
    for (const hooPath of files.hooFiles) {
      const irJson = serializePelletIr(hooPath);
      const outPath = path.join(path.dirname(hooPath), `${path.basename(hooPath, ".hoo")}.pellet.json`);
      pelletCount += syncPelletFile(outPath, irJson, checkOnly, stale, "Cast pellet:");
    }
  }

  if (emitGo) {
    const inlineStubs = new Map<string, string>();
    const goHooFiles = files.hooFiles.filter((hooPath) => {
      const src = fs.readFileSync(hooPath, "utf8");
      return explicitHooSet.has(hooPath) || shouldAutoSyncHooGo(hooPath, src);
    });
    for (const hooPath of goHooFiles) {
      const src = fs.readFileSync(hooPath, "utf8");
      const intMode = resolveGoIntMode(src, goIntOverride);
      const res = compileHooFileToGo(hooPath, {
        ...(goPkgOverride ? { packageName: goPkgOverride } : {}),
        intMode,
        siblingHooFiles: goHooFiles,
      });
      pelletCount += syncPelletFile(res.outPath, res.goCode, checkOnly, stale, "Cast pellet:");
    }

    for (const goPath of files.goFiles) {
      const src = fs.readFileSync(goPath, "utf8");
      if (extractHooRegions(src, { language: "go" }).length === 0) continue;
      const res = compileGoInlineFileToGo(goPath, {
        ...(goPkgOverride ? { packageName: goPkgOverride } : {}),
        ...(goIntOverride !== undefined ? { intMode: goIntOverride } : {}),
        siblingHooFiles: goHooFiles,
      });
      pelletCount += syncPelletFile(res.outPath, res.goCode, checkOnly, stale, "Cast pellet:");
      if (res.needsInlineStub && res.inlineStubPath && res.inlineStubCode) {
        inlineStubs.set(res.inlineStubPath, res.inlineStubCode);
      }
    }

    for (const [stubPath, stubCode] of inlineStubs) {
      pelletCount += syncPelletFile(stubPath, stubCode, checkOnly, stale, "Cast pellet:");
    }
  }

  if (emitLean) {
    for (const hooPath of files.hooFiles) {
      const res = compileHooFileToLean(hooPath);
      pelletCount += syncPelletFile(res.outPath, res.leanCode, checkOnly, stale, "Cast pellet:");
    }
    for (const goPath of files.goFiles) {
      const src = fs.readFileSync(goPath, "utf8");
      const regions = extractHooRegions(src, { language: "go" });
      if (regions.length === 0) continue;
      const baseGoDir = path.dirname(goPath);
      const leanCode = generateLeanFromHoo(regions.map((r) => r.code).join("\n\n"), {
        moduleName: path.basename(goPath),
        importResolver: (spec) => {
          const target = path.resolve(baseGoDir, spec);
          return { source: fs.readFileSync(target, "utf8"), canonicalId: target };
        },
      });
      const outPath = path.join(baseGoDir, `${path.basename(goPath, ".go")}_hoo.lean`);
      pelletCount += syncPelletFile(outPath, leanCode, checkOnly, stale, "Cast pellet:");
    }
  }

  if (checkOnly && stale.length > 0) {
    throw new Error(`Out-of-date pellet(s): ${stale.join(", ")}`);
  }

  const elapsed = Math.max(1, Math.round(performance.now() - t0));
  if (checkOnly) {
    console.log(`🦉 Verified ${pelletCount} pellet(s) up to date in ${elapsed}ms.`);
  } else {
    console.log(`🦉 Cast ${pelletCount} pellet(s) in ${elapsed}ms.`);
  }
}

function handleVerify(rawArgs: ReadonlyArray<string>): void {
  const leanBin = resolveLeanBin();
  if (!leanBin) {
    throw new Error("Lean 4 binary not found (checked PATH and ~/.elan/bin/lean)");
  }
  const t0 = performance.now();
  const loaded = loadRoostConfig(process.cwd());
  const baseDir = rawArgs.length === 0 && loaded ? path.dirname(loaded.path) : process.cwd();
  const scanPaths = rawArgs.length === 0 && loaded ? loaded.config.roost.include : rawArgs;
  const { files } = collectInputFiles(scanPaths, baseDir);

  let verifiedCount = 0;

  for (const hooPath of files.hooFiles) {
    const { leanCode } = compileHooFileToLean(hooPath);
    const check = verifyLeanCode(leanCode);
    if (!check.ok || check.output.trim().length > 0) {
      throw new Error(
        `Lean 4 verification failed for ${path.relative(process.cwd(), hooPath)}:\n${check.output}`,
      );
    }
    verifiedCount += 1;
  }

  for (const goPath of files.goFiles) {
    const src = fs.readFileSync(goPath, "utf8");
    const regions = extractHooRegions(src, { language: "go" });
    if (regions.length === 0) continue;
    const goDir = path.dirname(goPath);
    const leanCode = generateLeanFromHoo(regions.map((r) => r.code).join("\n\n"), {
      moduleName: path.basename(goPath),
      importResolver: (spec) => {
        const target = path.resolve(goDir, spec);
        return { source: fs.readFileSync(target, "utf8"), canonicalId: target };
      },
    });
    const check = verifyLeanCode(leanCode);
    if (!check.ok || check.output.trim().length > 0) {
      throw new Error(
        `Lean 4 verification failed for ${path.relative(process.cwd(), goPath)}:\n${check.output}`,
      );
    }
    verifiedCount += 1;
  }

  const elapsed = Math.max(1, Math.round(performance.now() - t0));
  console.log(`🦉 Verified ${verifiedCount} module(s) with Lean 4 in ${elapsed}ms.`);
}

function main(): void {
  const argv = process.argv.slice(2);
  const cmd = argv[0];

  if (!cmd || cmd === "-h" || cmd === "--help" || cmd === "help") {
    printHelp();
    return;
  }
  if (cmd === "-v" || cmd === "--version" || cmd === "version") {
    console.log(readCliVersion());
    return;
  }

  const rest = argv.slice(1).filter((a) => a !== "--");
  switch (cmd) {
    case "init":
      handleInit(rest);
      break;
    case "check":
      handleCheck(rest);
      break;
    case "cast":
    case "build":
      handleCast(rest);
      break;
    case "verify":
      handleVerify(rest);
      break;
    default:
      throw new Error(`Unknown owl command '${cmd}'. Run 'owl --help' for usage.`);
  }
}

try {
  main();
} catch (err: unknown) {
  if (err instanceof OwlError) {
    console.error(err.message);
  } else if (err instanceof Error) {
    console.error(`Error: ${err.message}`);
  } else {
    console.error(String(err));
  }
  process.exit(1);
}
