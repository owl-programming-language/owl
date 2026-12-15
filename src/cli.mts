#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { checkProgram, type ImportedModuleInfo } from "./check.mts";
import { generateHooDts } from "./dts_gen.mts";
import { OwlError } from "./errors.mts";
import {
  analyzeGoInlineRegions,
  collectEmittedGoSymbols,
  collectLocalGoSymbolOrigins,
  compileGoInlineFileToGo,
  compileHooFileToGo,
  extractGoPackageDecl,
  getHooGoOutPath,
  isHooInlineStubNeeded,
  resolveGoIntMode,
  resolveGoPackageName,
  type GoInlineCompileResult,
  type GoNameBinding,
  type HooToGoCompileResult,  shouldAutoSyncHooGo,
  type GoIntMode,
} from "./go_gen.mts";
import {
  compileHooFileToLean,
  generateLeanFromHoo,
  resolveLeanBin,
  verifyLeanCode,
} from "./lean_gen.mts";
import {
  canStartJsRegexLiteral,
  extractHooRegions,
  findClosingBacktick,
  findTemplateExpressionRanges,
  parseTsImports,
  skipJsRegexLiteral,
} from "./lsp/regions.mts";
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
  return "0.2.2";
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
    /_hoo\.gen(?:_[A-Za-z0-9_]+)*\.go$/.test(name) ||
    /_inline_hoo(?:_[A-Za-z0-9_]+)*\.gen(?:_[A-Za-z0-9_]+)*\.go$/.test(name) ||
    name === "hoo_inline.gen.go" ||
    /^hoo_inline(?:_.+)?\.gen_test\.go$/.test(name)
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
        out.goFiles.push(full);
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

function skipQuotedOrComment(src: string, i: number, limit: number): number {
  const ch = src[i];
  if (ch === "/" && src[i + 1] === "/") {
    i += 2;
    while (i < limit && src[i] !== "\n" && src[i] !== "\r" && src[i] !== "\u2028" && src[i] !== "\u2029") i += 1;
    return i;
  }
  if (ch === "/" && src[i + 1] === "*") {
    i += 2;
    while (i < limit && !(src[i] === "*" && src[i + 1] === "/")) i += 1;
    return Math.min(limit, i + 2);
  }
  if (ch === '"' || ch === "'" || ch === "`") {
    const q = ch;
    i += 1;
    while (i < limit) {
      if (src[i] === "\\") { i += 2; continue; }
      if (src[i] === q) return i + 1;
      if (q === "\`" && src[i] === "$" && src[i + 1] === "{") {
        // Skip interpolation conservatively
        i += 2;
        let depth = 1;
        while (i < limit && depth > 0) {
          if (src[i] === "{") depth += 1;
          else if (src[i] === "}") depth -= 1;
          i += 1;
        }
        continue;
      }
      i += 1;
    }
    return limit;
  }
  return i;
}

function findMatchingDelimiter(src: string, openIdx: number, open: string, close: string, limit: number): number {
  let depth = 0;
  let i = openIdx;
  while (i < limit) {
    const skipped = skipQuotedOrComment(src, i, limit);
    if (skipped > i) { i = skipped; continue; }
    const ch = src[i];
    if (ch === open) depth += 1;
    else if (ch === close) {
      depth -= 1;
      if (depth === 0) return i;
    }
    i += 1;
  }
  return -1;
}

function skipTsGenericAngleList(src: string, start: number, limit: number): number {
  if (src[start] !== "<") return start;
  let depth = 0;
  let i = start;
  while (i < limit) {
    const skipped = skipQuotedOrComment(src, i, limit);
    if (skipped > i) { i = skipped; continue; }
    const ch = src[i]!;
    if (ch === "<") depth += 1;
    else if (ch === ">") {
      if (i > start && src[i - 1] === "=") { i += 1; continue; }
      depth -= 1;
      if (depth === 0) return i + 1;
    }
    i += 1;
  }
  return start;
}

function collectBindingPatternNames(pattern: string): string[] {
  const out: string[] = [];
  const len = pattern.length;
  const skipWs = (i: number): number => {
    while (i < len) {
      if (/\s/.test(pattern[i]!)) { i += 1; continue; }
      if (pattern[i] === "/" && pattern[i + 1] === "/") {
        i += 2; while (i < len && pattern[i] !== "\n") i += 1; continue;
      }
      if (pattern[i] === "/" && pattern[i + 1] === "*") {
        i += 2; while (i < len && !(pattern[i] === "*" && pattern[i + 1] === "/")) i += 1; i += 2; continue;
      }
      break;
    }
    return i;
  };
  const skipBalanced = (i: number, open: string, close: string): number => {
    const end = findMatchingDelimiter(pattern, i, open, close, len);
    return end >= 0 ? end + 1 : len;
  };
  const skipDefaultOrType = (i: number, delimiters: string): number => {
    let depthP = 0, depthB = 0, depthK = 0;
    while (i < len) {
      const skipped = skipQuotedOrComment(pattern, i, len);
      if (skipped > i) { i = skipped; continue; }
      const ch = pattern[i]!;
      if (depthP === 0 && depthB === 0 && depthK === 0 && delimiters.includes(ch)) break;
      if (ch === "(") depthP += 1;
      else if (ch === ")") depthP = Math.max(0, depthP - 1);
      else if (ch === "{") depthB += 1;
      else if (ch === "}") depthB = Math.max(0, depthB - 1);
      else if (ch === "[") depthK += 1;
      else if (ch === "]") depthK = Math.max(0, depthK - 1);
      i += 1;
    }
    return i;
  };
  const parseIdent = (i: number): [string, number] => {
    const start = i;
    while (i < len && /[A-Za-z0-9_$]/.test(pattern[i]!)) i += 1;
    return [pattern.slice(start, i), i];
  };
  const parseBinding = (i: number): number => {
    i = skipWs(i);
    if (pattern.startsWith("...", i)) i = skipWs(i + 3);
    if (i >= len) return i;
    const ch = pattern[i]!;
    if (ch === "{") {
      i = skipWs(i + 1);
      while (i < len) {
        i = skipWs(i);
        if (i >= len) break;
        if (pattern[i] === "}") { i += 1; break; }
        if (pattern[i] === ",") { i += 1; continue; }
        if (pattern.startsWith("...", i)) {
          i = parseBinding(i + 3);
        } else {
          let key: string | null = null;
          if (pattern[i] === "[") {
            i = skipBalanced(i, "[", "]");
          } else if (pattern[i] === '"' || pattern[i] === "'") {
            i = skipQuotedOrComment(pattern, i, len);
          } else {
            const res = parseIdent(i);
            key = res[0]; i = res[1];
          }
          i = skipWs(i);
          if (pattern[i] === ":") {
            i = parseBinding(i + 1);
          } else if (key) {
            out.push(key);
          }
          i = skipWs(i);
          if (pattern[i] === "=") {
            i = skipWs(i + 1);
            i = skipDefaultOrType(i, ",}");
          }
        }
        i = skipWs(i);
        if (pattern[i] === ",") i += 1;
        else if (pattern[i] === "}") { i += 1; break; }
        else if (i < len) i += 1;
      }
      return i;
    }
    if (ch === "[") {
      i = skipWs(i + 1);
      while (i < len) {
        i = skipWs(i);
        if (i >= len) break;
        if (pattern[i] === "]") { i += 1; break; }
        if (pattern[i] === ",") { i += 1; continue; }
        i = parseBinding(i);
        i = skipWs(i);
        if (pattern[i] === "=") { i = skipDefaultOrType(i + 1, ",]"); }
        i = skipWs(i);
        if (pattern[i] === ",") i += 1;
        else if (pattern[i] === "]") { i += 1; break; }
        else if (i < len) i += 1;
      }
      return i;
    }
    const res = parseIdent(i);
    const name = res[0];
    i = res[1];
    if (name) out.push(name);
    i = skipWs(i);
    if (pattern[i] === ":") {
      i = skipDefaultOrType(i + 1, "=,)]}");
    }
    i = skipWs(i);
    if (pattern[i] === "=") {
      i = skipDefaultOrType(i + 1, ",)]}");
    }
    return i;
  };
  let i = 0;
  while (i < len) {
    i = skipWs(i);
    if (i >= len) break;
    const before = i;
    const next = parseBinding(i);
    if (next === before) i += 1;
    else i = next;
    i = skipWs(i);
    if (pattern[i] === ",") i += 1;
  }
  return Array.from(new Set(out));
}

function collectFunctionParamNames(paramsText: string): string[] {
  const out: string[] = [];
  let i = 0;
  let depthP = 0, depthB = 0, depthK = 0;
  let curStart = 0;
  const flush = (end: number): void => {
    const part = paramsText.slice(curStart, end).trim();
    if (part) out.push(...collectBindingPatternNames(part));
    curStart = end + 1;
  };
  while (i < paramsText.length) {
    const skipped = skipQuotedOrComment(paramsText, i, paramsText.length);
    if (skipped > i) { i = skipped; continue; }
    const ch = paramsText[i]!;
    if (ch === "(") depthP += 1;
    else if (ch === ")") depthP = Math.max(0, depthP - 1);
    else if (ch === "{") depthB += 1;
    else if (ch === "}") depthB = Math.max(0, depthB - 1);
    else if (ch === "[") depthK += 1;
    else if (ch === "]") depthK = Math.max(0, depthK - 1);
    else if (ch === ":" || ch === "=") {
      // Type and default expressions may contain commas inside generics/objects; balance handles common cases.
    }
    if (ch === "," && depthP === 0 && depthB === 0 && depthK === 0) flush(i);
    i += 1;
  }
  if (curStart < paramsText.length) {
    const part = paramsText.slice(curStart).trim();
    if (part) out.push(...collectBindingPatternNames(part));
  }
  return Array.from(new Set(out));
}

function findArrowExpressionEnd(src: string, start: number, limit: number): number {
  let i = start;
  let paren = 0;
  let brace = 0;
  let bracket = 0;
  while (i < limit) {
    const skipped = skipQuotedOrComment(src, i, limit);
    if (skipped > i) {
      i = skipped;
      continue;
    }
    const c = src[i]!;
    if (c === "/" && canStartJsRegexLiteral(src, i)) {
      const after = skipJsRegexLiteral(src, i);
      if (after > i + 1) {
        i = after;
        continue;
      }
    }
    if (paren === 0 && brace === 0 && bracket === 0) {
      if (c === ";" || c === "\n" || c === "\r" || c === "\u2028" || c === "\u2029" || c === "," || c === ")" || c === "]" || c === "}") {
        break;
      }
    }
    if (c === "(") paren += 1;
    else if (c === ")") paren = Math.max(0, paren - 1);
    else if (c === "{") brace += 1;
    else if (c === "}") brace = Math.max(0, brace - 1);
    else if (c === "[") bracket += 1;
    else if (c === "]") bracket = Math.max(0, bracket - 1);
    i += 1;
  }
  return i;
}

function checkTsInlineFile(tsPath: string): { readonly regions: number; readonly laws: number } {
  const src = fs.readFileSync(tsPath, "utf8");
  const regions = extractHooRegions(src, { language: "ts" });
  if (regions.length === 0) return { regions: 0, laws: 0 };

  type ScanEvent =
    | { readonly kind: "scopePush"; readonly conditional?: boolean; readonly functionBody?: boolean; readonly boundNames?: ReadonlyArray<string> }
    | { readonly kind: "scopePop" }
    | { readonly kind: "region"; readonly regionIdx: number }
    | { readonly kind: "alias"; readonly name: string; readonly source: string; readonly mutable?: boolean; readonly varScoped?: boolean }
    | { readonly kind: "declare"; readonly name: string; readonly mutable?: boolean; readonly varScoped?: boolean }
    | { readonly kind: "assign"; readonly name: string; readonly source: string | null }
    | { readonly kind: "import"; readonly name: string; readonly target: ImportedModuleInfo | null };

  const events: ScanEvent[] = [];
  const scheduledEvents: Array<{ readonly at: number; readonly event: ScanEvent; done: boolean }> = [];
  const regionStartToIdx = new Map<number, number>();
  regions.forEach((r, idx) => regionStartToIdx.set(r.startOffset - 1, idx));
  const parsedImports = parseTsImports(src);
  const importSkipEnd = new Map<number, number>();
  for (const parsed of parsedImports) importSkipEnd.set(parsed.start, parsed.end);

  const resolveHooImportTarget = (specifier: string): ImportedModuleInfo | null => {
    if (!specifier.startsWith(".")) return null;
    const cleanSpecifier = specifier.replace(/[?#].*$/, "");
    let decodedSpecifier = cleanSpecifier;
    try {
      decodedSpecifier = decodeURIComponent(cleanSpecifier);
    } catch {
      decodedSpecifier = cleanSpecifier;
    }
    if (!decodedSpecifier.endsWith(".hoo")) return null;
    const target = path.resolve(path.dirname(tsPath), decodedSpecifier);
    if (!fs.existsSync(target)) return null;
    return metaToImportedInfo(loadHooModule(target));
  };

  const skipTrivia = (from: number, limit: number): number => {
    let i = from;
    while (i < limit) {
      const ch = src[i]!;
      if (/\s/.test(ch)) {
        i += 1;
        continue;
      }
      if (ch === "/" && src[i + 1] === "/") {
        i += 2;
        while (i < limit && src[i] !== "\n" && src[i] !== "\r" && src[i] !== "\u2028" && src[i] !== "\u2029") i += 1;
        continue;
      }
      if (ch === "/" && src[i + 1] === "*") {
        i += 2;
        while (i < limit && !(src[i] === "*" && src[i + 1] === "/")) i += 1;
        i += 2;
        continue;
      }
      break;
    }
    return i;
  };

  const collectBlockScopedNames = (startPos: number, endPos: number): string[] => {
    const out = new Set<string>();
    let depth = 0;
    let i = startPos;
    while (i < endPos) {
      const skipped = skipQuotedOrComment(src, i, endPos);
      if (skipped > i) { i = skipped; continue; }
      const c = src[i]!;
      if (c === "/" && canStartJsRegexLiteral(src, i)) {
        const after = skipJsRegexLiteral(src, i);
        if (after > i + 1) { i = after; continue; }
      }
      if (c === "{") { depth += 1; i += 1; continue; }
      if (c === "}") { depth = Math.max(0, depth - 1); i += 1; continue; }
      if (depth === 0 && (i === startPos || !/[A-Za-z0-9_$.]/.test(src[i - 1]!)) && /[A-Za-z_$]/.test(c)) {
        const wm = /^[A-Za-z_$][A-Za-z0-9_$]*/.exec(src.slice(i, endPos));
        const word = wm?.[0] ?? "";
        if (word === "const" || word === "let" || word === "class" || word === "function" || word === "enum") {
          let p = skipTrivia(i + word.length, endPos);
          if ((word === "function" || word === "class") && src[p] === "*") p = skipTrivia(p + 1, endPos);
          if (word === "const" || word === "let") {
            while (p < endPos) {
              const patStart = p;
              if (src[p] === "{" || src[p] === "[") {
                const open = src[p]!;
                const close = findMatchingDelimiter(src, p, open, open === "{" ? "}" : "]", endPos);
                if (close < 0) break;
                for (const nm of collectBindingPatternNames(src.slice(patStart, close + 1))) out.add(nm);
                p = close + 1;
              } else {
                const nm = /^[A-Za-z_$][A-Za-z0-9_$]*/.exec(src.slice(p, endPos));
                if (!nm) break;
                out.add(nm[0]);
                p += nm[0].length;
              }
              p = skipTrivia(p, endPos);
              if (src[p] === ":") {
                let q = p + 1;
                let pd = 0, bd = 0, kd = 0;
                while (q < endPos) {
                  const ch2 = src[q]!;
                  if (pd === 0 && bd === 0 && kd === 0 && (ch2 === "=" || ch2 === "," || ch2 === ";")) break;
                  if (ch2 === "(") pd += 1;
                  else if (ch2 === ")") pd = Math.max(0, pd - 1);
                  else if (ch2 === "{") bd += 1;
                  else if (ch2 === "}") bd = Math.max(0, bd - 1);
                  else if (ch2 === "[") kd += 1;
                  else if (ch2 === "]") kd = Math.max(0, kd - 1);
                  q += 1;
                }
                p = skipTrivia(q, endPos);
              }
              if (src[p] !== ",") break;
              p = skipTrivia(p + 1, endPos);
            }
          } else {
            const nm = /^[A-Za-z_$][A-Za-z0-9_$]*/.exec(src.slice(p, endPos));
            if (nm) out.add(nm[0]);
          }
          i += word.length;
          continue;
        }
      }
      i += 1;
    }
    return Array.from(out);
  };

  const scanRange = (rangeStart: number, rangeEnd: number, conditionalContext = false): void => {
    let i = rangeStart;
    let pendingConditionalScope = false;
    const afterIdentTerminates = (pos: number): { ok: boolean; next: number } => {
      let j = pos;
      let sawNewline = false;
      while (j < rangeEnd) {
        const c = src[j]!;
        if (c === " " || c === "\t") { j += 1; continue; }
        if (c === "\n" || c === "\r" || c === "\u2028" || c === "\u2029") { sawNewline = true; j += 1; continue; }
        if (c === "/" && src[j + 1] === "/") {
          j += 2; while (j < rangeEnd && src[j] !== "\n" && src[j] !== "\r" && src[j] !== "\u2028" && src[j] !== "\u2029") j += 1; continue;
        }
        if (c === "/" && src[j + 1] === "*") {
          j += 2;
          while (j < rangeEnd && !(src[j] === "*" && src[j + 1] === "/")) {
            if (src[j] === "\n" || src[j] === "\r" || src[j] === "\u2028" || src[j] === "\u2029") sawNewline = true;
            j += 1;
          }
          j += 2;
          continue;
        }
        break;
      }
      if (j >= rangeEnd) return { ok: true, next: j };
      const c = src[j]!;
      if (c === ";" || c === "}" || c === ")") return { ok: true, next: j };
      if (sawNewline) {
        const continues =
          ".([+*/%&|^?:,".includes(c) ||
          (c === "=" && src[j + 1] !== "=" && src[j + 1] !== ">") ||
          (c === "-" && src[j + 1] === ">");
        if (!continues) return { ok: true, next: j };
      }
      return { ok: false, next: j };
    };
    const findArrowAfterParen = (closeParen: number): number => {
      let p = skipTrivia(closeParen + 1, rangeEnd);
      if (src.startsWith("=>", p)) return p;
      if (src[p] !== ":") return -1;
      let q = p + 1;
      let depthP = 0, depthB = 0, depthK = 0;
      while (q < rangeEnd) {
        const skipped = skipQuotedOrComment(src, q, rangeEnd);
        if (skipped > q) { q = skipped; continue; }
        const c = src[q]!;
        if (depthP === 0 && depthB === 0 && depthK === 0) {
          if (src.startsWith("=>", q)) return q;
          if (c === ";" || c === ",") return -1;
        }
        if (c === "(") depthP += 1;
        else if (c === ")") {
          if (depthP === 0) return -1;
          depthP -= 1;
        } else if (c === "{") depthB += 1;
        else if (c === "}") {
          if (depthB === 0) return -1;
          depthB -= 1;
        } else if (c === "[") depthK += 1;
        else if (c === "]") {
          if (depthK === 0) return -1;
          depthK -= 1;
        }
        q += 1;
      }
      return -1;
    };
    const findFunctionBodyStart = (closeParen: number): number => {
      let p = skipTrivia(closeParen + 1, rangeEnd);
      if (src[p] === ":") {
        const typeStart = skipTrivia(p + 1, rangeEnd);
        let q = typeStart;
        while (q < rangeEnd) {
          const skipped = skipQuotedOrComment(src, q, rangeEnd);
          if (skipped > q) { q = skipped; continue; }
          const c = src[q]!;
          if (c === ";") break;
          if (c === "(" || c === "[" || c === "<") {
            const close = c === "(" ? ")" : c === "[" ? "]" : ">";
            const end = findMatchingDelimiter(src, q, c, close, rangeEnd);
            q = end >= 0 ? end + 1 : q + 1;
            continue;
          }
          if (c === "/" && (src[q + 1] === "/" || src[q + 1] === "*")) {
            q = skipTrivia(q, rangeEnd);
            continue;
          }
          if (c === "{") {
            let prevIdx = q - 1;
            while (prevIdx >= typeStart && /\s/.test(src[prevIdx]!)) prevIdx -= 1;
            const prevCh = prevIdx >= typeStart ? src[prevIdx]! : "";
            const afterArrow = prevIdx >= typeStart + 1 && src[prevIdx - 1] === "=" && prevCh === ">";
            const startsType =
              prevIdx < typeStart ||
              prevCh === ":" ||
              prevCh === "|" ||
              prevCh === "&" ||
              prevCh === "," ||
              prevCh === "(" ||
              prevCh === "<" ||
              prevCh === "[" ||
              afterArrow;
            if (startsType) {
              const end = findMatchingDelimiter(src, q, "{", "}", rangeEnd);
              q = end >= 0 ? end + 1 : q + 1;
              continue;
            }
            break;
          }
          q += 1;
        }
        p = skipTrivia(q, rangeEnd);
      }
      return p;
    };
    const collectHoistedNamesInRange = (startPos: number, endPos: number): string[] => {
      const out = new Set<string>();
      let i = startPos;
      let depth = 0;
      while (i < endPos) {
        const skipped = skipQuotedOrComment(src, i, endPos);
        if (skipped > i) { i = skipped; continue; }
        const c = src[i]!;
        if (c === "/" && canStartJsRegexLiteral(src, i)) {
          const after = skipJsRegexLiteral(src, i);
          if (after > i + 1) { i = after; continue; }
        }
        if (c === "{") { depth += 1; i += 1; continue; }
        if (c === "}") { depth = Math.max(0, depth - 1); i += 1; continue; }
        const boundaryBefore = i === startPos || !/[A-Za-z0-9_$.]/.test(src[i - 1]!);
        if (boundaryBefore && /[A-Za-z_$]/.test(c)) {
          const m = /^[A-Za-z_$][A-Za-z0-9_$]*/.exec(src.slice(i, endPos));
          const word = m?.[0] ?? "";
          if (word === "function") {
            let p = skipTrivia(i + word.length, endPos);
            if (src[p] === "*") p = skipTrivia(p + 1, endPos);
            const nm = /^[A-Za-z_$][A-Za-z0-9_$]*/.exec(src.slice(p, endPos));
            if (nm && depth === 0) out.add(nm[0]);
            if (nm) p += nm[0].length;
            p = skipTrivia(p, endPos);
            if (src[p] === "<") {
              const afterAngles = skipTsGenericAngleList(src, p, endPos);
              if (afterAngles > p) p = skipTrivia(afterAngles, endPos);
            }
            if (src[p] === "(") {
              const closeParen = findMatchingDelimiter(src, p, "(", ")", endPos);
              if (closeParen >= 0) {
                const bodyStart = findFunctionBodyStart(closeParen);
                if (src[bodyStart] === "{") {
                  const closeBody = findMatchingDelimiter(src, bodyStart, "{", "}", endPos);
                  if (closeBody >= 0) {
                    i = closeBody + 1;
                    continue;
                  }
                }
              }
            }
            i += word.length;
            continue;
          }
          if (word === "var") {
            const q = skipTrivia(i + word.length, endPos);
            let stop = q;
            let pd = 0, bd = 0, kd = 0;
            while (stop < endPos) {
              const sk = skipQuotedOrComment(src, stop, endPos);
              if (sk > stop) { stop = sk; continue; }
              const ch = src[stop]!;
              if (pd === 0 && bd === 0 && kd === 0 && (ch === "=" || ch === ";" || ch === "\n" || ch === "\r")) break;
              if (ch === "(") pd += 1;
              else if (ch === ")") pd = Math.max(0, pd - 1);
              else if (ch === "{") bd += 1;
              else if (ch === "}") bd = Math.max(0, bd - 1);
              else if (ch === "[") kd += 1;
              else if (ch === "]") kd = Math.max(0, kd - 1);
              stop += 1;
            }
            for (const nm of collectBindingPatternNames(src.slice(q, stop))) out.add(nm);
            i += word.length;
            continue;
          }
          if (word) {
            const afterWordPos = skipTrivia(i + word.length, endPos);
            if (src.startsWith("=>", afterWordPos)) {
              const bodyStart = skipTrivia(afterWordPos + 2, endPos);
              if (src[bodyStart] === "{") {
                const closeBody = findMatchingDelimiter(src, bodyStart, "{", "}", endPos);
                if (closeBody >= 0) {
                  i = closeBody + 1;
                  continue;
                }
              } else {
                i = findArrowExpressionEnd(src, bodyStart, endPos);
                continue;
              }
            }
            i += word.length;
            continue;
          }
        }
        i += 1;
      }
      return Array.from(out);
    };
    const scanFunctionLike = (
      paramOpen: number,
      paramClose: number,
      bodyStart: number,
      boundNames: ReadonlyArray<string>,
      expressionBody: boolean,
    ): number => {
      let allBoundNames = [...boundNames];
      let bodyClose = -1;
      if (!expressionBody && src[bodyStart] === "{") {
        bodyClose = findMatchingDelimiter(src, bodyStart, "{", "}", rangeEnd);
        if (bodyClose >= 0) {
          allBoundNames = [
            ...allBoundNames,
            ...collectHoistedNamesInRange(bodyStart + 1, bodyClose),
          ];
        }
      }
      events.push({ kind: "scopePush", functionBody: true, boundNames: allBoundNames });
      if (paramOpen >= 0 && paramClose > paramOpen) {
        scanRange(paramOpen + 1, paramClose, conditionalContext);
      }
      if (!expressionBody && src[bodyStart] === "{") {
        if (bodyClose >= 0) {
          scanRange(bodyStart + 1, bodyClose, conditionalContext);
          events.push({ kind: "scopePop" });
          return bodyClose + 1;
        }
      }
      const bodyEnd = findArrowExpressionEnd(src, bodyStart, rangeEnd);
      scanRange(bodyStart, bodyEnd, conditionalContext);
      events.push({ kind: "scopePop" });
      return bodyEnd;
    };
    const findShortCircuitRhsEnd = (start: number, limit: number): number => {
      let p = skipTrivia(start, limit);
      let paren = 0, brace = 0, bracket = 0;
      let sawContent = false;
      while (p < limit) {
        const skipped = skipQuotedOrComment(src, p, limit);
        if (skipped > p) { sawContent = true; p = skipped; continue; }
        const c = src[p]!;
        if (c === "/" && canStartJsRegexLiteral(src, p)) {
          const after = skipJsRegexLiteral(src, p);
          if (after > p + 1) { sawContent = true; p = after; continue; }
        }
        if (paren === 0 && brace === 0 && bracket === 0) {
          if (c === ";" || c === "," || c === ")" || c === "]" || c === "}") return p;
          if ((c === "\n" || c === "\r") && sawContent) return p;
        }
        if (!/\s/.test(c)) sawContent = true;
        if (c === "(") paren += 1;
        else if (c === ")") paren = Math.max(0, paren - 1);
        else if (c === "{") brace += 1;
        else if (c === "}") brace = Math.max(0, brace - 1);
        else if (c === "[") bracket += 1;
        else if (c === "]") bracket = Math.max(0, bracket - 1);
        p += 1;
      }
      return p;
    };
    const isPrecededByMemberDot = (pos: number): boolean => {
      let p = pos - 1;
      while (p >= rangeStart && /\s/.test(src[p]!)) p -= 1;
      return p >= rangeStart && src[p] === ".";
    };
    const collectForHeaderBindings = (header: string): { readonly declared: string[]; readonly assignments: string[] } => {
      const declared: string[] = [];
      const assignments: string[] = [];
      const declRe = /\b(?:const|let|var)\s+/g;
      let m: RegExpExecArray | null;
      while ((m = declRe.exec(header)) !== null) {
        const begin = m.index + m[0].length;
        let finish = header.length;
        for (const term of [" of ", " in ", ";"]) {
          const idx = header.indexOf(term, begin);
          if (idx >= 0 && idx < finish) finish = idx;
        }
        declared.push(...collectBindingPatternNames(header.slice(begin, finish)));
      }
      if (declared.length === 0) {
        const ofMatch = /^\s*(.+?)\s+(?:of|in)\b/.exec(header);
        if (ofMatch) assignments.push(...collectBindingPatternNames(ofMatch[1]!));
      }
      return {
        declared: Array.from(new Set(declared)),
        assignments: Array.from(new Set(assignments)),
      };
    };
    const controlKeywords = new Set(["if", "else", "for", "while", "switch", "try", "catch", "do"]);
    const findTernaryColonIndex = (startPos: number): number => {
      let p = startPos;
      let nest = 0;
      let pd = 0, bd = 0, kd = 0;
      while (p < rangeEnd) {
        const skipped = skipQuotedOrComment(src, p, rangeEnd);
        if (skipped > p) { p = skipped; continue; }
        const c = src[p]!;
        if (c === "/" && canStartJsRegexLiteral(src, p)) {
          const after = skipJsRegexLiteral(src, p);
          if (after > p + 1) { p = after; continue; }
        }
        if (pd === 0 && bd === 0 && kd === 0) {
          if (c === "?" && src[p + 1] !== "." && src[p + 1] !== "?") {
            nest += 1;
          } else if (c === ":") {
            if (nest === 0) return p;
            nest -= 1;
          } else if (c === ";" || c === "\n" || c === "\r") {
            return -1;
          }
        }
        if (c === "(") pd += 1;
        else if (c === ")") pd = Math.max(0, pd - 1);
        else if (c === "{") bd += 1;
        else if (c === "}") bd = Math.max(0, bd - 1);
        else if (c === "[") kd += 1;
        else if (c === "]") kd = Math.max(0, kd - 1);
        p += 1;
      }
      return -1;
    };
    while (i < rangeEnd) {
      for (const se of scheduledEvents) {
        if (!se.done && i >= se.at) {
          events.push(se.event);
          se.done = true;
        }
      }
      const importSkip = importSkipEnd.get(i);
      if (importSkip !== undefined && importSkip <= rangeEnd) {
        i = importSkip;
        continue;
      }
      const regionHit = regionStartToIdx.get(i);
      if (regionHit !== undefined) {
        const r = regions[regionHit]!;
        events.push({ kind: "region", regionIdx: regionHit });
        i = r.endOffset + 1;
        while (i < rangeEnd && /\s/.test(src[i]!)) i += 1;
        if (src[i] === ",") {
          i += 1;
          while (i < rangeEnd && /\s/.test(src[i]!)) i += 1;
        }
        if (src[i] === ")") i += 1;
        continue;
      }
      const ch = src[i]!;
      if (ch === "/" && src[i + 1] === "/") {
        i += 2;
        while (i < rangeEnd && src[i] !== "\n" && src[i] !== "\r" && src[i] !== "\u2028" && src[i] !== "\u2029") i += 1;
        continue;
      }
      if (ch === "/" && src[i + 1] === "*") {
        i += 2;
        while (i < rangeEnd && !(src[i] === "*" && src[i + 1] === "/")) i += 1;
        i += 2;
        continue;
      }
      if (ch === "/" && canStartJsRegexLiteral(src, i)) {
        const after = skipJsRegexLiteral(src, i);
        if (after > i + 1) {
          i = after;
          continue;
        }
      }
      if (ch === '"' || ch === "'") {
        const q = ch;
        i += 1;
        while (i < rangeEnd && src[i] !== q) {
          if (src[i] === "\\") i += 2;
          else i += 1;
        }
        i += 1;
        continue;
      }
      if (ch === "`") {
        const contentStart = i + 1;
        const { endOffset, hasInterpolation } = findClosingBacktick(src, contentStart, false);
        if (endOffset >= 0 && endOffset < rangeEnd) {
          if (hasInterpolation) {
            for (const [es, ee] of findTemplateExpressionRanges(src, contentStart, endOffset)) {
              if (es >= rangeStart && ee <= rangeEnd) {
                events.push({ kind: "scopePush" });
                scanRange(es, ee, conditionalContext);
                events.push({ kind: "scopePop" });
              }
            }
          }
          i = endOffset + 1;
          continue;
        }
        i = rangeEnd;
        continue;
      }
      if ((ch === "&" && src[i + 1] === "&") || (ch === "|" && src[i + 1] === "|") || (ch === "?" && src[i + 1] === "?")) {
        const rhsEnd = findShortCircuitRhsEnd(i + 2, rangeEnd);
        scanRange(i + 2, rhsEnd, true);
        i = rhsEnd;
        continue;
      }
      if (ch === "(") {
        const parenAssign = /^\(+\s*([A-Za-z_$][A-Za-z0-9_$]*)\s*\)+\s*(&&=|\|\|=|\?\?=|\*\*=|<<=|>>=|>>>=|\+=|-=|\*=|\/=|%=|&=|\|=|\^=|=)(?!=|>)/.exec(
          src.slice(i, rangeEnd),
        );
        if (parenAssign && parenAssign[1]) {
          events.push({ kind: "assign", name: parenAssign[1], source: null });
          i += parenAssign[0].length;
          continue;
        }
        const closeParen = findMatchingDelimiter(src, i, "(", ")", rangeEnd);
        if (closeParen >= 0) {
          const arrowPos = findArrowAfterParen(closeParen);
          if (arrowPos >= 0) {
            const paramNames = collectFunctionParamNames(src.slice(i + 1, closeParen));
            const bodyStart = skipTrivia(arrowPos + 2, rangeEnd);
            i = scanFunctionLike(i, closeParen, bodyStart, paramNames, src[bodyStart] !== "{");
            continue;
          }
        }
      }
      const boundaryBefore =
        (i === 0 || !/[A-Za-z0-9_$.]/.test(src[i - 1]!)) && !isPrecededByMemberDot(i);
      if (boundaryBefore && /[A-Za-z_$]/.test(ch)) {
        const wordM = /^[A-Za-z_$][A-Za-z0-9_$]*/.exec(src.slice(i, rangeEnd));
        const word = wordM?.[0] ?? "";
        if (word === "for") {
          pendingConditionalScope = false;
          let p = skipTrivia(i + word.length, rangeEnd);
          if (src.startsWith("await", p) && (p + 5 >= rangeEnd || !/[A-Za-z0-9_$]/.test(src[p + 5]!))) {
            p = skipTrivia(p + 5, rangeEnd);
          }
          if (src[p] === "(") {
            const closeParen = findMatchingDelimiter(src, p, "(", ")", rangeEnd);
            if (closeParen >= 0) {
              const headerBindings = collectForHeaderBindings(src.slice(p + 1, closeParen));
              events.push({
                kind: "scopePush",
                conditional: true,
                boundNames: headerBindings.declared,
              });
              for (const nm of headerBindings.assignments) {
                events.push({ kind: "assign", name: nm, source: null });
              }
              scanRange(p + 1, closeParen, conditionalContext);
              let bodyStart = skipTrivia(closeParen + 1, rangeEnd);
              if (src[bodyStart] === "{") {
                const bodyClose = findMatchingDelimiter(src, bodyStart, "{", "}", rangeEnd);
                if (bodyClose >= 0) {
                  events.push({ kind: "scopePush" });
                  scanRange(bodyStart + 1, bodyClose, conditionalContext);
                  events.push({ kind: "scopePop" });
                  events.push({ kind: "scopePop" });
                  i = bodyClose + 1;
                  continue;
                }
              } else {
                const bodyEnd = findArrowExpressionEnd(src, bodyStart, rangeEnd);
                events.push({ kind: "scopePush" });
                scanRange(bodyStart, bodyEnd, conditionalContext);
                events.push({ kind: "scopePop" });
                events.push({ kind: "scopePop" });
                i = bodyEnd;
                continue;
              }
            }
          }
        }
        if (controlKeywords.has(word)) {
          pendingConditionalScope = true;
        }
        if (word === "catch") {
          let p = skipTrivia(i + word.length, rangeEnd);
          let catchNames: string[] = [];
          if (src[p] === "(") {
            const closeParen = findMatchingDelimiter(src, p, "(", ")", rangeEnd);
            if (closeParen >= 0) {
              catchNames = collectFunctionParamNames(src.slice(p + 1, closeParen));
              p = skipTrivia(closeParen + 1, rangeEnd);
            }
          } else {
            p = skipTrivia(p, rangeEnd);
          }
          if (src[p] === "{") {
            const bodyClose = findMatchingDelimiter(src, p, "{", "}", rangeEnd);
            if (bodyClose >= 0) {
              events.push({ kind: "scopePush", conditional: true, boundNames: catchNames });
              scanRange(p + 1, bodyClose, conditionalContext);
              events.push({ kind: "scopePop" });
              pendingConditionalScope = false;
              i = bodyClose + 1;
              continue;
            }
          }
        }
        if (word !== "" && !controlKeywords.has(word) && word !== "await" && word !== "return" && word !== "typeof" && word !== "new" && word !== "delete" && word !== "void" && word !== "yield" && word !== "throw" && word !== "case" && word !== "default") {
          const afterWord = skipTrivia(i + word.length, rangeEnd);
          if (src.startsWith("=>", afterWord)) {
            const bodyStart = skipTrivia(afterWord + 2, rangeEnd);
            i = scanFunctionLike(-1, -1, bodyStart, [word], src[bodyStart] !== "{");
            continue;
          }
        }
        if (word === "function") {
          let p = i + word.length;
          p = skipTrivia(p, rangeEnd);
          if (src[p] === "*") {
            p = skipTrivia(p + 1, rangeEnd);
          }
          let fnName: string | undefined;
          if (src[p] !== "(" && src[p] !== "<") {
            const nameM = /^[A-Za-z_$][A-Za-z0-9_$]*/.exec(src.slice(p, rangeEnd));
            if (nameM) {
              fnName = nameM[0];
              p += nameM[0].length;
            }
            while (p < rangeEnd && /\s/.test(src[p]!)) p += 1;
          }
          if (p < rangeEnd && src[p] === "<") {
            const afterAngles = skipTsGenericAngleList(src, p, rangeEnd);
            if (afterAngles > p) p = skipTrivia(afterAngles, rangeEnd);
          }
          if (src[p] === "(") {
            const closeParen = findMatchingDelimiter(src, p, "(", ")", rangeEnd);
            if (closeParen >= 0) {
              const paramNames = collectFunctionParamNames(src.slice(p + 1, closeParen));
              const bodyStart = findFunctionBodyStart(closeParen);
              if (src[bodyStart] === "{") {
                if (fnName) events.push({ kind: "declare", name: fnName });
                i = scanFunctionLike(p, closeParen, bodyStart, paramNames, false);
                continue;
              }
            }
          }
        } else if (
          word !== "" &&
          !controlKeywords.has(word) &&
          word !== "await" && word !== "return" && word !== "typeof" && word !== "new" &&
          word !== "delete" && word !== "void" && word !== "yield" && word !== "throw" &&
          word !== "case" && word !== "default" && word !== "function" && word !== "class" &&
          word !== "const" && word !== "let" && word !== "var" && word !== "import" && word !== "export"
        ) {
          let prevPos = i - 1;
          while (prevPos >= rangeStart && /\s/.test(src[prevPos]!)) prevPos -= 1;
          const prevCh = prevPos >= rangeStart ? src[prevPos]! : "";
          let prevWord = "";
          if (prevPos >= rangeStart && /[A-Za-z0-9_$]/.test(prevCh)) {
            let ps = prevPos;
            while (ps > rangeStart && /[A-Za-z0-9_$]/.test(src[ps - 1]!)) ps -= 1;
            prevWord = src.slice(ps, prevPos + 1);
          }
          const modifiers = new Set([
            "static", "public", "private", "protected", "readonly", "async",
            "get", "set", "override", "abstract", "declare",
          ]);
          const methodContext =
            prevCh === "{" || prevCh === "," || prevCh === "}" || prevCh === ";" ||
            prevCh === "*" || modifiers.has(prevWord);
          let mp = methodContext ? skipTrivia(i + word.length, rangeEnd) : -1;
          if (src[mp] === "<") {
            const afterAngles = skipTsGenericAngleList(src, mp, rangeEnd);
            if (afterAngles > mp) mp = skipTrivia(afterAngles, rangeEnd);
          }
          if (src[mp] === "(") {
            const closeParen = findMatchingDelimiter(src, mp, "(", ")", rangeEnd);
            if (closeParen >= 0) {
              const arrowPos = findArrowAfterParen(closeParen);
              if (arrowPos < 0) {
                const bodyStart = findFunctionBodyStart(closeParen);
                if (src[bodyStart] === "{") {
                  const paramNames = collectFunctionParamNames(src.slice(mp + 1, closeParen));
                  i = scanFunctionLike(mp, closeParen, bodyStart, paramNames, false);
                  continue;
                }
              }
            }
          }
        }
      }
      if (boundaryBefore && (src.startsWith("const", i) || src.startsWith("let", i) || src.startsWith("var", i))) {
        const m = /^(const|let|var)\s*/.exec(src.slice(i, rangeEnd));
        if (m) {
          const mutable = m[1] !== "const";
          const patStart = skipTrivia(i + m[0].length, rangeEnd);
          const varScoped = m[1] === "var";
          if (src[patStart] === "{" || src[patStart] === "[") {
            const close = findMatchingDelimiter(src, patStart, src[patStart]!, src[patStart] === "{" ? "}" : "]", rangeEnd);
            if (close >= 0) {
              scanRange(patStart, close + 1, conditionalContext);
              const names = collectBindingPatternNames(src.slice(patStart, close + 1));
              for (const nm of names) events.push({ kind: "declare", name: nm, mutable, varScoped });
              i = close + 1;
              continue;
            }
          }
        }
      }
      if (
        boundaryBefore &&
        (src.startsWith("const", i) || src.startsWith("let", i) || src.startsWith("var", i) || src.startsWith("export", i))
      ) {
        const declM = /^(?:export\s+)?(const|let|var)\s+([A-Za-z_$][A-Za-z0-9_$]*)\s*(?::[^=;\n{}]*)?=/.exec(
          src.slice(i, rangeEnd),
        );
        if (declM && declM[2]) {
          const name = declM[2];
          const mutable = declM[1] !== "const";
          const varScoped = declM[1] === "var";
          const afterHeader = i + declM[0].length;
          const rhsStart = skipTrivia(afterHeader, rangeEnd);
          const aliasTermOk = (pos: number): { ok: boolean; next: number } => {
            let j = pos;
            while (j < rangeEnd && (src[j] === " " || src[j] === "\t")) j += 1;
            if (j >= rangeEnd || src[j] === "," || src[j] === ";" || src[j] === "}") {
              return { ok: true, next: j };
            }
            return afterIdentTerminates(pos);
          };
          const tryParseAlias = (from: number): { ident: string; end: number; termNext: number } | null => {
            let p = from;
            let openParens = 0;
            while (src[p] === "(") {
              openParens += 1;
              p = skipTrivia(p + 1, rangeEnd);
            }
            const m = /^([A-Za-z_$][A-Za-z0-9_$]*)/.exec(src.slice(p, rangeEnd));
            if (!m || !m[1]) return null;
            const ident = m[1];
            let q = p + ident.length;
            for (let k = 0; k < openParens; k++) {
              q = skipTrivia(q, rangeEnd);
              if (src[q] !== ")") return null;
              q += 1;
            }
            const termInfo = aliasTermOk(q);
            if (!termInfo.ok) return null;
            return { ident, end: q, termNext: termInfo.next };
          };
          const scheduleCommaDeclarators = (from: number, firstEndHint: number): void => {
            let p = from;
            let pd = 0, bd = 0, kd = 0;
            while (p < rangeEnd) {
              const skipped = skipQuotedOrComment(src, p, rangeEnd);
              if (skipped > p) { p = skipped; continue; }
              const c = src[p]!;
              if (pd === 0 && bd === 0 && kd === 0) {
                if (c === ";" || c === "\n" || c === "\r") break;
                if (c === ",") {
                  const nameStart = skipTrivia(p + 1, rangeEnd);
                  const nm = /^([A-Za-z_$][A-Za-z0-9_$]*)\s*(?::[^=;\n{}]*)?=/.exec(src.slice(nameStart, rangeEnd));
                  if (nm && nm[1]) {
                    const rhsPos = skipTrivia(nameStart + nm[0].length, rangeEnd);
                    const aliasRes = tryParseAlias(rhsPos);
                    if (aliasRes) {
                      scheduledEvents.push({
                        at: nameStart,
                        event: { kind: "alias", name: nm[1], source: aliasRes.ident, mutable, varScoped },
                        done: false,
                      });
                    } else {
                      scheduledEvents.push({
                        at: nameStart,
                        event: { kind: "declare", name: nm[1], mutable, varScoped },
                        done: false,
                      });
                    }
                  }
                }
              }
              if (c === "(") pd += 1;
              else if (c === ")") pd = Math.max(0, pd - 1);
              else if (c === "{") bd += 1;
              else if (c === "}") bd = Math.max(0, bd - 1);
              else if (c === "[") kd += 1;
              else if (c === "]") kd = Math.max(0, kd - 1);
              p += 1;
            }
            void firstEndHint;
          };
          scheduleCommaDeclarators(rhsStart, rhsStart);
          const aliasRes = tryParseAlias(rhsStart);
          if (aliasRes) {
            const term = aliasRes.termNext < rangeEnd ? src[aliasRes.termNext]! : "";
            events.push({ kind: "alias", name, source: aliasRes.ident, mutable, varScoped });
            i = term === ";" ? aliasRes.termNext + 1 : aliasRes.end;
            continue;
          }
          events.push({ kind: "declare", name, mutable, varScoped });
          i = afterHeader;
          continue;
        }
      }
      if (boundaryBefore) {
        let patStart = -1;
        if (ch === "[") {
          patStart = i;
        } else if (ch === "(") {
          const afterParen = skipTrivia(i + 1, rangeEnd);
          if (src[afterParen] === "{") patStart = afterParen;
        }
        if (patStart >= 0) {
          const open = src[patStart]!;
          if (open === "[" || open === "{") {
            const close = findMatchingDelimiter(src, patStart, open, open === "[" ? "]" : "}", rangeEnd);
            if (close >= 0) {
              let afterClose = skipTrivia(close + 1, rangeEnd);
              if (ch === "(" && src[afterClose] === ")") {
                afterClose = skipTrivia(afterClose + 1, rangeEnd);
              }
              if (
                src[afterClose] === "=" &&
                src[afterClose + 1] !== "=" &&
                src[afterClose + 1] !== ">"
              ) {
                const names = collectBindingPatternNames(src.slice(patStart, close + 1));
                for (const nm of names) events.push({ kind: "assign", name: nm, source: null });
                i = afterClose + 1;
                continue;
              }
            }
          }
        }
      }
      if (boundaryBefore && /[A-Za-z_$]/.test(ch)) {
        const identM = /^([A-Za-z_$][A-Za-z0-9_$]*)/.exec(src.slice(i, rangeEnd));
        const assignName = identM?.[1] ?? "";
        let opPos = assignName ? skipTrivia(i + assignName.length, rangeEnd) : rangeEnd;
        while (opPos < rangeEnd && src[opPos] === "!" && src[opPos + 1] !== "=") {
          opPos = skipTrivia(opPos + 1, rangeEnd);
        }
        const assignM = opPos < rangeEnd
          ? /^(&&=|\|\|=|\?\?=|\*\*=|<<=|>>=|>>>=|\+=|-=|\*=|\/=|%=|&=|\|=|\^=|=)(?!=|>)/.exec(src.slice(opPos, rangeEnd))
          : null;
        if (assignName && assignM && assignM[1]) {
          const name = assignName;
          const op = assignM[1];
          const keywords = new Set([
            "const", "let", "var", "export", "import", "return", "if", "else", "while", "for",
            "function", "class", "new", "typeof", "instanceof", "delete", "void", "case", "default",
          ]);
          if (!keywords.has(name)) {
            const afterEq = opPos + op.length;
            const rhsStart = skipTrivia(afterEq, rangeEnd);
            const rhsM = /^([A-Za-z_$][A-Za-z0-9_$]*)/.exec(src.slice(rhsStart, rangeEnd));
            let simpleSource: string | null = null;
            let advanceTo = rhsStart;
            if (op === "=" && rhsM && rhsM[1]) {
              const rhs = rhsM[1];
              const termInfo = afterIdentTerminates(rhsStart + rhs.length);
              const term = termInfo.next >= rangeEnd ? "" : src[termInfo.next]!;
              if (termInfo.ok) {
                simpleSource = rhs;
                advanceTo = term === ";" ? termInfo.next + 1 : rhsStart + rhs.length;
              }
            }
            const isConditional = pendingConditionalScope || conditionalContext;
            events.push({
              kind: "assign",
              name,
              source: op === "=" && !isConditional ? simpleSource : null,
            });
            if (pendingConditionalScope) pendingConditionalScope = false;
            if (simpleSource !== null) {
              i = advanceTo;
              continue;
            }
          }
        }
      }
      if (ch === "?" && src[i + 1] !== "." && src[i + 1] !== "?") {
        const colonIdx = findTernaryColonIndex(i + 1);
        if (colonIdx >= 0) {
          const branchEnd = findArrowExpressionEnd(src, colonIdx + 1, rangeEnd);
          scanRange(i + 1, colonIdx, true);
          scanRange(colonIdx + 1, branchEnd, true);
          i = branchEnd;
          continue;
        }
      }
      if (ch === ";") {
        pendingConditionalScope = false;
        i += 1;
        continue;
      }
      if (ch === "{") {
        const closeBlock = findMatchingDelimiter(src, i, "{", "}", rangeEnd);
        const blockLexNames =
          !conditionalContext && closeBlock >= 0
            ? collectBlockScopedNames(i + 1, closeBlock)
            : [];
        events.push({
          kind: "scopePush",
          ...(pendingConditionalScope ? { conditional: true } : {}),
          ...(blockLexNames.length > 0 ? { boundNames: blockLexNames } : {}),
        });
        pendingConditionalScope = false;
        i += 1;
        continue;
      }
      if (ch === "}") {
        events.push({ kind: "scopePop" });
        i += 1;
        continue;
      }
      i += 1;
    }
  };

  scanRange(0, src.length);

  interface LexBinding {
    readonly target: ImportedModuleInfo | null;
    readonly mutable: boolean;
  }
  interface LexScope {
    readonly bindings: Map<string, LexBinding>;
    readonly conditional?: boolean;
    readonly functionBody?: boolean;
  }
  const rootBindings = new Map<string, LexBinding>();
  for (const parsed of parsedImports) {
    for (const imp of parsed.refs) {
      let target: ImportedModuleInfo | null = null;
      if (!imp.nonModule) {
        try {
          target = resolveHooImportTarget(imp.specifier);
        } catch {
          target = null;
        }
      }
      rootBindings.set(imp.localName, { target, mutable: false });
    }
  }
  const scopeStack: LexScope[] = [{ bindings: rootBindings }];
  const bindInCurrentScope = (name: string, target: ImportedModuleInfo | null, mutable = false): void => {
    scopeStack[scopeStack.length - 1]!.bindings.set(name, { target, mutable });
  };
  const bindDeclaration = (
    name: string,
    target: ImportedModuleInfo | null,
    mutable: boolean,
    varScoped: boolean,
  ): void => {
    if (!varScoped) {
      bindInCurrentScope(name, target, mutable);
      return;
    }
    let fnIdx = -1;
    for (let si = scopeStack.length - 1; si >= 0; si--) {
      if (scopeStack[si]!.functionBody) {
        fnIdx = si;
        break;
      }
    }
    const targetIdx = fnIdx >= 0 ? fnIdx : 0;
    scopeStack[targetIdx]!.bindings.set(name, { target, mutable });
  };
  const updateBinding = (name: string, target: ImportedModuleInfo | null, mutableDefault = false): void => {
    for (let si = scopeStack.length - 1; si >= 0; si--) {
      const old = scopeStack[si]!.bindings.get(name);
      if (old) {
        scopeStack[si]!.bindings.set(name, { target, mutable: old.mutable });
        return;
      }
    }
    bindInCurrentScope(name, target, mutableDefault);
  };
  const resolveInScopes = (ident: string): ImportedModuleInfo | null | undefined => {
    let fnBoundary = -1;
    for (let si = scopeStack.length - 1; si >= 0; si--) {
      if (scopeStack[si]!.functionBody) {
        fnBoundary = si;
        break;
      }
    }
    const visited = new Set<string>();
    let cur: string | undefined = ident;
    while (cur && !visited.has(cur)) {
      visited.add(cur);
      let found = false;
      let binding: LexBinding | undefined;
      let foundScope = -1;
      for (let si = scopeStack.length - 1; si >= 0; si--) {
        if (scopeStack[si]!.bindings.has(cur)) {
          binding = scopeStack[si]!.bindings.get(cur);
          foundScope = si;
          found = true;
          break;
        }
      }
      if (!found) return undefined;
      if (!binding || binding.target === null) return null;
      if (fnBoundary >= 0 && foundScope < fnBoundary && binding.mutable) return null;
      return binding.target;
    }
    return undefined;
  };

  let laws = 0;
  let processedRegions = 0;
  for (const ev of events) {
    if (ev.kind === "scopePush") {
      const bindings = new Map<string, LexBinding>();
      for (const nm of ev.boundNames ?? []) bindings.set(nm, { target: null, mutable: true });
      scopeStack.push({
        bindings,
        ...(ev.conditional ? { conditional: true } : {}),
        ...(ev.functionBody ? { functionBody: true } : {}),
      });
      continue;
    }
    if (ev.kind === "scopePop") {
      if (scopeStack.length > 1) scopeStack.pop();
      continue;
    }
    if (ev.kind === "import") {
      bindInCurrentScope(ev.name, ev.target, false);
      continue;
    }
    if (ev.kind === "declare") {
      bindDeclaration(ev.name, null, ev.mutable ?? false, ev.varScoped ?? false);
      continue;
    }
    if (ev.kind === "alias") {
      const inConditionalScope = scopeStack.some((sc) => sc.conditional === true);
      const resolved = inConditionalScope ? null : resolveInScopes(ev.source);
      bindDeclaration(ev.name, resolved ?? null, ev.mutable ?? false, ev.varScoped ?? false);
      continue;
    }
    if (ev.kind === "assign") {
      const inConditional = scopeStack.some((sc) => sc.conditional === true || sc.functionBody === true);
      const resolved = ev.source !== null && !inConditional ? resolveInScopes(ev.source) : null;
      for (let si = scopeStack.length - 1; si >= 0; si--) {
        if (scopeStack[si]!.bindings.has(ev.name)) {
          const old = scopeStack[si]!.bindings.get(ev.name)!;
          scopeStack[si]!.bindings.set(ev.name, { target: resolved ?? null, mutable: old.mutable });
          break;
        }
      }
      continue;
    }
    const r = regions[ev.regionIdx]!;
    if (r.hasUnparsedDeps) {
      throw new OwlError(
        "Module",
        `Unsupported inline dependency expression in hoo(...) region in '${path.relative(process.cwd(), tsPath) || tsPath}'`,
        src,
      );
    }
    const modules = new Map<string, ImportedModuleInfo>();
    for (const dep of r.deps) {
      const info = resolveInScopes(dep.sourceIdent);
      if (!info) {
        throw new OwlError(
          "Module",
          `Unresolved dependency '${dep.sourceIdent}' in inline hoo(...) region in '${path.relative(process.cwd(), tsPath) || tsPath}'`,
        );
      }
      modules.set(dep.alias, info);
    }
    const regionCode = r.cookedCode ?? r.code;
    const decls = parseProgram(regionCode);
    const checked = checkProgram(decls, regionCode, undefined, {
      moduleId: `${tsPath}#region${ev.regionIdx}`,
      ...(modules.size > 0 ? { modules } : {}),
    });
    if (r.bindingName) {
      const inConditionalScope = scopeStack.some((sc) => sc.conditional === true);
      updateBinding(r.bindingName, inConditionalScope ? null : { checked }, false);
    }
    laws += checked.laws.length;
    processedRegions += 1;
  }
  return { regions: processedRegions, laws };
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
  requireGoOwnership = false,
): number {
  const rel = path.relative(process.cwd(), outPath);
  const existing = fs.existsSync(outPath) ? fs.readFileSync(outPath, "utf8") : null;
  if (
    existing !== null &&
    requireGoOwnership &&
    !existing.startsWith("// Code generated by Owl (hoo -> go). DO NOT EDIT.")
  ) {
    throw new Error(
      `Refusing to overwrite non-Owl-generated Go file '${rel}' (missing generated-file marker)`,
    );
  }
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

function validateCliHooPackageCollisions(
  hooFiles: ReadonlyArray<string>,
  packageOverride: string | undefined,
): void {
  const byGroup = new Map<string, Array<{ readonly abs: string; readonly source: string; readonly pkg: string }>>();
  for (const raw of hooFiles) {
    const abs = path.resolve(raw);
    let source: string;
    try {
      source = fs.readFileSync(abs, "utf8");
    } catch {
      continue;
    }
    const pkg = resolveGoPackageName(abs, source, packageOverride);
    const key = `${path.dirname(abs)}\u0000${pkg}`;
    let arr = byGroup.get(key);
    if (!arr) {
      arr = [];
      byGroup.set(key, arr);
    }
    arr.push({ abs, source, pkg });
  }
  const importsTarget = (fromAbs: string, fromSource: string, targetAbs: string): boolean => {
    const fromDir = path.dirname(fromAbs);
    const target = path.resolve(targetAbs);
    const re = /\bimport\s+(?:[^"'`;]*?\s+from\s+)?["']([^"']+)["']/g;
    let m: RegExpExecArray | null;
    while ((m = re.exec(fromSource)) !== null) {
      const spec = m[1]!;
      if (!spec.startsWith(".")) continue;
      if (path.resolve(fromDir, spec) === target) return true;
    }
    return false;
  };
  for (const [key, files] of byGroup) {
    if (files.length <= 1) continue;
    const pkg = key.split("\u0000")[1] ?? "owlgen";
    const claims = new Map<
      string,
      { readonly label: string; readonly abs: string; readonly source: string }
    >();
    for (const file of files.sort((a, b) => a.abs.localeCompare(b.abs))) {
      let checked;
      try {
        checked = loadHooModule(file.abs).checked;
      } catch {
        continue;
      }
      for (const origin of collectLocalGoSymbolOrigins(checked)) {
        const prev = claims.get(origin.symbol);
        if (!prev) {
          claims.set(origin.symbol, {
            label: origin.label,
            abs: file.abs,
            source: file.source,
          });
          continue;
        }
        if (prev.abs === file.abs) continue;
        if (
          importsTarget(prev.abs, prev.source, file.abs) ||
          importsTarget(file.abs, file.source, prev.abs)
        ) {
          continue;
        }
        const prevBase = path.basename(prev.abs);
        const curBase = path.basename(file.abs);
        throw new OwlError(
          "Codegen",
          `Go symbol collision in package '${pkg}': Go identifier '${origin.symbol}' is generated by both '${prev.label}' (${prevBase}) and '${origin.label}' (${curBase}). Rename one of the declarations before casting to Go.`,
        );
      }
    }
  }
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
    const activeGoHooFiles: string[] = [];
    const peerHooByDir = new Map<string, Set<string>>();

    for (const hooPath of files.hooFiles) {
      const absHoo = path.resolve(hooPath);
      const src = fs.readFileSync(absHoo, "utf8");
      if (!explicitHooSet.has(absHoo) && !shouldAutoSyncHooGo(absHoo, src)) {
        continue;
      }
      activeGoHooFiles.push(absHoo);
      const dir = path.dirname(absHoo);
      let peers = peerHooByDir.get(dir);
      if (!peers) {
        peers = new Set<string>();
        try {
          for (const entry of fs.readdirSync(dir)) {
            if (!entry.endsWith(".hoo")) continue;
            const sibAbs = path.resolve(dir, entry);
            const sibSrc = fs.readFileSync(sibAbs, "utf8");
            if (shouldAutoSyncHooGo(sibAbs, sibSrc)) {
              peers.add(sibAbs);
            }
          }
        } catch {
          // ignore directory read error
        }
        peerHooByDir.set(dir, peers);
      }
      peers.add(absHoo);
    }

    const goHooFiles = activeGoHooFiles;
    validateCliHooPackageCollisions(activeGoHooFiles, goPkgOverride);

    interface PlannedHooPackage {
      readonly pkg: string;
      readonly namesAll: Set<string>;
      readonly entriesAll: Map<string, GoNameBinding>;
      readonly emittedBeforeByFile: Map<string, Set<string>>;
      readonly namesBeforeByFile: Map<string, Set<string>>;
    }
    const plannedByGroup = new Map<string, PlannedHooPackage>();
    const plannedHoo = new Map<
      string,
      {
        readonly pkg: string;
        readonly namesBefore: Set<string>;
        readonly entriesAll: Map<string, GoNameBinding>;
        readonly namesAll: Set<string>;
        readonly emittedBefore: Set<string>;
      }
    >();
    {
      const allPeerHoo = new Set<string>();
      for (const hooPath of activeGoHooFiles) {
        allPeerHoo.add(path.resolve(hooPath));
        const peers = peerHooByDir.get(path.dirname(hooPath));
        if (peers) for (const p of peers) allPeerHoo.add(path.resolve(p));
      }
      const groupsByKey = new Map<string, { readonly dir: string; readonly pkg: string; readonly files: string[] }>();
      for (const abs of [...allPeerHoo].sort()) {
        let src = "";
        try {
          src = fs.readFileSync(abs, "utf8");
        } catch {
          continue;
        }
        const pkg = resolveGoPackageName(abs, src, goPkgOverride);
        const key = `${path.dirname(abs)}\u0000${pkg}`;
        let grp = groupsByKey.get(key);
        if (!grp) {
          grp = { dir: path.dirname(abs), pkg, files: [] };
          groupsByKey.set(key, grp);
        }
        grp.files.push(abs);
      }
      for (const [groupKey, grp] of groupsByKey) {
        grp.files.sort();
        const peerSet = peerHooByDir.get(grp.dir) ?? new Set<string>(grp.files);
        let emitted = new Set<string>();
        let names = new Set<string>();
        let entries = new Map<string, GoNameBinding>();
        const emittedBeforeByFile = new Map<string, Set<string>>();
        const namesBeforeByFile = new Map<string, Set<string>>();
        for (const abs of grp.files) {
          const snapEmitted = new Set(emitted);
          const snapNames = new Set(names);
          const snapEntries = new Map(entries);
          emittedBeforeByFile.set(abs, snapEmitted);
          namesBeforeByFile.set(abs, snapNames);
          let res: HooToGoCompileResult;
          try {
            const absSrc = fs.readFileSync(abs, "utf8");
            res = compileHooFileToGo(abs, {
              packageName: grp.pkg,
              peerHooFiles: peerSet,
              siblingHooFiles: goHooFiles,
              intMode: resolveGoIntMode(absSrc, goIntOverride),
              externalSamePkgNames: snapEmitted,
              externalSamePkgGoNames: snapEntries,
              reservedSamePkgNames: snapNames,
            });
          } catch {
            continue;
          }
          for (const sym of res.emittedSymbols ?? []) emitted.add(sym);
          for (const nm of res.generatedGoNames ?? []) names.add(nm);
          for (const [k, v] of res.generatedGoEntries ?? []) entries.set(k, v);
        }
        const finalNames = new Set(names);
        const finalEntries = new Map(entries);
        plannedByGroup.set(groupKey, {
          pkg: grp.pkg,
          namesAll: finalNames,
          entriesAll: finalEntries,
          emittedBeforeByFile,
          namesBeforeByFile,
        });
        for (const abs of grp.files) {
          plannedHoo.set(abs, {
            pkg: grp.pkg,
            namesBefore: new Set(namesBeforeByFile.get(abs) ?? []),
            entriesAll: finalEntries,
            namesAll: finalNames,
            emittedBefore: new Set(emittedBeforeByFile.get(abs) ?? []),
          });
        }
      }
    }

    const emittedByDirPkg = new Map<string, Set<string>>();
    const getDirPkgSet = (dir: string, pkg: string): Set<string> => {
      const key = `${path.resolve(dir)}::${pkg}`;
      let set = emittedByDirPkg.get(key);
      if (!set) {
        set = new Set<string>();
        emittedByDirPkg.set(key, set);
      }
      return set;
    };

    const claimedGoOutPaths = new Map<string, string>();
    const claimOutPath = (outPath: string, owner: string): void => {
      const resolved = path.resolve(outPath);
      const prev = claimedGoOutPaths.get(resolved);
      if (prev !== undefined && prev !== owner) {
        throw new Error(
          `Conflicting generated Go output path '${path.relative(process.cwd(), resolved)}' from '${prev}' and '${owner}'`,
        );
      }
      claimedGoOutPaths.set(resolved, owner);
    };

    const alreadyEmittedGoNamesByDirPkg = new Map<string, Set<string>>();
    const alreadyEmittedGoEntriesByDirPkg = new Map<string, Map<string, GoNameBinding>>();
    const getDirPkgGoNames = (dir: string, pkg: string): Set<string> => {
      const key = `${dir}\u0000${pkg}`;
      let set = alreadyEmittedGoNamesByDirPkg.get(key);
      if (!set) {
        set = new Set();
        alreadyEmittedGoNamesByDirPkg.set(key, set);
      }
      return set;
    };
    const getDirPkgGoEntries = (dir: string, pkg: string): Map<string, GoNameBinding> => {
      const key = `${dir}\u0000${pkg}`;
      let map = alreadyEmittedGoEntriesByDirPkg.get(key);
      if (!map) {
        map = new Map();
        alreadyEmittedGoEntriesByDirPkg.set(key, map);
      }
      return map;
    };

    interface PendingGoFileInfo {
      readonly kind: "hoo" | "go";
      readonly absPath: string;
      readonly dir: string;
      readonly pkg: string;
      readonly peerSet?: Set<string>;
      readonly snapshotEmitted: Set<string>;
      readonly snapshotGoNames: Set<string>;
      readonly snapshotGoEntries: Map<string, GoNameBinding>;
      readonly externalEntries: Map<string, GoNameBinding>;
      res: HooToGoCompileResult | GoInlineCompileResult;
    }
    const pendingInfo: PendingGoFileInfo[] = [];
    const groupKeyOf = (dir: string, pkg: string): string => `${path.resolve(dir)}\u0000${pkg}`;
    const registerPending = (info: PendingGoFileInfo): void => {
      claimOutPath(info.res.outPath, path.relative(process.cwd(), info.absPath));
      pendingInfo.push(info);
    };

    for (const hooPath of activeGoHooFiles) {
      const dir = path.dirname(hooPath);
      const peerSet = peerHooByDir.get(dir);
      const hooSrc = fs.readFileSync(hooPath, "utf8");
      const hooIntMode = resolveGoIntMode(hooSrc, goIntOverride);
      const probeRes = compileHooFileToGo(hooPath, {
        ...(goPkgOverride ? { packageName: goPkgOverride } : {}),
        ...(peerSet ? { peerHooFiles: peerSet } : {}),
        siblingHooFiles: goHooFiles,
        intMode: hooIntMode,
      });
      const planned = plannedHoo.get(path.resolve(hooPath));
      const alreadyEmitted = getDirPkgSet(dir, probeRes.packageName);
      const alreadyGoNames = getDirPkgGoNames(dir, probeRes.packageName);
      const alreadyGoEntries = getDirPkgGoEntries(dir, probeRes.packageName);
      const snapshotEmitted = new Set([...alreadyEmitted, ...(planned?.emittedBefore ?? [])]);
      const snapshotGoNames = new Set([...alreadyGoNames, ...(planned?.namesBefore ?? [])]);
      const snapshotGoEntries = new Map(alreadyGoEntries);
      if (planned) {
        for (const [k, v] of planned.entriesAll) snapshotGoEntries.set(k, v);
      }
      const externalEntries = new Map(snapshotGoEntries);
      const res =
        alreadyEmitted.size > 0 || planned
          ? compileHooFileToGo(hooPath, {
              ...(goPkgOverride ? { packageName: goPkgOverride } : {}),
              ...(peerSet ? { peerHooFiles: peerSet } : {}),
              siblingHooFiles: goHooFiles,
              intMode: hooIntMode,
              externalSamePkgNames: snapshotEmitted,
              externalSamePkgGoNames: snapshotGoEntries,
              reservedSamePkgNames: snapshotGoNames,
            })
          : probeRes;
      for (const sym of res.emittedSymbols ?? []) alreadyEmitted.add(sym);
      for (const name of res.generatedGoNames ?? []) alreadyGoNames.add(name);
      for (const [k, v] of res.generatedGoEntries ?? []) alreadyGoEntries.set(k, v);
      registerPending({
        kind: "hoo",
        absPath: hooPath,
        dir,
        pkg: res.packageName,
        ...(peerSet ? { peerSet } : {}),
        snapshotEmitted,
        snapshotGoNames,
        snapshotGoEntries,
        externalEntries,
        res,
      });
    }

    for (const goPath of files.goFiles) {
      const absGo = path.resolve(goPath);
      const dir = path.dirname(absGo);
      const outPath = path.resolve(getHooGoOutPath(absGo));
      const src = fs.readFileSync(absGo, "utf8");
      const regions = extractHooRegions(src, { language: "go" });
      if (regions.length === 0) {
        if (fs.existsSync(outPath)) {
          const pkgName = resolveGoPackageName(absGo, src, goPkgOverride);
          const emptyCode = `// Code generated by Owl (hoo -> go). DO NOT EDIT.\n// Source: (no inline hoo regions)\n\npackage ${pkgName}\n`;
          pelletCount += syncPelletFile(outPath, emptyCode, checkOnly, stale, "Cast pellet:", true);
        }
        continue;
      }
      const peerSet = peerHooByDir.get(dir);
      const probeRes = compileGoInlineFileToGo(absGo, {
        ...(goPkgOverride ? { packageName: goPkgOverride } : {}),
        ...(peerSet ? { peerHooFiles: peerSet } : {}),
        siblingHooFiles: goHooFiles,
        ...(goIntOverride !== undefined ? { intMode: goIntOverride } : {}),
      });
      const alreadyEmitted = getDirPkgSet(dir, probeRes.packageName);
      const alreadyGoNames = getDirPkgGoNames(dir, probeRes.packageName);
      const alreadyGoEntries = getDirPkgGoEntries(dir, probeRes.packageName);
      const plannedPkg = plannedByGroup.get(groupKeyOf(dir, probeRes.packageName));
      const snapshotEmitted = new Set(alreadyEmitted);
      const snapshotGoNames = new Set([...alreadyGoNames, ...(plannedPkg?.namesAll ?? [])]);
      const snapshotGoEntries = new Map(alreadyGoEntries);
      if (plannedPkg) {
        for (const [k, v] of plannedPkg.entriesAll) snapshotGoEntries.set(k, v);
      }
      const externalEntries = new Map(snapshotGoEntries);
      const res =
        alreadyEmitted.size > 0 || plannedPkg
          ? compileGoInlineFileToGo(absGo, {
              ...(goPkgOverride ? { packageName: goPkgOverride } : {}),
              ...(peerSet ? { peerHooFiles: peerSet } : {}),
              siblingHooFiles: goHooFiles,
              ...(goIntOverride !== undefined ? { intMode: goIntOverride } : {}),
              externalSamePkgNames: snapshotEmitted,
              externalSamePkgGoNames: snapshotGoEntries,
              reservedSamePkgNames: snapshotGoNames,
            })
          : probeRes;
      for (const sym of res.emittedSymbols ?? []) alreadyEmitted.add(sym);
      for (const name of res.generatedGoNames ?? []) alreadyGoNames.add(name);
      for (const [k, v] of res.generatedGoEntries ?? []) alreadyGoEntries.set(k, v);
      registerPending({
        kind: "go",
        absPath: absGo,
        dir,
        pkg: res.packageName,
        ...(peerSet ? { peerSet } : {}),
        snapshotEmitted,
        snapshotGoNames,
        snapshotGoEntries,
        externalEntries,
        res,
      });
    }

    // Package-wide second pass: resolve forward imports across files that were compiled
    // before their targets' final Go symbol names were known.
    const groups = new Map<string, PendingGoFileInfo[]>();
    for (const info of pendingInfo) {
      const key = groupKeyOf(info.dir, info.pkg);
      const list = groups.get(key);
      if (list) list.push(info);
      else groups.set(key, [info]);
    }
    for (const infos of groups.values()) {
      if (infos.length <= 1) continue;
      const mergedEntries = new Map<string, GoNameBinding>();
      for (const info of infos) {
        for (const [k, v] of info.externalEntries) {
          if (!mergedEntries.has(k)) mergedEntries.set(k, v);
        }
      }
      for (const info of infos) {
        for (const [k, v] of info.res.generatedGoEntries ?? []) {
          if (!mergedEntries.has(k)) mergedEntries.set(k, v);
        }
      }
      for (const info of infos) {
        if (info.kind === "hoo") {
          const infoSrc = fs.readFileSync(info.absPath, "utf8");
          info.res = compileHooFileToGo(info.absPath, {
            packageName: info.pkg,
            ...(info.peerSet ? { peerHooFiles: info.peerSet } : {}),
            siblingHooFiles: goHooFiles,
            intMode: resolveGoIntMode(infoSrc, goIntOverride),
            externalSamePkgNames: info.snapshotEmitted,
            externalSamePkgGoNames: mergedEntries,
            reservedSamePkgNames: info.snapshotGoNames,
          });
        } else {
          info.res = compileGoInlineFileToGo(info.absPath, {
            packageName: info.pkg,
            ...(info.peerSet ? { peerHooFiles: info.peerSet } : {}),
            siblingHooFiles: goHooFiles,
            ...(goIntOverride !== undefined ? { intMode: goIntOverride } : {}),
            externalSamePkgNames: info.snapshotEmitted,
            externalSamePkgGoNames: mergedEntries,
            reservedSamePkgNames: info.snapshotGoNames,
          });
        }
      }
    }

    const pendingGoPellets: Array<{ readonly outPath: string; readonly goCode: string }> = [];
    for (const info of pendingInfo) {
      pendingGoPellets.push({ outPath: info.res.outPath, goCode: info.res.goCode });
      if (info.kind === "go") {
        const goRes = info.res as GoInlineCompileResult;
        if (goRes.needsInlineStub && goRes.inlineStubPath && goRes.inlineStubCode) {
          inlineStubs.set(goRes.inlineStubPath, goRes.inlineStubCode);
        }
      }
    }

    for (const p of pendingGoPellets) {
      pelletCount += syncPelletFile(p.outPath, p.goCode, checkOnly, stale, "Cast pellet:", true);
    }
    for (const [stubPath, stubCode] of inlineStubs) {
      pelletCount += syncPelletFile(stubPath, stubCode, checkOnly, stale, "Cast pellet:", true);
    }

    // Retire generated hooInline stubs that are no longer required (e.g. a user supplied
    // their own hooInline implementation, or an external test package no longer needs one).
    const scanDirs = new Set<string>();
    for (const goPath of files.goFiles) scanDirs.add(path.dirname(path.resolve(goPath)));
    for (const dir of scanDirs) {
      let names: string[] = [];
      try {
        names = fs.readdirSync(dir);
      } catch {
        names = [];
      }
      const stubCandidates = names.filter(
        (nm) =>
          nm === "hoo_inline.gen.go" ||
          /^hoo_inline(?:_.+)?\.gen_test\.go$/.test(nm),
      );
      for (const nm of stubCandidates) {
        const stubPath = path.join(dir, nm);
        const resolved = path.resolve(stubPath);
        if (inlineStubs.has(stubPath) || inlineStubs.has(resolved)) continue;
        let existing: string;
        try {
          existing = fs.readFileSync(stubPath, "utf8");
        } catch {
          continue;
        }
        if (!existing.startsWith("// Code generated by Owl (hoo -> go). DO NOT EDIT.")) continue;
        const stubPkg = extractGoPackageDecl(existing);
        if (stubPkg && isHooInlineStubNeeded(dir, stubPkg)) continue;
        if (checkOnly) {
          stale.push(path.relative(process.cwd(), stubPath));
        } else {
          fs.unlinkSync(stubPath);
          console.log(`Removed obsolete pellet: ${path.relative(process.cwd(), stubPath)}`);
        }
      }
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
      const leanCode = generateLeanFromHoo(regions.map((r) => r.cookedCode ?? r.code).join("\n\n"), {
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
    const leanCode = generateLeanFromHoo(regions.map((r) => r.cookedCode ?? r.code).join("\n\n"), {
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
