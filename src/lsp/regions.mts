export interface HooDepRef {
  readonly alias: string;
  readonly sourceIdent: string;
}

export interface HooRegion {
  readonly startOffset: number;
  readonly endOffset: number;
  readonly code: string;
  readonly callee?: "hoo" | "hooInline";
  readonly bindingName?: string;
  readonly deps: ReadonlyArray<HooDepRef>;
}

export interface ExtractRegionsOptions {
  readonly language?: "ts" | "go";
}

export interface TsHooImportRef {
  readonly localName: string;
  readonly specifier: string;
}

function isIdentChar(ch: string): boolean {
  return (
    (ch >= "a" && ch <= "z") ||
    (ch >= "A" && ch <= "Z") ||
    (ch >= "0" && ch <= "9") ||
    ch === "_" ||
    ch === "$"
  );
}

function skipWhitespace(text: string, i: number): number {
  while (i < text.length) {
    const ch = text[i]!;
    if (ch === " " || ch === "\t" || ch === "\r" || ch === "\n") {
      i += 1;
    } else if (ch === "/" && text[i + 1] === "/") {
      i += 2;
      while (i < text.length && text[i] !== "\n") i += 1;
    } else if (ch === "/" && text[i + 1] === "*") {
      i += 2;
      while (i < text.length && !(text[i] === "*" && text[i + 1] === "/")) i += 1;
      i += 2;
    } else {
      break;
    }
  }
  return i;
}

function findClosingRawBacktick(text: string, contentStart: number): { endOffset: number; hasInterpolation: boolean } {
  const closeIdx = text.indexOf("`", contentStart);
  return { endOffset: closeIdx, hasInterpolation: false };
}

function findClosingBacktick(
  text: string,
  contentStart: number,
  rawBacktick = false,
): { endOffset: number; hasInterpolation: boolean } {
  if (rawBacktick) {
    return findClosingRawBacktick(text, contentStart);
  }
  let i = contentStart;
  let hasInterpolation = false;
  while (i < text.length) {
    const ch = text[i]!;
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === "`") {
      return { endOffset: i, hasInterpolation };
    }
    if (ch === "$" && text[i + 1] === "{") {
      hasInterpolation = true;
      i += 2;
      let depth = 1;
      while (i < text.length && depth > 0) {
        const c = text[i]!;
        if (c === "\\") {
          i += 2;
          continue;
        }
        if (c === "{") depth += 1;
        else if (c === "}") depth -= 1;
        else if (c === '"' || c === "'") {
          const q = c;
          i += 1;
          while (i < text.length && text[i] !== q) {
            if (text[i] === "\\") i += 2;
            else i += 1;
          }
        }
        i += 1;
      }
      continue;
    }
    i += 1;
  }
  return { endOffset: -1, hasInterpolation };
}

function parseDepsObject(raw: string): HooDepRef[] | null {
  const trimmed = raw.trim();
  if (!trimmed.startsWith("{") || !trimmed.endsWith("}")) {
    return null;
  }
  const inner = trimmed.slice(1, -1).trim();
  if (inner === "") {
    return [];
  }
  const deps: HooDepRef[] = [];
  for (const part of inner.split(",")) {
    const item = part.trim();
    if (!item) continue;
    const colonIdx = item.indexOf(":");
    if (colonIdx >= 0) {
      const alias = item.slice(0, colonIdx).trim();
      const sourceIdent = item.slice(colonIdx + 1).trim();
      if (!/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(alias) || !/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(sourceIdent)) {
        return null;
      }
      deps.push({ alias, sourceIdent });
    } else {
      if (!/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(item)) {
        return null;
      }
      deps.push({ alias: item, sourceIdent: item });
    }
  }
  return deps;
}

function findPreviousBindingName(docText: string, hooStart: number): string | undefined {
  const windowStart = Math.max(0, hooStart - 160);
  const before = docText.slice(windowStart, hooStart);
  const m = /(?:^|[\n;{}])\s*(?:export\s+)?(?:const|let|var)\s+([A-Za-z_$][A-Za-z0-9_$]*)(?:\s*[^=\n;{}]*)?=\s*$/.exec(
    before,
  );
  const ident = m?.[1];
  return ident && ident !== "_" ? ident : undefined;
}

export function extractTsImports(docText: string): TsHooImportRef[] {
  const refs: TsHooImportRef[] = [];
  const nsRegex =
    /^\s*import\s+(?:\*\s+as\s+([A-Za-z_$][A-Za-z0-9_$]*)|([A-Za-z_$][A-Za-z0-9_$]*))\s+from\s+["']([^"']+)["']/gm;
  let m: RegExpExecArray | null;
  while ((m = nsRegex.exec(docText)) !== null) {
    const localName = m[1] ?? m[2];
    const specifier = m[3];
    if (localName && specifier) {
      refs.push({ localName, specifier });
    }
  }
  return refs;
}

function matchHooCallee(docText: string, i: number): "hooInline" | "hoo" | null {
  if (i > 0 && (isIdentChar(docText[i - 1]!) || docText[i - 1] === ".")) {
    return null;
  }
  if (
    docText.startsWith("hooInline", i) &&
    (i + 9 >= docText.length || !isIdentChar(docText[i + 9]!))
  ) {
    return "hooInline";
  }
  if (
    docText.startsWith("hoo", i) &&
    (i + 3 >= docText.length || !isIdentChar(docText[i + 3]!))
  ) {
    return "hoo";
  }
  return null;
}

export function extractHooRegions(
  docText: string,
  options?: ExtractRegionsOptions,
): HooRegion[] {
  const regions: HooRegion[] = [];
  const isGo = options?.language === "go";
  let i = 0;

  while (i < docText.length) {
    const ch = docText[i]!;

    // Line comment
    if (ch === "/" && docText[i + 1] === "/") {
      i += 2;
      while (i < docText.length && docText[i] !== "\n") i += 1;
      continue;
    }

    // Block comment
    if (ch === "/" && docText[i + 1] === "*") {
      i += 2;
      while (i < docText.length && !(docText[i] === "*" && docText[i + 1] === "/")) i += 1;
      i += 2;
      continue;
    }

    // Single/double quoted strings (and Go rune literals)
    if (ch === '"' || ch === "'") {
      const q = ch;
      i += 1;
      while (i < docText.length) {
        if (docText[i] === "\\") {
          i += 2;
          continue;
        }
        if (docText[i] === q) {
          i += 1;
          break;
        }
        i += 1;
      }
      continue;
    }

    // Unrelated template literal / Go raw string
    if (ch === "`") {
      const { endOffset } = findClosingBacktick(docText, i + 1, isGo);
      i = endOffset >= 0 ? endOffset + 1 : docText.length;
      continue;
    }

    // Check for identifier `hooInline` or `hoo`
    if (ch === "h") {
      const callee = matchHooCallee(docText, i);
      if (callee !== null) {
        const rawBacktick = isGo || callee === "hooInline";
        const bindingName = findPreviousBindingName(docText, i);
        let j = skipWhitespace(docText, i + callee.length);
        let isParenCall = false;
        let deps: HooDepRef[] = [];
        if (docText[j] === "(") {
          isParenCall = true;
          j = skipWhitespace(docText, j + 1);
          if (docText[j] === "{") {
            const braceStart = j;
            j += 1;
            let depth = 1;
            while (j < docText.length && depth > 0) {
              if (docText[j] === "{") depth += 1;
              else if (docText[j] === "}") depth -= 1;
              j += 1;
            }
            const parsedDeps = parseDepsObject(docText.slice(braceStart, j));
            j = skipWhitespace(docText, j);
            if (parsedDeps !== null && docText[j] === ",") {
              deps = parsedDeps;
              j = skipWhitespace(docText, j + 1);
            } else {
              j = braceStart;
            }
          }
        }
        if (docText[j] === "`") {
          const startOffset = j + 1;
          const { endOffset, hasInterpolation } = findClosingBacktick(docText, startOffset, rawBacktick);
          if (endOffset >= 0 && !hasInterpolation) {
            if (isParenCall) {
              const afterClose = skipWhitespace(docText, endOffset + 1);
              if (docText[afterClose] === ")") {
                regions.push({
                  startOffset,
                  endOffset,
                  code: docText.slice(startOffset, endOffset),
                  callee,
                  ...(bindingName !== undefined ? { bindingName } : {}),
                  deps,
                });
                i = afterClose + 1;
                continue;
              }
            } else if (!isGo && callee === "hoo") {
              regions.push({
                startOffset,
                endOffset,
                code: docText.slice(startOffset, endOffset),
                callee,
                ...(bindingName !== undefined ? { bindingName } : {}),
                deps,
              });
              i = endOffset + 1;
              continue;
            }
          }
        }
      }
    }

    i += 1;
  }

  return regions;
}
