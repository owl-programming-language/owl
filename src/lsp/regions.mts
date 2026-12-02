export interface HooRegion {
  readonly startOffset: number;
  readonly endOffset: number;
  readonly code: string;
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

function findClosingBacktick(text: string, contentStart: number): { endOffset: number; hasInterpolation: boolean } {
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

export function extractHooRegions(docText: string): HooRegion[] {
  const regions: HooRegion[] = [];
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

    // Single/double quoted strings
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

    // Unrelated template literal
    if (ch === "`") {
      const { endOffset } = findClosingBacktick(docText, i + 1);
      i = endOffset >= 0 ? endOffset + 1 : docText.length;
      continue;
    }

    // Check for identifier `hoo`
    if (
      ch === "h" &&
      docText.startsWith("hoo", i) &&
      (i === 0 || !isIdentChar(docText[i - 1]!)) &&
      (i + 3 >= docText.length || !isIdentChar(docText[i + 3]!))
    ) {
      let j = skipWhitespace(docText, i + 3);
      let isParenCall = false;
      if (docText[j] === "(") {
        isParenCall = true;
        j = skipWhitespace(docText, j + 1);
      }
      if (docText[j] === "`") {
        const startOffset = j + 1;
        const { endOffset, hasInterpolation } = findClosingBacktick(docText, startOffset);
        if (endOffset >= 0 && !hasInterpolation) {
          if (isParenCall) {
            const afterClose = skipWhitespace(docText, endOffset + 1);
            if (docText[afterClose] === ")") {
              regions.push({
                startOffset,
                endOffset,
                code: docText.slice(startOffset, endOffset),
              });
              i = afterClose + 1;
              continue;
            }
          } else {
            regions.push({
              startOffset,
              endOffset,
              code: docText.slice(startOffset, endOffset),
            });
            i = endOffset + 1;
            continue;
          }
        }
      }
    }

    i += 1;
  }

  return regions;
}
