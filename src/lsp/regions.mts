export interface HooDepRef {
  readonly alias: string;
  readonly sourceIdent: string;
}

export interface HooRegion {
  readonly startOffset: number;
  readonly endOffset: number;
  readonly code: string;
  readonly cookedCode?: string;
  readonly callee?: "hoo" | "hooInline";
  readonly bindingName?: string;
  readonly deps: ReadonlyArray<HooDepRef>;
  readonly hasUnparsedDeps?: boolean;
}

export interface ExtractRegionsOptions {
  readonly language?: "ts" | "go";
}

export interface TsHooImportRef {
  readonly localName: string;
  readonly specifier: string;
  readonly importedName?: string;
  readonly typeOnly?: true;
  readonly nonModule?: true;
}

export interface ParsedTsImport {
  readonly start: number;
  readonly end: number;
  readonly refs: ReadonlyArray<TsHooImportRef>;
}

function isIdentChar(ch: string): boolean {
  if (!ch) return false;
  if (
    (ch >= "a" && ch <= "z") ||
    (ch >= "A" && ch <= "Z") ||
    (ch >= "0" && ch <= "9") ||
    ch === "_" ||
    ch === "$"
  ) {
    return true;
  }
  if (ch.charCodeAt(0) < 128) return false;
  return /^[\p{L}\p{Nl}\p{Nd}\p{Mn}\p{Mc}\p{Pc}]$/u.test(ch);
}

function isIdentStartChar(ch: string): boolean {
  if (!ch) return false;
  if ((ch >= "a" && ch <= "z") || (ch >= "A" && ch <= "Z") || ch === "_" || ch === "$") return true;
  if (ch.charCodeAt(0) < 128) return false;
  return /^[\p{L}\p{Nl}]$/u.test(ch);
}

function skipWhitespace(text: string, i: number): number {
  while (i < text.length) {
    const ch = text[i]!;
    if (/\s/.test(ch)) {
      i += 1;
    } else if (ch === "/" && text[i + 1] === "/") {
      i += 2;
      while (i < text.length && text[i] !== "\n" && text[i] !== "\r" && text[i] !== "\u2028" && text[i] !== "\u2029") i += 1;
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

export function findClosingBacktick(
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

function stripDepsComments(raw: string): string {
  return raw
    .replace(/\/\*[\s\S]*?\*\//g, " ")
    .replace(/\/\/[^\n]*/g, " ");
}

function extractBraceSubstring(raw: string, openBraceIdx: number): string | null {
  let depth = 0;
  let i = openBraceIdx;
  while (i < raw.length) {
    const c = raw[i]!;
    if (c === "/" && raw[i + 1] === "/") {
      i += 2;
      while (i < raw.length && raw[i] !== "\n") i += 1;
      continue;
    }
    if (c === "/" && raw[i + 1] === "*") {
      i += 2;
      while (i < raw.length && !(raw[i] === "*" && raw[i + 1] === "/")) i += 1;
      i += 2;
      continue;
    }
    if (c === '"' || c === "'") {
      const q = c;
      i += 1;
      while (i < raw.length && raw[i] !== q) {
        if (raw[i] === "\\") i += 2;
        else i += 1;
      }
      if (i >= raw.length) return null;
      i += 1;
      continue;
    }
    if (c === "`") {
      i += 1;
      while (i < raw.length && raw[i] !== "`") {
        if (raw[i] === "\\") i += 2;
        else i += 1;
      }
      if (i >= raw.length) return null;
      i += 1;
      continue;
    }
    if (c === "{") depth += 1;
    else if (c === "}") {
      depth -= 1;
      if (depth === 0) {
        return raw.slice(openBraceIdx, i + 1);
      }
    }
    i += 1;
  }
  return null;
}

function parseDepsObject(raw: string): HooDepRef[] | null {
  const trimmed = raw.trim();
  if (!trimmed.startsWith("{") || !trimmed.endsWith("}")) {
    return null;
  }
  const inner = stripDepsComments(trimmed.slice(1, -1)).trim();
  if (inner === "") {
    return [];
  }
  const parts: string[] = [];
  let cur = "";
  let depthParen = 0;
  let depthBrace = 0;
  let depthBracket = 0;
  let i = 0;
  while (i < inner.length) {
    const c = inner[i]!;
    if (c === '"' || c === "'") {
      const q = c;
      cur += c;
      i += 1;
      while (i < inner.length && inner[i] !== q) {
        if (inner[i] === "\\") {
          cur += inner[i]! + (inner[i + 1] ?? "");
          i += 2;
        } else {
          cur += inner[i]!;
          i += 1;
        }
      }
      if (i < inner.length) {
        cur += inner[i]!;
        i += 1;
      }
      continue;
    }
    if (c === "(") depthParen += 1;
    else if (c === ")") depthParen -= 1;
    else if (c === "{") depthBrace += 1;
    else if (c === "}") depthBrace -= 1;
    else if (c === "[") depthBracket += 1;
    else if (c === "]") depthBracket -= 1;
    if (c === "," && depthParen === 0 && depthBrace === 0 && depthBracket === 0) {
      parts.push(cur);
      cur = "";
    } else {
      cur += c;
    }
    i += 1;
  }
  if (cur.trim() !== "") parts.push(cur);

  const unquoteKey = (k: string): string | null => {
    const t = k.trim();
    if (/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(t)) return t;
    if ((t.startsWith('"') && t.endsWith('"')) || (t.startsWith("'") && t.endsWith("'"))) {
      const innerStr = t.slice(1, -1);
      if (innerStr === "" || /["'\\\n\r]/.test(innerStr)) return null;
      return innerStr;
    }
    return null;
  };

  const deps: HooDepRef[] = [];
  for (const part of parts) {
    const item = part.trim();
    if (!item) continue;
    let colonIdx = -1;
    let quote: string | null = null;
    let pd = 0;
    let bd = 0;
    for (let k = 0; k < item.length; k++) {
      const ch = item[k]!;
      if (quote !== null) {
        if (ch === "\\") k += 1;
        else if (ch === quote) quote = null;
        continue;
      }
      if (ch === '"' || ch === "'") {
        quote = ch;
        continue;
      }
      if (ch === "(") pd += 1;
      else if (ch === ")") pd -= 1;
      else if (ch === "{") bd += 1;
      else if (ch === "}") bd -= 1;
      else if (ch === ":" && pd === 0 && bd === 0) {
        colonIdx = k;
        break;
      }
    }
    if (colonIdx >= 0) {
      const alias = unquoteKey(item.slice(0, colonIdx));
      const sourceIdent = item.slice(colonIdx + 1).trim();
      if (!alias || !/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(sourceIdent)) {
        return null;
      }
      deps.push({ alias, sourceIdent });
    } else {
      const alias = unquoteKey(item);
      if (!alias) return null;
      deps.push({ alias, sourceIdent: alias });
    }
  }
  return deps;
}

function stripTrailingJsTrivia(raw: string): string {
  let out = raw;
  for (let iter = 0; iter < 64; iter++) {
    out = out.replace(/\s+$/, "");
    if (out.endsWith("*/")) {
      const start = out.lastIndexOf("/*");
      if (start >= 0) {
        out = out.slice(0, start);
        continue;
      }
      break;
    }
    const lastNl = out.lastIndexOf("\n");
    const line = out.slice(lastNl + 1);
    if (line.trimStart().startsWith("//")) {
      out = out.slice(0, lastNl + 1);
      continue;
    }
    const lineComment = out.lastIndexOf("//");
    if (lineComment >= 0 && !out.slice(lineComment).includes("\n")) {
      const prevCh = lineComment > 0 ? out[lineComment - 1]! : "";
      if (lineComment === 0 || /[\s;{}=,(]/.test(prevCh)) {
        out = out.slice(0, lineComment);
        continue;
      }
    }
    break;
  }
  return out;
}

function findPreviousBindingName(docText: string, hooStart: number): string | undefined {
  const windowStart = Math.max(0, hooStart - 500);
  const before = stripTrailingJsTrivia(docText.slice(windowStart, hooStart));
  const m = /(?:^|[\n;{}])\s*(?:export\s+)?(?:const|let|var)\s+([A-Za-z_$][A-Za-z0-9_$]*)(?:\s*[^=\n;{}]*)?=\s*\(*\s*$/.exec(
    before,
  );
  if (m?.[1] && m[1] !== "_") return m[1];
  const commaM = /(?:^|[\n;])\s*(?:export\s+)?(?:const|let|var)\b[^;\n{}]*,\s*([A-Za-z_$][A-Za-z0-9_$]*)(?:\s*:[^=;\n{}]*)?\s*=\s*\(*\s*$/.exec(
    before,
  );
  const commaIdent = commaM?.[1];
  return commaIdent && commaIdent !== "_" ? commaIdent : undefined;
}

function skipTsTrivia(text: string, from: number, limit: number): number {
  let i = from;
  while (i < limit) {
    const ch = text[i]!;
    if (/\s/.test(ch)) { i += 1; continue; }
    if (ch === "/" && text[i + 1] === "/") {
      i += 2;
      while (i < limit && text[i] !== "\n" && text[i] !== "\r") i += 1;
      continue;
    }
    if (ch === "/" && text[i + 1] === "*") {
      i += 2;
      while (i < limit && !(text[i] === "*" && text[i + 1] === "/")) i += 1;
      i += 2;
      continue;
    }
    break;
  }
  return i;
}

function skipTsQuoted(text: string, pos: number, limit: number): number | null {
  const q = text[pos];
  if (q !== '"' && q !== "'") return null;
  let i = pos + 1;
  while (i < limit) {
    if (text[i] === "\\") { i += 2; continue; }
    if (text[i] === q) return i + 1;
    i += 1;
  }
  return null;
}

function parseTsImportClause(
  clause: string,
  specifier: string,
  typeOnly: boolean,
): TsHooImportRef[] {
  const refs: TsHooImportRef[] = [];
  const ident = "[\\p{L}\\p{Nl}_$][\\p{L}\\p{Nl}\\p{Nd}\\p{Mn}\\p{Mc}\\p{Pc}_$]*";
  const pushBinding = (
    localName: string,
    nonModule: boolean,
    importedName: string = localName,
    typeOnlyBinding: boolean = typeOnly,
  ): void => {
    if (!localName) return;
    const ref: TsHooImportRef = {
      localName,
      specifier,
      ...(nonModule ? { nonModule: true as const } : {}),
    };
    if (importedName !== localName) {
      Object.defineProperty(ref, "importedName", {
        value: importedName,
        enumerable: false,
        configurable: true,
        writable: false,
      });
    }
    if (typeOnlyBinding) {
      Object.defineProperty(ref, "typeOnly", {
        value: true,
        enumerable: false,
        configurable: true,
        writable: false,
      });
    }
    refs.push(ref);
  };
  let rest = clause.trim();
  if (!rest) return refs;
  if (rest.startsWith("*")) {
    const ns = new RegExp(`^\\*\\s+as\\s+(${ident})$`, "u").exec(rest);
    if (ns) pushBinding(ns[1]!, typeOnly, "*", typeOnly);
    return refs;
  }
  if (!rest.startsWith("{")) {
    const dm = new RegExp(`^(${ident})\\s*(?:,\\s*|$)`, "u").exec(rest);
    if (dm) {
      pushBinding(dm[1]!, typeOnly, "default", typeOnly);
      rest = rest.slice(dm[0].length).trim();
    }
  }
  if (rest.startsWith("*")) {
    const ns = new RegExp(`^\\*\\s+as\\s+(${ident})$`, "u").exec(rest);
    if (ns) pushBinding(ns[1]!, typeOnly, "*", typeOnly);
    return refs;
  }
  if (rest.startsWith("{") && rest.endsWith("}")) {
    const inner = rest.slice(1, -1);
    for (const rawItem of inner.split(",")) {
      const item = rawItem.trim();
      if (!item) continue;
      const itemTypeOnly = typeOnly || /^type\s+/.test(item);
      const cleaned = item.replace(/^type\s+/, "");
      const asMatch = new RegExp(`^(${ident}|default)\\s+as\\s+(${ident})$`, "u").exec(cleaned);
      if (asMatch) {
        const imported = asMatch[1]!;
        const local = asMatch[2]!;
        pushBinding(local, itemTypeOnly || imported !== "default", imported, itemTypeOnly);
        continue;
      }
      const simple = new RegExp(`^(${ident}|default)$`, "u").exec(cleaned);
      if (simple) {
        const imported = simple[1]!;
        if (imported === "default") {
          pushBinding("default", itemTypeOnly, "default", itemTypeOnly);
        } else {
          pushBinding(imported, true, imported, itemTypeOnly);
        }
      }
    }
  }
  return refs;
}

function parseTsImportStatementAt(
  docText: string,
  start: number,
  limit: number,
): { readonly end: number; readonly refs: ReadonlyArray<TsHooImportRef> } | null {
  if (!docText.startsWith("import", start)) return null;
  const afterKeyword = start + 6;
  if (afterKeyword < limit && isIdentChar(docText[afterKeyword]!)) return null;
  if (afterKeyword < limit && docText[afterKeyword] === "(") return null;
  let p = skipTsTrivia(docText, afterKeyword, limit);
  if (p >= limit) return null;
  // Side-effect import: import "./m.hoo";
  if (docText[p] === '"' || docText[p] === "'") {
    const afterQuote = skipTsQuoted(docText, p, limit);
    if (afterQuote === null) return null;
    let end = afterQuote;
    if (docText[end] === ";") end += 1;
    return { end, refs: [] };
  }
  let typeOnly = false;
  if (
    docText.startsWith("type", p) &&
    (p + 4 >= limit || !isIdentChar(docText[p + 4]!))
  ) {
    const afterType = skipTsTrivia(docText, p + 4, limit);
    const nextWordMatch = /^([A-Za-z_$][A-Za-z0-9_$]*)/.exec(docText.slice(afterType, limit));
    if (afterType < limit && !(nextWordMatch && nextWordMatch[1] === "from")) {
      typeOnly = true;
      p = afterType;
    }
  }
  const clauseStart = p;
  let braceDepth = 0;
  let fromPos = -1;
  let q = p;
  while (q < limit) {
    const ch = docText[q]!;
    if (ch === "/" && docText[q + 1] === "/") {
      q += 2;
      while (q < limit && docText[q] !== "\n" && docText[q] !== "\r") q += 1;
      continue;
    }
    if (ch === "/" && docText[q + 1] === "*") {
      q += 2;
      while (q < limit && !(docText[q] === "*" && docText[q + 1] === "/")) q += 1;
      q += 2;
      continue;
    }
    if (ch === '"' || ch === "'") {
      const after = skipTsQuoted(docText, q, limit);
      if (after === null) return null;
      q = after;
      continue;
    }
    if (ch === "{") { braceDepth += 1; q += 1; continue; }
    if (ch === "}") { braceDepth = Math.max(0, braceDepth - 1); q += 1; continue; }
    if (
      braceDepth === 0 &&
      docText.startsWith("from", q) &&
      (q === 0 || !isIdentChar(docText[q - 1]!)) &&
      (q + 4 >= limit || !isIdentChar(docText[q + 4]!))
    ) {
      fromPos = q;
      break;
    }
    if (braceDepth === 0 && ch === ";") return null;
    q += 1;
  }
  if (fromPos < 0) return null;
  const clause = docText.slice(clauseStart, fromPos).trim();
  let specPos = skipTsTrivia(docText, fromPos + 4, limit);
  if (docText[specPos] !== '"' && docText[specPos] !== "'") return null;
  const quote = docText[specPos]!;
  const closeQuote = skipTsQuoted(docText, specPos, limit);
  if (closeQuote === null) return null;
  const specifier = docText.slice(specPos + 1, closeQuote - 1);
  if (!specifier) return null;
  let end = closeQuote;
  if (docText[end] === ";") end += 1;
  return { end, refs: parseTsImportClause(clause, specifier, typeOnly) };
}

export function parseTsImports(docText: string): ParsedTsImport[] {
  const out: ParsedTsImport[] = [];
  let i = 0;
  const len = docText.length;
  while (i < len) {
    const ch = docText[i]!;
    if (ch === "/" && docText[i + 1] === "/") {
      i += 2;
      while (i < len && docText[i] !== "\n" && docText[i] !== "\r") i += 1;
      continue;
    }
    if (ch === "/" && docText[i + 1] === "*") {
      i += 2;
      while (i < len && !(docText[i] === "*" && docText[i + 1] === "/")) i += 1;
      i += 2;
      continue;
    }
    if (ch === '"' || ch === "'") {
      const after = skipTsQuoted(docText, i, len);
      i = after ?? len;
      continue;
    }
    if (ch === "`") {
      const inner = findClosingBacktick(docText, i + 1, false);
      i = inner.endOffset >= 0 ? inner.endOffset + 1 : len;
      continue;
    }
    if (
      ch === "i" &&
      (i === 0 || !isIdentChar(docText[i - 1]!)) &&
      docText.startsWith("import", i) &&
      (i + 6 >= len || !isIdentChar(docText[i + 6]!)) &&
      (i + 6 < len && (/\s/.test(docText[i + 6]!) || docText[i + 6] === "/" || docText[i + 6] === "("))
    ) {
      // Only treat import as a declaration when at line/statement start.
      let lineStart = i - 1;
      while (lineStart >= 0 && docText[lineStart] !== "\n" && docText[lineStart] !== "\r") lineStart -= 1;
      const prefix = docText.slice(lineStart + 1, i);
      if (/^\s*$/.test(prefix) || /^\s*[;{}]\s*$/.test(prefix)) {
        const res = parseTsImportStatementAt(docText, i, len);
        if (res) {
          out.push({ start: i, end: res.end, refs: res.refs });
          i = res.end;
          continue;
        }
      }
    }
    i += 1;
  }
  return out;
}

export function extractTsImports(docText: string): TsHooImportRef[] {
  const refs: TsHooImportRef[] = [];
  for (const parsed of parseTsImports(docText)) {
    refs.push(...parsed.refs);
  }
  return refs;
}
function skipJsTriviaBackward(text: string, from: number): number {
  let i = from;
  for (let iter = 0; iter < 64; iter++) {
    while (i >= 0 && /\s/.test(text[i]!)) i -= 1;
    if (i >= 1 && text[i] === "/" && text[i - 1] === "*") {
      const open = text.lastIndexOf("/*", i - 2);
      if (open >= 0) {
        i = open - 1;
        continue;
      }
    }
    break;
  }
  return i;
}

function matchHooCallee(
  docText: string,
  i: number,
  aliases?: ReadonlySet<string>,
  namespaces?: ReadonlySet<string>,
): { readonly kind: "hooInline" | "hoo"; readonly length: number } | null {
  let prev = skipJsTriviaBackward(docText, i - 1);
  if (prev >= 0 && docText[prev] === ".") return null;
  if (prev >= 0 && isIdentChar(docText[prev]!)) {
    if (prev + 1 >= i) return null;
    let start = prev;
    while (start > 0 && isIdentChar(docText[start - 1]!)) start -= 1;
    const prevWord = docText.slice(start, prev + 1);
    const expressionPrefixKeywords = new Set([
      "return", "throw", "yield", "await", "case", "else", "do", "typeof",
      "void", "delete", "in", "of", "instanceof", "new", "export", "default",
      "defer", "go",
    ]);
    if (!expressionPrefixKeywords.has(prevWord)) {
      // Automatic semicolon insertion / Go statement boundaries: a newline after an
      // expression-ending token starts a new statement rather than continuing it.
      if (!/[\n\r\u2028\u2029]/.test(docText.slice(prev + 1, i))) return null;
    }
  }
  if (
    docText.startsWith("hooInline", i) &&
    (i + 9 >= docText.length || !isIdentChar(docText[i + 9]!))
  ) {
    return { kind: "hooInline", length: 9 };
  }
  if (aliases) {
    for (const alias of aliases) {
      if (
        docText.startsWith(alias, i) &&
        (i + alias.length >= docText.length || !isIdentChar(docText[i + alias.length]!))
      ) {
        return { kind: "hoo", length: alias.length };
      }
    }
  }
  if (namespaces && namespaces.size > 0) {
    for (const ns of namespaces) {
      if (
        docText.startsWith(ns, i) &&
        (i + ns.length >= docText.length || !isIdentChar(docText[i + ns.length]!))
      ) {
        let p = skipWhitespace(docText, i + ns.length);
        if (docText[p] === "?" && docText[p + 1] === ".") {
          p = skipWhitespace(docText, p + 2);
        } else if (docText[p] === ".") {
          p = skipWhitespace(docText, p + 1);
        }
        if (docText[p] === "h" || (p < docText.length && docText.startsWith("hoo", p))) {
          if (
            docText.startsWith("hoo", p) &&
            (p + 3 >= docText.length || !isIdentChar(docText[p + 3]!))
          ) {
            return { kind: "hoo", length: p + 3 - i };
          }
        }
      }
    }
  }
  if (
    docText.startsWith("hoo", i) &&
    (i + 3 >= docText.length || !isIdentChar(docText[i + 3]!))
  ) {
    return { kind: "hoo", length: 3 };
  }
  return null;
}

function skipWhitespaceBackward(text: string, from: number): number {
  let i = from;
  while (i >= 0 && /\s/.test(text[i]!)) i -= 1;
  return i;
}

function isCalleeBoundaryBeforeOpen(text: string, openIdx: number): boolean {
  let p = skipJsTriviaBackward(text, openIdx - 1);
  if (p < 0) return true;
  const c = text[p]!;
  if (c === ".") return false;
  if (isIdentChar(c)) {
    let start = p;
    while (start > 0 && isIdentChar(text[start - 1]!)) start -= 1;
    const word = text.slice(start, p + 1);
    const prefixKeywords = new Set([
      "return", "throw", "yield", "await", "case", "else", "do", "typeof",
      "void", "delete", "in", "of", "instanceof", "new", "export", "default",
      "defer", "go",
    ]);
    return prefixKeywords.has(word);
  }
  return true;
}

function skipTsTypeArgumentsForCall(text: string, pos: number): number {
  if (text[pos] !== "<") return pos;
  let depth = 0;
  let p = pos;
  while (p < text.length) {
    const c = text[p]!;
    if (c === "/" && text[p + 1] === "/") {
      p += 2;
      while (p < text.length && text[p] !== "\n" && text[p] !== "\r") p += 1;
      continue;
    }
    if (c === "/" && text[p + 1] === "*") {
      p += 2;
      while (p < text.length && !(text[p] === "*" && text[p + 1] === "/")) p += 1;
      p += 2;
      continue;
    }
    if (c === '"' || c === "'") {
      const after = skipTsQuoted(text, p, text.length);
      if (after === null) return pos;
      p = after;
      continue;
    }
    if (c === "<") depth += 1;
    else if (c === ">") {
      if (p > pos && text[p - 1] === "=") { p += 1; continue; }
      depth -= 1;
      if (depth === 0) {
        const next = skipWhitespace(text, p + 1);
        if (
          text[next] === "(" ||
          text[next] === ")" ||
          text[next] === "!" ||
          text[next] === "<" ||
          (text[next] === "?" && text[next + 1] === ".")
        ) {
          return p + 1;
        }
        return pos;
      }
    }
    p += 1;
  }
  return pos;
}

function skipTsCalleeSuffixes(text: string, pos: number): number {
  let i = skipWhitespace(text, pos);
  for (let guard = 0; guard < 16; guard++) {
    if (text[i] === "<") {
      const after = skipTsTypeArgumentsForCall(text, i);
      if (after !== i) {
        i = skipWhitespace(text, after);
        continue;
      }
    }
    if (text[i] === "!") {
      i = skipWhitespace(text, i + 1);
      continue;
    }
    break;
  }
  return i;
}

function matchParenthesizedCalleeWrappers(
  text: string,
  calleeStart: number,
  calleeEnd: number,
): { readonly after: number } | null {
  let pos = skipWhitespace(text, calleeEnd);
  const afterAssertion = skipTsAssertionSuffixAt(text, pos);
  if (afterAssertion !== pos) pos = skipWhitespace(text, afterAssertion);
  let closeCount = 0;
  while (text[pos] === ")") {
    closeCount += 1;
    pos = skipWhitespace(text, pos + 1);
  }
  if (closeCount === 0) return null;
  const opens: number[] = [];
  let p = skipWhitespaceBackward(text, calleeStart - 1);
  while (p >= 0 && text[p] === "(") {
    opens.push(p);
    p = skipWhitespaceBackward(text, p - 1);
  }
  if (opens.length < closeCount) return null;
  const selectedOutermost = opens[closeCount - 1]!;
  if (!isCalleeBoundaryBeforeOpen(text, selectedOutermost)) return null;
  return { after: pos };
}

function skipTsAssertionSuffixAt(text: string, from: number): number {
  let pos = skipWhitespace(text, from);
  for (let guard = 0; guard < 16; guard++) {
    const asMatch = /^(as|satisfies)/.exec(text.slice(pos));
    if (asMatch && pos + asMatch[1]!.length < text.length && isIdentChar(text[pos + asMatch[1]!.length]!)) {
      break;
    }
    if (asMatch) {
      let p = pos + asMatch[1]!.length;
      let depthP = 0, depthB = 0, depthK = 0, depthA = 0;
      while (p < text.length) {
        const c = text[p]!;
        if (c === "/" && text[p + 1] === "/") {
          p += 2;
          while (p < text.length && text[p] !== "\n" && text[p] !== "\r") p += 1;
          continue;
        }
        if (c === "/" && text[p + 1] === "*") {
          p += 2;
          while (p < text.length && !(text[p] === "*" && text[p + 1] === "/")) p += 1;
          p += 2;
          continue;
        }
        if (c === '"' || c === "'" || c === "`") {
          const q = c;
          p += 1;
          while (p < text.length) {
            if (text[p] === "\\") { p += 2; continue; }
            if (text[p] === q) { p += 1; break; }
            p += 1;
          }
          continue;
        }
        if (depthP === 0 && depthB === 0 && depthK === 0 && depthA === 0) {
          if (c === "," || c === ")" || c === "]" || c === "}" || c === ";") break;
        }
        if (c === "(") depthP += 1;
        else if (c === ")") { if (depthP === 0) break; depthP -= 1; }
        else if (c === "{") depthB += 1;
        else if (c === "}") { if (depthB === 0) break; depthB -= 1; }
        else if (c === "[") depthK += 1;
        else if (c === "]") { if (depthK === 0) break; depthK -= 1; }
        else if (c === "<") depthA += 1;
        else if (c === ">") { if (depthA > 0) depthA -= 1; }
        p += 1;
      }
      pos = skipWhitespace(text, p);
      continue;
    }
    if (text[pos] === "!") {
      pos = skipWhitespace(text, pos + 1);
      continue;
    }
    break;
  }
  return pos;
}

function initializerGroupingDepth(docText: string, hooStart: number, pos: number): number {
  let eq = -1;
  const minStart = Math.max(0, hooStart - 2000);
  for (let k = hooStart - 1; k >= minStart; k--) {
    if (docText[k] !== "=") continue;
    const prev = k > 0 ? docText[k - 1]! : "";
    const next = docText[k + 1] ?? "";
    if (next === "=" || next === ">" || prev === "=" || prev === "!" || prev === "<" || prev === ">") continue;
    eq = k;
    break;
  }
  if (eq < 0) return 0;
  let depth = 0;
  let i = eq + 1;
  while (i < pos) {
    const ch = docText[i]!;
    if (ch === "/" && docText[i + 1] === "/") {
      i += 2;
      while (i < pos && docText[i] !== "\n" && docText[i] !== "\r" && docText[i] !== "\u2028" && docText[i] !== "\u2029") i += 1;
      continue;
    }
    if (ch === "/" && docText[i + 1] === "*") {
      i += 2;
      while (i < pos && !(docText[i] === "*" && docText[i + 1] === "/")) i += 1;
      i += 2;
      continue;
    }
    if (ch === '"' || ch === "'" || ch === "`") {
      const q = ch;
      i += 1;
      while (i < pos) {
        if (docText[i] === "\\") { i += 2; continue; }
        if (docText[i] === q) { i += 1; break; }
        i += 1;
      }
      continue;
    }
    if (ch === "(" || ch === "[" || ch === "{") depth += 1;
    else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1);
    i += 1;
  }
  return depth;
}

function isCompleteInitializerAfterCall(docText: string, pos: number, hooStart = -1): boolean {
  let p = pos;
  let sawNewline = false;
  while (p < docText.length) {
    const c = docText[p]!;
    if (c === " " || c === "\t") { p += 1; continue; }
    if (c === "\n" || c === "\r") { sawNewline = true; p += 1; continue; }
    if (c === "/" && docText[p + 1] === "/") {
      p += 2;
      while (p < docText.length && docText[p] !== "\n" && docText[p] !== "\r") p += 1;
      continue;
    }
    if (c === "/" && docText[p + 1] === "*") {
      p += 2;
      while (p < docText.length && !(docText[p] === "*" && docText[p + 1] === "/")) {
        if (docText[p] === "\n" || docText[p] === "\r") sawNewline = true;
        p += 1;
      }
      p += 2;
      continue;
    }
    break;
  }
  while (docText[p] === ")") {
    p += 1;
    while (p < docText.length && /\s/.test(docText[p]!)) {
      if (docText[p] === "\n" || docText[p] === "\r") sawNewline = true;
      p += 1;
    }
  }
  if (p >= docText.length) return true;
  const c = docText[p]!;
  if (c === ",") {
    if (hooStart >= 0 && initializerGroupingDepth(docText, hooStart, p) > 0) return false;
    return true;
  }
  if (c === ";" || c === "}") return true;
  if (sawNewline) {
    const continues =
      ".([+*/%&|^?:".includes(c) ||
      (c === "=" && docText[p + 1] !== "=" && docText[p + 1] !== ">") ||
      (c === "-" && docText[p + 1] === ">");
    if (!continues) return true;
  }
  return false;
}

function cookJsTemplateLiteral(raw: string): string {
  let out = "";
  let i = 0;
  while (i < raw.length) {
    const ch = raw[i]!;
    if (ch === "\r") {
      out += "\n";
      i += raw[i + 1] === "\n" ? 2 : 1;
      continue;
    }
    if (ch !== "\\") {
      out += ch;
      i += 1;
      continue;
    }
    if (i + 1 >= raw.length) {
      out += "\\";
      break;
    }
    const next = raw[i + 1]!;
    if (next === "\n") {
      i += 2;
      continue;
    }
    if (next === "\r") {
      i += raw[i + 2] === "\n" ? 3 : 2;
      continue;
    }
    switch (next) {
      case "n":
        out += "\n";
        i += 2;
        break;
      case "r":
        out += "\r";
        i += 2;
        break;
      case "t":
        out += "\t";
        i += 2;
        break;
      case "b":
        out += "\b";
        i += 2;
        break;
      case "f":
        out += "\f";
        i += 2;
        break;
      case "v":
        out += "\v";
        i += 2;
        break;
      case "0":
        out += "\0";
        i += 2;
        break;
      case "\\":
      case "`":
      case "$":
      case "'":
      case '"':
        out += next;
        i += 2;
        break;
      case "x": {
        const hex = raw.slice(i + 2, i + 4);
        if (/^[0-9A-Fa-f]{2}$/.test(hex)) {
          out += String.fromCharCode(Number.parseInt(hex, 16));
          i += 4;
        } else {
          out += next;
          i += 2;
        }
        break;
      }
      case "u": {
        if (raw[i + 2] === "{") {
          const closeBrace = raw.indexOf("}", i + 3);
          const hex = closeBrace > i + 3 ? raw.slice(i + 3, closeBrace) : "";
          if (/^[0-9A-Fa-f]+$/.test(hex)) {
            out += String.fromCodePoint(Number.parseInt(hex, 16));
            i = closeBrace + 1;
            break;
          }
        }
        const hex4 = raw.slice(i + 2, i + 6);
        if (/^[0-9A-Fa-f]{4}$/.test(hex4)) {
          out += String.fromCharCode(Number.parseInt(hex4, 16));
          i += 6;
        } else {
          out += next;
          i += 2;
        }
        break;
      }
      default:
        out += next;
        i += 2;
        break;
    }
  }
  return out;
}

function cookGoInterpretedString(raw: string): string {
  let out = "";
  let bytes: number[] = [];
  const decoder = new TextDecoder("utf-8", { fatal: false, ignoreBOM: true });
  const flushBytes = (): void => {
    if (bytes.length === 0) return;
    out += decoder.decode(new Uint8Array(bytes));
    bytes = [];
  };
  let i = 0;
  while (i < raw.length) {
    const ch = raw[i]!;
    if (ch !== "\\") {
      flushBytes();
      out += ch;
      i += 1;
      continue;
    }
    if (i + 1 >= raw.length) {
      flushBytes();
      out += "\\";
      break;
    }
    const next = raw[i + 1]!;
    const pushByte = (b: number): void => {
      bytes.push(b & 0xff);
    };
    switch (next) {
      case "n": pushByte(0x0a); i += 2; break;
      case "r": pushByte(0x0d); i += 2; break;
      case "t": pushByte(0x09); i += 2; break;
      case "a": pushByte(0x07); i += 2; break;
      case "b": pushByte(0x08); i += 2; break;
      case "f": pushByte(0x0c); i += 2; break;
      case "v": pushByte(0x0b); i += 2; break;
      case "\\": pushByte(0x5c); i += 2; break;
      case '"': pushByte(0x22); i += 2; break;
      case "'": pushByte(0x27); i += 2; break;
      case "x": {
        const hex = raw.slice(i + 2, i + 4);
        if (/^[0-9A-Fa-f]{2}$/.test(hex)) {
          pushByte(Number.parseInt(hex, 16));
          i += 4;
        } else {
          flushBytes();
          out += next;
          i += 2;
        }
        break;
      }
      case "u": {
        const hex4 = raw.slice(i + 2, i + 6);
        if (/^[0-9A-Fa-f]{4}$/.test(hex4)) {
          flushBytes();
          out += String.fromCharCode(Number.parseInt(hex4, 16));
          i += 6;
        } else {
          flushBytes();
          out += next;
          i += 2;
        }
        break;
      }
      case "U": {
        const hex8 = raw.slice(i + 2, i + 10);
        if (/^[0-9A-Fa-f]{8}$/.test(hex8)) {
          flushBytes();
          const cp = Number.parseInt(hex8, 16);
          if (cp <= 0x10ffff) {
            out += String.fromCodePoint(cp);
          } else {
            out += String.fromCharCode(cp & 0xffff);
          }
          i += 10;
        } else {
          flushBytes();
          out += next;
          i += 2;
        }
        break;
      }
      default:
        if (next >= "0" && next <= "7") {
          const oct = /^[0-7]{1,3}/.exec(raw.slice(i + 1));
          if (oct) {
            pushByte(Number.parseInt(oct[0], 8));
            i += 1 + oct[0].length;
            break;
          }
        }
        flushBytes();
        out += next;
        i += 2;
        break;
    }
  }
  flushBytes();
  return out;
}
const REGEX_PRECEDING_KEYWORDS = new Set([
  "return", "throw", "case", "typeof", "void", "delete", "in", "of", "yield", "await", "else", "do",
]);

const REGEX_CONTROL_KEYWORDS = new Set(["if", "while", "for", "with", "switch", "catch"]);

function regexFollowsControlCondition(docText: string, closeParenIdx: number): boolean {
  let depth = 0;
  let p = closeParenIdx;
  while (p >= 0) {
    const ch = docText[p]!;
    if (ch === '"' || ch === "'" || ch === "`") {
      const q = ch;
      let k = p - 1;
      while (k >= 0) {
        if (docText[k] === q) {
          let bs = 0;
          let t = k - 1;
          while (t >= 0 && docText[t] === "\\") { bs += 1; t -= 1; }
          if (bs % 2 === 0) break;
        }
        k -= 1;
      }
      p = k >= 0 ? k - 1 : -1;
      continue;
    }
    if (ch === ")") {
      depth += 1;
    } else if (ch === "(") {
      depth -= 1;
      if (depth === 0) {
        let q = p - 1;
        while (q >= 0 && /\s/.test(docText[q]!)) q -= 1;
        const end = q;
        while (q >= 0 && isIdentChar(docText[q]!)) q -= 1;
        const word = docText.slice(q + 1, end + 1);
        return REGEX_CONTROL_KEYWORDS.has(word);
      }
    }
    p -= 1;
  }
  return false;
}

export function canStartJsRegexLiteral(docText: string, slashIdx: number): boolean {
  const isInsideLineCommentAt = (pos: number): boolean => {
    const lineStart = docText.lastIndexOf("\n", pos) + 1;
    let quote: string | null = null;
    for (let t = lineStart; t < pos; t++) {
      const c = docText[t]!;
      if (quote !== null) {
        if (c === "\\") { t += 1; continue; }
        if (c === quote) quote = null;
        continue;
      }
      if (c === '"' || c === "'" || c === "`") { quote = c; continue; }
      if (c === "/" && docText[t + 1] === "/") return true;
    }
    return false;
  };
  let k = slashIdx - 1;
  while (k >= 0) {
    const c = docText[k];
    if (c === " " || c === "\t" || c === "\r" || c === "\n") {
      k -= 1;
      continue;
    }
    // Skip backward over a block comment ending at k
    if (c === "/" && k > 0 && docText[k - 1] === "*") {
      let p = k - 2;
      while (p >= 1 && !(docText[p] === "*" && docText[p - 1] === "/")) {
        p -= 1;
      }
      if (p >= 1) {
        k = p - 2;
        continue;
      }
      break;
    }
    if (isInsideLineCommentAt(k)) {
      const lineStart = docText.lastIndexOf("\n", k) + 1;
      k = lineStart - 1;
      continue;
    }
    break;
  }
  if (k < 0) return true;
  const prev = docText[k]!;
  if (prev === ")") {
    if (regexFollowsControlCondition(docText, k)) return true;
    return false;
  }
  if ("(,=:[!&|?{};+-*%<>^~".includes(prev)) {
    return true;
  }
  if (isIdentChar(prev)) {
    let start = k;
    while (start > 0 && isIdentChar(docText[start - 1]!)) {
      start -= 1;
    }
    const word = docText.slice(start, k + 1);
    return REGEX_PRECEDING_KEYWORDS.has(word);
  }
  return false;
}

export function skipJsRegexLiteral(docText: string, slashIdx: number): number {
  let i = slashIdx + 1;
  let inCharClass = false;
  while (i < docText.length) {
    const c = docText[i]!;
    if (c === "\n" || c === "\r") {
      return slashIdx + 1;
    }
    if (c === "\\") {
      i += 2;
      continue;
    }
    if (c === "[") {
      inCharClass = true;
      i += 1;
      continue;
    }
    if (c === "]" && inCharClass) {
      inCharClass = false;
      i += 1;
      continue;
    }
    if (c === "/" && !inCharClass) {
      i += 1;
      while (i < docText.length && /[A-Za-z]/.test(docText[i]!)) {
        i += 1;
      }
      return i;
    }
    i += 1;
  }
  return slashIdx + 1;
}

export function findTemplateExpressionRanges(
  text: string,
  contentStart: number,
  contentEnd: number,
): Array<[number, number]> {
  const ranges: Array<[number, number]> = [];
  let i = contentStart;
  while (i < contentEnd) {
    const ch = text[i]!;
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === "$" && text[i + 1] === "{") {
      const exprStart = i + 2;
      let j = exprStart;
      let depth = 1;
      while (j < contentEnd && depth > 0) {
        const c = text[j]!;
        if (c === "/" && text[j + 1] === "/") {
          j += 2;
          while (j < contentEnd && text[j] !== "\n" && text[j] !== "\r") j += 1;
          continue;
        }
        if (c === "/" && text[j + 1] === "*") {
          j += 2;
          while (j < contentEnd && !(text[j] === "*" && text[j + 1] === "/")) j += 1;
          j += 2;
          continue;
        }
        if (c === "\\") {
          j += 2;
          continue;
        }
        if (c === '"' || c === "'") {
          const q = c;
          j += 1;
          while (j < contentEnd && text[j] !== q) {
            if (text[j] === "\\") j += 2;
            else j += 1;
          }
          j += 1;
          continue;
        }
        if (c === "`") {
          const inner = findClosingBacktick(text, j + 1, false);
          j = inner.endOffset >= 0 ? inner.endOffset + 1 : contentEnd;
          continue;
        }
        if (c === "/" && canStartJsRegexLiteral(text, j)) {
          const after = skipJsRegexLiteral(text, j);
          if (after > j + 1) {
            j = after;
            continue;
          }
        }
        if (c === "{") depth += 1;
        else if (c === "}") {
          depth -= 1;
          if (depth === 0) {
            ranges.push([exprStart, j]);
            j += 1;
            break;
          }
        }
        j += 1;
      }
      i = j;
      continue;
    }
    i += 1;
  }
  return ranges;
}

function scanExpressionArgumentEnd(text: string, start: number, isGo: boolean): number {
  let i = start;
  let paren = 0;
  let brace = 0;
  let bracket = 0;
  while (i < text.length) {
    const ch = text[i]!;
    if (ch === "/" && text[i + 1] === "/") {
      i += 2;
      while (i < text.length && text[i] !== "\n" && text[i] !== "\r") i += 1;
      continue;
    }
    if (ch === "/" && text[i + 1] === "*") {
      i += 2;
      while (i < text.length && !(text[i] === "*" && text[i + 1] === "/")) i += 1;
      i += 2;
      continue;
    }
    if (ch === '"' || ch === "'") {
      const q = ch;
      i += 1;
      while (i < text.length && text[i] !== q) {
        if (text[i] === "\\") i += 2;
        else i += 1;
      }
      i += 1;
      continue;
    }
    if (ch === "`") {
      const inner = findClosingBacktick(text, i + 1, isGo);
      i = inner.endOffset >= 0 ? inner.endOffset + 1 : text.length;
      continue;
    }
    if (!isGo && ch === "/" && canStartJsRegexLiteral(text, i)) {
      const after = skipJsRegexLiteral(text, i);
      if (after > i + 1) {
        i = after;
        continue;
      }
    }
    if (ch === "(") paren += 1;
    else if (ch === ")") {
      if (paren === 0 && brace === 0 && bracket === 0) return i;
      paren -= 1;
    } else if (ch === "{") brace += 1;
    else if (ch === "}") {
      if (paren === 0 && brace === 0 && bracket === 0) return i;
      brace -= 1;
    } else if (ch === "[") bracket += 1;
    else if (ch === "]") bracket -= 1;
    else if (ch === "," && paren === 0 && brace === 0 && bracket === 0) return i;
    i += 1;
  }
  return i;
}

function findClosingQuotedString(text: string, quoteIdx: number): number {
  const q = text[quoteIdx]!;
  let i = quoteIdx + 1;
  while (i < text.length) {
    if (text[i] === "\\") {
      i += 2;
      continue;
    }
    if (text[i] === q) return i;
    i += 1;
  }
  return -1;
}

function findRegionMatchingDelimiter(
  text: string,
  openIdx: number,
  openCh: string,
  closeCh: string,
): number {
  let depth = 0;
  let i = openIdx;
  while (i < text.length) {
    const ch = text[i]!;
    if (ch === "/" && text[i + 1] === "/") {
      i += 2;
      while (i < text.length && text[i] !== "\n" && text[i] !== "\r") i += 1;
      continue;
    }
    if (ch === "/" && text[i + 1] === "*") {
      i += 2;
      while (i < text.length && !(text[i] === "*" && text[i + 1] === "/")) i += 1;
      i += 2;
      continue;
    }
    if (ch === '"' || ch === "'" || ch === "`") {
      const q = ch;
      i += 1;
      while (i < text.length) {
        if (text[i] === "\\") { i += 2; continue; }
        if (text[i] === q) { i += 1; break; }
        i += 1;
      }
      continue;
    }
    if (ch === openCh) depth += 1;
    else if (ch === closeCh) {
      depth -= 1;
      if (depth === 0) return i;
    }
    i += 1;
  }
  return -1;
}

function parseShadowParamNames(paramsText: string): string[] {
  const names: string[] = [];
  const parts: string[] = [];
  let cur = "";
  let p = 0, b = 0, k = 0;
  for (let i = 0; i < paramsText.length; i++) {
    const ch = paramsText[i]!;
    if (ch === '"' || ch === "'" || ch === "`") {
      const q = ch;
      cur += ch;
      i += 1;
      while (i < paramsText.length) {
        if (paramsText[i] === "\\") {
          cur += paramsText[i]! + (paramsText[i + 1] ?? "");
          i += 2;
          continue;
        }
        cur += paramsText[i]!;
        if (paramsText[i] === q) break;
        i += 1;
      }
      continue;
    }
    if (ch === "(") p += 1;
    else if (ch === ")") p = Math.max(0, p - 1);
    else if (ch === "{") b += 1;
    else if (ch === "}") b = Math.max(0, b - 1);
    else if (ch === "[") k += 1;
    else if (ch === "]") k = Math.max(0, k - 1);
    if (ch === "," && p === 0 && b === 0 && k === 0) {
      parts.push(cur);
      cur = "";
    } else {
      cur += ch;
    }
  }
  if (cur.trim()) parts.push(cur);
  for (const rawPart of parts) {
    let part = rawPart.trim().replace(/^\/\*[\s\S]*?\*\//, "").trim();
    part = part.replace(/^(?:(?:public|private|protected|readonly|override)\s+)*/, "");
    part = part.replace(/^\.\.\./, "").trim();
    if (!part) continue;
    if (part.startsWith("{") || part.startsWith("[")) {
      const open = part[0]!;
      const close = findRegionMatchingDelimiter(part, 0, open, open === "{" ? "}" : "]");
      if (close < 0) continue;
      const pat = part.slice(0, close + 1);
      for (const m of pat.matchAll(/[\p{L}\p{Nl}_$][\p{L}\p{Nl}\p{Nd}\p{Mn}\p{Mc}\p{Pc}_$]*/gu)) {
        if (!["const", "let", "var"].includes(m[0])) names.push(m[0]);
      }
      continue;
    }
    const m = /^[\p{L}\p{Nl}_$][\p{L}\p{Nl}\p{Nd}\p{Mn}\p{Mc}\p{Pc}_$]*/u.exec(part);
    if (m) names.push(m[0]);
  }
  return Array.from(new Set(names));
}

function findFunctionBodyCloseAt(docText: string, functionIdx: number): { readonly params: string[]; readonly end: number } | null {
  let p = skipWhitespace(docText, functionIdx + "function".length);
  if (docText[p] === "*") p = skipWhitespace(docText, p + 1);
  if (isIdentStartChar(docText[p] ?? "")) {
    p += 1;
    while (p < docText.length && isIdentChar(docText[p]!)) p += 1;
    p = skipWhitespace(docText, p);
  }
  if (docText[p] === "<") {
    const endAngle = findRegionMatchingDelimiter(docText, p, "<", ">");
    if (endAngle >= 0) p = skipWhitespace(docText, endAngle + 1);
  }
  if (docText[p] !== "(") return null;
  const closeParen = findRegionMatchingDelimiter(docText, p, "(", ")");
  if (closeParen < 0) return null;
  const params = parseShadowParamNames(docText.slice(p + 1, closeParen));
  let q = skipWhitespace(docText, closeParen + 1);
  if (docText[q] === ":") {
    q = skipWhitespace(docText, q + 1);
    while (q < docText.length) {
      const c = docText[q]!;
      if (c === "{") {
        // Return type object literal vs function body: an object type is skipped only when it is empty of statements.
        break;
      }
      if (c === ";") return null;
      if (c === "(" || c === "[" || c === "<") {
        const close = c === "(" ? ")" : c === "[" ? "]" : ">";
        const end = findRegionMatchingDelimiter(docText, q, c, close);
        q = end >= 0 ? skipWhitespace(docText, end + 1) : q + 1;
        continue;
      }
      if (c === "=>") {
        q += 2;
        continue;
      }
      q += 1;
    }
  }
  if (docText[q] !== "{") return null;
  const bodyClose = findRegionMatchingDelimiter(docText, q, "{", "}");
  if (bodyClose < 0) return null;
  return { params, end: bodyClose };
}

function isOwlRuntimeImportSpecifier(specifier: string): boolean {
  const clean = specifier.replace(/[?#].*$/, "");
  if (clean === "@owl-lang/owl" || clean === "owl-lang") return true;
  if (clean.startsWith("@owl-lang/owl/") || clean.startsWith("owl-lang/")) return true;
  return /(?:^|\/)src\/index\.(?:mts|mjs|ts|js)$/.test(clean);
}

export function extractHooRegions(
  docText: string,
  options?: ExtractRegionsOptions,
  inherited?: {
    readonly aliases?: ReadonlySet<string>;
    readonly namespaces?: ReadonlySet<string>;
  },
): HooRegion[] {
  const regions: HooRegion[] = [];
  const isGo = options?.language === "go";
  const hooCalleeAliases = new Set<string>(inherited?.aliases ?? []);
  const hooNamespaces = new Set<string>(inherited?.namespaces ?? []);
  if (!isGo) {
    for (const parsed of parseTsImports(docText)) {
      for (const ref of parsed.refs) {
        if (ref.typeOnly || !isOwlRuntimeImportSpecifier(ref.specifier)) continue;
        const importedName = ref.importedName ?? ref.localName;
        if (importedName === "hoo") {
          hooCalleeAliases.add(ref.localName);
        } else if (importedName === "*") {
          hooNamespaces.add(ref.localName);
        }
      }
    }
  }
  const shadowIntervals: Array<{ readonly start: number; readonly end: number; readonly names: ReadonlySet<string> }> = [];
  const isShadowedAt = (pos: number): boolean => {
    let identEnd = pos;
    while (identEnd < docText.length && isIdentChar(docText[identEnd]!)) identEnd += 1;
    const ident = docText.slice(pos, identEnd);
    if (!ident) return false;
    for (const interval of shadowIntervals) {
      if (pos >= interval.start && pos <= interval.end && interval.names.has(ident)) return true;
    }
    return false;
  };
  let i = 0;

  while (i < docText.length) {
    const ch = docText[i]!;

    // Line comment
    if (ch === "/" && docText[i + 1] === "/") {
      i += 2;
      while (i < docText.length && docText[i] !== "\n" && docText[i] !== "\r" && docText[i] !== "\u2028" && docText[i] !== "\u2029") i += 1;
      continue;
    }

    // Block comment
    if (ch === "/" && docText[i + 1] === "*") {
      i += 2;
      while (i < docText.length && !(docText[i] === "*" && docText[i + 1] === "/")) i += 1;
      i += 2;
      continue;
    }

    // JS/TS regex literal (e.g. /["]/ containing quote characters)
    if (!isGo && ch === "/" && canStartJsRegexLiteral(docText, i)) {
      const afterRegex = skipJsRegexLiteral(docText, i);
      if (afterRegex > i + 1) {
        i = afterRegex;
        continue;
      }
    }

    // Single/double quoted strings (and Go rune literals). An isolated apostrophe in JSX text has no closing quote on its line.
    if (ch === '"' || ch === "'") {
      const q = ch;
      let k = i + 1;
      let closed = false;
      while (k < docText.length) {
        if (docText[k] === "\\") {
          k += 2;
          continue;
        }
        if (docText[k] === q) {
          closed = true;
          k += 1;
          break;
        }
        if (!isGo && (docText[k] === "\n" || docText[k] === "\r")) break;
        k += 1;
      }
      if (closed) {
        i = k;
        continue;
      }
      if (!isGo && q === "'") {
        i += 1;
        continue;
      }
      i = k;
      continue;
    }

    // Unrelated template literal / Go raw string (scan JS interpolations for embedded hoo calls)
    if (ch === "`") {
      const { endOffset, hasInterpolation } = findClosingBacktick(docText, i + 1, isGo);
      if (endOffset >= 0 && !isGo && hasInterpolation) {
        for (const [exprStart, exprEnd] of findTemplateExpressionRanges(docText, i + 1, endOffset)) {
          const nested = extractHooRegions(docText.slice(exprStart, exprEnd), options, {
            aliases: hooCalleeAliases,
            namespaces: hooNamespaces,
          });
          for (const nr of nested) {
            regions.push({
              ...nr,
              startOffset: nr.startOffset + exprStart,
              endOffset: nr.endOffset + exprStart,
            });
          }
        }
      }
      i = endOffset >= 0 ? endOffset + 1 : docText.length;
      continue;
    }

    if (
      !isGo &&
      isIdentStartChar(ch) &&
      (i === 0 || !isIdentChar(docText[i - 1]!)) &&
      docText.startsWith("function", i) &&
      (i + 8 >= docText.length || !isIdentChar(docText[i + 8]!))
    ) {
      const fnInfo = findFunctionBodyCloseAt(docText, i);
      if (fnInfo && fnInfo.params.length > 0) {
        shadowIntervals.push({ start: i, end: fnInfo.end, names: new Set(fnInfo.params) });
      }
    }

    // Check for identifier `hooInline`, `hoo`, or an imported `hoo` alias
    if (
      ch === "h" ||
      (!isGo && (hooCalleeAliases.size > 0 || hooNamespaces.size > 0) && isIdentChar(ch))
    ) {
      const calleeMatch = isShadowedAt(i)
        ? null
        : matchHooCallee(docText, i, hooCalleeAliases, hooNamespaces);
      if (calleeMatch !== null) {
        const callee = calleeMatch.kind;
        const rawBacktick = isGo || callee === "hooInline";
        const bindingName = findPreviousBindingName(docText, i);
        const calleeEnd = i + calleeMatch.length;
        const afterCalleeSuffix = isGo
          ? calleeEnd
          : skipTsCalleeSuffixes(docText, calleeEnd);
        let j = skipWhitespace(docText, afterCalleeSuffix);
        {
          const wrapped = matchParenthesizedCalleeWrappers(docText, i, afterCalleeSuffix);
          if (wrapped) j = wrapped.after;
        }
        if (docText[j] === "?" && docText[j + 1] === ".") {
          j = skipWhitespace(docText, j + 2);
          if (!isGo) {
            const afterOptSuffix = skipTsCalleeSuffixes(docText, j);
            j = skipWhitespace(docText, afterOptSuffix);
          }
        }
        let isParenCall = false;
        let leadingParens = 0;
        let deps: HooDepRef[] = [];
        let hasUnparsedDeps = false;
        const isSourceStart = (idx: number): boolean =>
          docText[idx] === "`" ||
          (!isGo && (docText[idx] === '"' || docText[idx] === "'")) ||
          (isGo && callee === "hooInline" && docText[idx] === '"');
        const consumeCallClosers = (from: number): number => {
          let pos = skipWhitespace(docText, from);
          let remaining = leadingParens;
          let sawComma = false;
          for (let iter = 0; iter < 16; iter++) {
            if (!isGo) {
              const skippedSuffix = skipTsAssertionSuffixAt(docText, pos);
              if (skippedSuffix !== pos) {
                pos = skipWhitespace(docText, skippedSuffix);
                continue;
              }
            }
            pos = skipWhitespace(docText, pos);
            if (remaining > 0 && docText[pos] === ")") {
              remaining -= 1;
              pos = skipWhitespace(docText, pos + 1);
              continue;
            }
            if (!sawComma && docText[pos] === ",") {
              sawComma = true;
              pos = skipWhitespace(docText, pos + 1);
              continue;
            }
            break;
          }
          if (remaining > 0) return -1;
          if (docText[pos] !== ")") return -1;
          return pos + 1;
        };
        if (docText[j] === "(") {
          isParenCall = true;
          const afterOuterOpen = skipWhitespace(docText, j + 1);
          let tentative = afterOuterOpen;
          let extra = 0;
          while (docText[tentative] === "(") {
            extra += 1;
            tentative = skipWhitespace(docText, tentative + 1);
          }
          if (extra > 0 && isSourceStart(tentative)) {
            leadingParens = extra;
            j = tentative;
          } else {
            j = afterOuterOpen;
          }
          if (!isSourceStart(j) && docText[j] !== ")") {
            if (docText[j] === "{") {
              const braceStart = j;
              const braceSub = extractBraceSubstring(docText, braceStart);
              if (braceSub !== null) {
                const parsedDeps = parseDepsObject(braceSub);
                let afterBrace = skipWhitespace(docText, braceStart + braceSub.length);
                const afterAssert = skipTsAssertionSuffixAt(docText, afterBrace);
                if (afterAssert !== afterBrace) {
                  afterBrace = skipWhitespace(docText, afterAssert);
                }
                if (docText[afterBrace] === ",") {
                  if (parsedDeps !== null) {
                    deps = parsedDeps;
                  } else {
                    hasUnparsedDeps = true;
                  }
                  j = skipWhitespace(docText, afterBrace + 1);
                } else {
                  j = afterBrace;
                }
              } else {
                const argEnd = scanExpressionArgumentEnd(docText, j, isGo);
                if (docText[argEnd] === ",") {
                  hasUnparsedDeps = true;
                  j = skipWhitespace(docText, argEnd + 1);
                } else {
                  j = argEnd;
                }
              }
            } else {
              const argEnd = scanExpressionArgumentEnd(docText, j, isGo);
              if (docText[argEnd] === ",") {
                hasUnparsedDeps = true;
                j = skipWhitespace(docText, argEnd + 1);
              } else {
                j = argEnd;
              }
            }
          }
        }
        if (isParenCall && !isSourceStart(j)) {
          let tentative = j;
          let extra = 0;
          while (docText[tentative] === "(") {
            extra += 1;
            tentative = skipWhitespace(docText, tentative + 1);
          }
          if (extra > 0 && isSourceStart(tentative)) {
            leadingParens = extra;
            j = tentative;
          }
        }
        if (docText[j] === "`") {
          const startOffset = j + 1;
          const { endOffset, hasInterpolation } = findClosingBacktick(docText, startOffset, rawBacktick);
          if (endOffset >= 0 && !hasInterpolation) {
            const rawSlice = docText.slice(startOffset, endOffset);
            if (isParenCall) {
              const afterCall = consumeCallClosers(endOffset + 1);
              if (afterCall >= 0) {
                const effBinding =
                  bindingName !== undefined && isCompleteInitializerAfterCall(docText, afterCall, i)
                    ? bindingName
                    : undefined;
                regions.push({
                  startOffset,
                  endOffset,
                  code: rawSlice,
                  cookedCode: rawBacktick
                    ? (isGo ? rawSlice.replace(/\r/g, "") : rawSlice)
                    : cookJsTemplateLiteral(rawSlice),
                  callee,
                  ...(effBinding !== undefined ? { bindingName: effBinding } : {}),
                  deps,
                  ...(hasUnparsedDeps ? { hasUnparsedDeps: true } : {}),
                });
                i = afterCall;
                continue;
              }
            } else if (!isGo && callee === "hoo") {
              const effBinding =
                bindingName !== undefined && isCompleteInitializerAfterCall(docText, endOffset + 1, i)
                  ? bindingName
                  : undefined;
              regions.push({
                startOffset,
                endOffset,
                code: rawSlice,
                cookedCode: rawBacktick
                  ? (isGo ? rawSlice.replace(/\r/g, "") : rawSlice)
                  : rawSlice,
                callee,
                ...(effBinding !== undefined ? { bindingName: effBinding } : {}),
                deps,
                ...(hasUnparsedDeps ? { hasUnparsedDeps: true } : {}),
              });
              i = endOffset + 1;
              continue;
            }
          }
        } else if (isParenCall && ((!isGo && (docText[j] === '"' || docText[j] === "'")) || (isGo && callee === "hooInline" && docText[j] === '"'))) {
          const quoteIdx = j;
          const closeQuote = findClosingQuotedString(docText, quoteIdx);
          if (closeQuote >= 0) {
            const startOffset = quoteIdx + 1;
            const endOffset = closeQuote;
            const rawSlice = docText.slice(startOffset, endOffset);
            const afterCall = consumeCallClosers(closeQuote + 1);
            if (afterCall >= 0) {
              const effBinding =
                bindingName !== undefined && isCompleteInitializerAfterCall(docText, afterCall, i)
                  ? bindingName
                  : undefined;
              regions.push({
                startOffset,
                endOffset,
                code: rawSlice,
                cookedCode: isGo
                  ? cookGoInterpretedString(rawSlice)
                  : cookJsTemplateLiteral(rawSlice),
                callee,
                ...(effBinding !== undefined ? { bindingName: effBinding } : {}),
                deps,
                ...(hasUnparsedDeps ? { hasUnparsedDeps: true } : {}),
              });
              i = afterCall;
              continue;
            }
          }
        }
      }
    }

    i += 1;
  }

  if (regions.length > 1) {
    for (let k = 1; k < regions.length; k++) {
      if (regions[k - 1]!.startOffset > regions[k]!.startOffset) {
        regions.sort((a, b) => a.startOffset - b.startOffset);
        break;
      }
    }
  }
  return regions;
}
