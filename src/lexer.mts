import { OwlError, type Span } from "./errors.mts";

export type TokenKind =
  | "Ident"
  | "Number"
  | "String"
  | "Keyword"
  | "Arrow"
  | "FatArrow"
  | "TripleEq"
  | "EqEq"
  | "BangEq"
  | "Le"
  | "Lt"
  | "Ge"
  | "Gt"
  | "AndAnd"
  | "OrOr"
  | "Plus"
  | "Minus"
  | "Star"
  | "Slash"
  | "Percent"
  | "Bang"
  | "Eq"
  | "Colon"
  | "Semi"
  | "Comma"
  | "Dot"
  | "Spread"
  | "Pipe"
  | "At"
  | "Backslash"
  | "LParen"
  | "RParen"
  | "LBrace"
  | "RBrace"
  | "EOF";

export interface Token {
  readonly kind: TokenKind;
  readonly text: string;
  readonly explicitNat?: boolean;
  readonly span: Span;
}

const KEYWORDS = new Set([
  "type",
  "enum",
  "inductive",
  "mutual",
  "fn",
  "law",
  "import",
  "from",
  "use",
  "as",
  "let",
  "if",
  "else",
  "match",
  "case",
  "true",
  "false",
  "unit",
  "Type",
  "Prop",
  "Sort",
  "Nat",
  "Int",
  "Bool",
  "String",
  "Unit",
  "Eq",
  "refl",
  "linear",
  "by",
  "absurd",
  "sym",
  "trans",
  "rewrite",
  "injection",
]);

function isIdentStart(ch: string): boolean {
  return (ch >= "a" && ch <= "z") || (ch >= "A" && ch <= "Z") || ch === "_";
}

function isIdentContinue(ch: string): boolean {
  return isIdentStart(ch) || (ch >= "0" && ch <= "9");
}

function isDigit(ch: string): boolean {
  return ch >= "0" && ch <= "9";
}

export function tokenize(source: string): Token[] {
  const tokens: Token[] = [];
  let offset = 0;
  let line = 1;
  let col = 1;

  const advance = (count = 1): void => {
    for (let i = 0; i < count; i++) {
      const ch = source[offset];
      if (ch === "\n") {
        line += 1;
        col = 1;
      } else {
        col += 1;
      }
      offset += 1;
    }
  };

  const makeSpan = (startLine: number, startCol: number, startOffset: number, len: number): Span => ({
    line: startLine,
    col: startCol,
    offset: startOffset,
    length: len,
  });

  while (offset < source.length) {
    const ch = source[offset]!;

    // Whitespace
    if (ch === " " || ch === "\t" || ch === "\r" || ch === "\n") {
      advance();
      continue;
    }

    // Line comment
    if (ch === "/" && source[offset + 1] === "/") {
      advance(2);
      while (offset < source.length && source[offset] !== "\n") {
        advance();
      }
      continue;
    }

    // Block comment
    if (ch === "/" && source[offset + 1] === "*") {
      const startLine = line;
      const startCol = col;
      const startOffset = offset;
      advance(2);
      let closed = false;
      while (offset < source.length) {
        if (source[offset] === "*" && source[offset + 1] === "/") {
          advance(2);
          closed = true;
          break;
        }
        advance();
      }
      if (!closed) {
        throw new OwlError(
          "Lexer",
          "Unterminated block comment",
          source,
          makeSpan(startLine, startCol, startOffset, 2),
        );
      }
      continue;
    }

    const startLine = line;
    const startCol = col;
    const startOffset = offset;

    // String literal
    if (ch === '"' || ch === "'") {
      const quote = ch;
      advance();
      let value = "";
      let closed = false;
      while (offset < source.length) {
        const cur = source[offset]!;
        if (cur === quote) {
          advance();
          closed = true;
          break;
        }
        if (cur === "\\") {
          advance();
          const esc = source[offset];
          if (esc === undefined) {
            break;
          }
          switch (esc) {
            case "n":
              value += "\n";
              break;
            case "t":
              value += "\t";
              break;
            case "r":
              value += "\r";
              break;
            case "\\":
              value += "\\";
              break;
            case '"':
              value += '"';
              break;
            case "'":
              value += "'";
              break;
            default:
              value += esc;
              break;
          }
          advance();
          continue;
        }
        value += cur;
        advance();
      }
      if (!closed) {
        throw new OwlError(
          "Lexer",
          "Unterminated string literal",
          source,
          makeSpan(startLine, startCol, startOffset, offset - startOffset),
        );
      }
      tokens.push({
        kind: "String",
        text: value,
        span: makeSpan(startLine, startCol, startOffset, offset - startOffset),
      });
      continue;
    }

    // Number literal (e.g. 100 or 100n)
    if (isDigit(ch)) {
      let digits = "";
      while (offset < source.length && isDigit(source[offset]!)) {
        digits += source[offset]!;
        advance();
      }
      let explicitNat = false;
      if (source[offset] === "n") {
        explicitNat = true;
        advance();
      }
      tokens.push({
        kind: "Number",
        text: digits,
        explicitNat,
        span: makeSpan(startLine, startCol, startOffset, offset - startOffset),
      });
      continue;
    }

    // Identifier or keyword
    if (isIdentStart(ch)) {
      let text = "";
      while (offset < source.length && isIdentContinue(source[offset]!)) {
        text += source[offset]!;
        advance();
      }
      tokens.push({
        kind: KEYWORDS.has(text) ? "Keyword" : "Ident",
        text,
        span: makeSpan(startLine, startCol, startOffset, offset - startOffset),
      });
      continue;
    }

    // Multi-char operators
    const two = source.slice(offset, offset + 2);
    const three = source.slice(offset, offset + 3);
    if (three === "===") {
      advance(3);
      tokens.push({ kind: "TripleEq", text: "===", span: makeSpan(startLine, startCol, startOffset, 3) });
      continue;
    }
    if (three === "...") {
      advance(3);
      tokens.push({ kind: "Spread", text: "...", span: makeSpan(startLine, startCol, startOffset, 3) });
      continue;
    }

    const twoCharMap: Record<string, TokenKind> = {
      "->": "Arrow",
      "=>": "FatArrow",
      "==": "EqEq",
      "!=": "BangEq",
      "<=": "Le",
      ">=": "Ge",
      "&&": "AndAnd",
      "||": "OrOr",
    };
    const twoKind = twoCharMap[two];
    if (twoKind !== undefined) {
      advance(2);
      tokens.push({ kind: twoKind, text: two, span: makeSpan(startLine, startCol, startOffset, 2) });
      continue;
    }

    const oneCharMap: Record<string, TokenKind> = {
      "<": "Lt",
      ">": "Gt",
      "+": "Plus",
      "-": "Minus",
      "*": "Star",
      "/": "Slash",
      "%": "Percent",
      "!": "Bang",
      "=": "Eq",
      ":": "Colon",
      ";": "Semi",
      ",": "Comma",
      ".": "Dot",
      "|": "Pipe",
      "@": "At",
      "\\": "Backslash",
      "(": "LParen",
      ")": "RParen",
      "{": "LBrace",
      "}": "RBrace",
    };
    const oneKind = oneCharMap[ch];
    if (oneKind !== undefined) {
      advance(1);
      tokens.push({ kind: oneKind, text: ch, span: makeSpan(startLine, startCol, startOffset, 1) });
      continue;
    }

    throw new OwlError(
      "Lexer",
      `Unexpected character '${ch}'`,
      source,
      makeSpan(startLine, startCol, startOffset, 1),
    );
  }

  tokens.push({
    kind: "EOF",
    text: "",
    span: makeSpan(line, col, offset, 1),
  });
  return tokens;
}
