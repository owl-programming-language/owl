export interface Span {
  readonly line: number;
  readonly col: number;
  readonly offset: number;
  readonly length: number;
}

export function formatSnippet(source: string, span?: Span): string {
  if (!span) {
    return "";
  }
  const lines = source.split(/\r?\n/);
  const lineIndex = span.line - 1;
  const lineText = lines[lineIndex];
  if (lineText === undefined) {
    return `at ${span.line}:${span.col}`;
  }
  const lineNum = String(span.line);
  const pad = " ".repeat(lineNum.length);
  const caretOffset = Math.max(0, span.col - 1);
  const caretLen = Math.max(1, Math.min(span.length, Math.max(1, lineText.length - caretOffset)));
  const carets = " ".repeat(caretOffset) + "^".repeat(caretLen);
  return [
    `  --> hoo:${span.line}:${span.col}`,
    `   ${pad} |`,
    `   ${lineNum} | ${lineText}`,
    `   ${pad} | ${carets}`,
  ].join("\n");
}

export class OwlError extends Error {
  readonly span: Span | undefined;
  readonly source: string | undefined;
  readonly phase: string;
  readonly rawMessage: string;

  constructor(phase: string, message: string, source?: string, span?: Span) {
    const snippet = source !== undefined ? formatSnippet(source, span) : "";
    const fullMessage = snippet
      ? `[Owl ${phase} Error] ${message}\n${snippet}`
      : `[Owl ${phase} Error] ${message}`;
    super(fullMessage);
    this.name = "OwlError";
    this.phase = phase;
    this.rawMessage = message;
    this.source = source;
    this.span = span;
  }
}
