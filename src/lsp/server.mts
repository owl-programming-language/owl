import {
  CompletionItemKind,
  createConnection,
  DiagnosticSeverity,
  DocumentHighlightKind,
  InsertTextFormat,
  Location,
  MarkupKind,
  ProposedFeatures,
  TextDocuments,
  TextDocumentSyncKind,
  type CompletionItem,
  type Diagnostic,
  type DocumentHighlight,
  type InitializeParams,
  type InitializeResult,
} from "vscode-languageserver/node";
import { TextDocument } from "vscode-languageserver-textdocument";
import {
  analyzeHoo,
  completeHoo,
  findHighlightsAtOffset,
  findHoverAtOffset,
  spanToRangeOffsets,
  type OwlAnalysisResult,
  type OwlCompletionItem,
} from "../analysis.mts";
import { extractHooRegions, type HooRegion } from "./regions.mts";

interface AnalyzedRegion {
  readonly region: HooRegion;
  readonly analysis: OwlAnalysisResult;
}

interface CachedDoc {
  readonly version: number;
  readonly regions: ReadonlyArray<AnalyzedRegion>;
}

const connection = createConnection(ProposedFeatures.all);
const documents = new TextDocuments(TextDocument);
const docCache = new Map<string, CachedDoc>();

function getOrAnalyzeDocument(doc: TextDocument): CachedDoc {
  const existing = docCache.get(doc.uri);
  if (existing && existing.version === doc.version) {
    return existing;
  }
  const rawRegions = extractHooRegions(doc.getText());
  const analyzed: AnalyzedRegion[] = rawRegions.map((region) => ({
    region,
    analysis: analyzeHoo(region.code),
  }));
  const entry: CachedDoc = { version: doc.version, regions: analyzed };
  docCache.set(doc.uri, entry);
  return entry;
}

function validateDocument(doc: TextDocument): void {
  const cached = getOrAnalyzeDocument(doc);
  const diagnostics: Diagnostic[] = [];

  for (const { region, analysis } of cached.regions) {
    for (const d of analysis.diagnostics) {
      let startOffset = region.startOffset;
      let endOffset = Math.min(region.endOffset, region.startOffset + 1);
      if (d.span) {
        const rel = spanToRangeOffsets(d.span);
        startOffset = Math.min(region.endOffset, region.startOffset + rel.start);
        endOffset = Math.min(region.endOffset, Math.max(startOffset + 1, region.startOffset + rel.end));
      }
      diagnostics.push({
        severity: DiagnosticSeverity.Error,
        range: {
          start: doc.positionAt(startOffset),
          end: doc.positionAt(endOffset),
        },
        message: d.message,
        source: `owl (${d.phase})`,
      });
    }
  }

  void connection.sendDiagnostics({ uri: doc.uri, diagnostics });
}

function findRegionAtOffset(
  regions: ReadonlyArray<AnalyzedRegion>,
  docOffset: number,
): AnalyzedRegion | null {
  for (const item of regions) {
    if (docOffset >= item.region.startOffset && docOffset <= item.region.endOffset) {
      return item;
    }
  }
  return null;
}

function mapCompletionKind(kind: OwlCompletionItem["kind"]): CompletionItemKind {
  switch (kind) {
    case "field":
      return CompletionItemKind.Field;
    case "enumVariant":
      return CompletionItemKind.EnumMember;
    case "var":
      return CompletionItemKind.Variable;
    case "fn":
      return CompletionItemKind.Function;
    case "type":
      return CompletionItemKind.Struct;
    case "enum":
      return CompletionItemKind.Enum;
    case "keyword":
    case "tactic":
      return CompletionItemKind.Keyword;
  }
}

connection.onInitialize((_params: InitializeParams): InitializeResult => ({
  capabilities: {
    textDocumentSync: TextDocumentSyncKind.Incremental,
    hoverProvider: true,
    definitionProvider: true,
    documentHighlightProvider: true,
    completionProvider: {
      triggerCharacters: ["."],
    },
  },
}));

documents.onDidOpen((event) => {
  validateDocument(event.document);
});

documents.onDidChangeContent((change) => {
  validateDocument(change.document);
});

documents.onDidClose((event) => {
  docCache.delete(event.document.uri);
  void connection.sendDiagnostics({ uri: event.document.uri, diagnostics: [] });
});

connection.onHover((params) => {
  const doc = documents.get(params.textDocument.uri);
  if (!doc) return null;

  const docOffset = doc.offsetAt(params.position);
  const cached = getOrAnalyzeDocument(doc);
  const found = findRegionAtOffset(cached.regions, docOffset);
  if (!found) return null;

  const innerOffset = docOffset - found.region.startOffset;
  const hover = findHoverAtOffset(found.analysis.hovers, innerOffset);
  if (!hover) return null;

  const rel = spanToRangeOffsets(hover.span);
  return {
    contents: {
      kind: MarkupKind.Markdown,
      value: hover.markdown,
    },
    range: {
      start: doc.positionAt(found.region.startOffset + rel.start),
      end: doc.positionAt(found.region.startOffset + rel.end),
    },
  };
});

connection.onDefinition((params) => {
  const doc = documents.get(params.textDocument.uri);
  if (!doc) return null;

  const docOffset = doc.offsetAt(params.position);
  const cached = getOrAnalyzeDocument(doc);
  const found = findRegionAtOffset(cached.regions, docOffset);
  if (!found) return null;

  const innerOffset = docOffset - found.region.startOffset;
  const hover = findHoverAtOffset(found.analysis.hovers, innerOffset);
  if (!hover?.defSpan) return null;

  const rel = spanToRangeOffsets(hover.defSpan);
  return Location.create(doc.uri, {
    start: doc.positionAt(found.region.startOffset + rel.start),
    end: doc.positionAt(found.region.startOffset + rel.end),
  });
});

connection.onDocumentHighlight((params): DocumentHighlight[] | null => {
  const doc = documents.get(params.textDocument.uri);
  if (!doc) return null;

  const docOffset = doc.offsetAt(params.position);
  const cached = getOrAnalyzeDocument(doc);
  const found = findRegionAtOffset(cached.regions, docOffset);
  if (!found) {
    // Fall through to tsgo outside hoo(...) blocks
    return null;
  }

  const innerOffset = docOffset - found.region.startOffset;
  const highlights = findHighlightsAtOffset(found.analysis.hovers, innerOffset);
  return highlights.map((item) => {
    const rel = spanToRangeOffsets(item.span);
    return {
      range: {
        start: doc.positionAt(found.region.startOffset + rel.start),
        end: doc.positionAt(found.region.startOffset + rel.end),
      },
      kind: item.kind === "write" ? DocumentHighlightKind.Write : DocumentHighlightKind.Read,
    };
  });
});

connection.onCompletion((params): CompletionItem[] => {
  const doc = documents.get(params.textDocument.uri);
  if (!doc) return [];

  const docOffset = doc.offsetAt(params.position);
  const regions = extractHooRegions(doc.getText());
  const region = regions.find(
    (r) => docOffset >= r.startOffset && docOffset <= r.endOffset,
  );
  if (!region) return [];

  const innerOffset = docOffset - region.startOffset;
  const items = completeHoo(region.code, innerOffset);
  return items.map((item) => ({
    label: item.label,
    kind: mapCompletionKind(item.kind),
    detail: item.detail,
    ...(item.insertText !== undefined ? { insertText: item.insertText } : {}),
    ...(item.isSnippet ? { insertTextFormat: InsertTextFormat.Snippet } : {}),
  }));
});

documents.listen(connection);
connection.listen();
