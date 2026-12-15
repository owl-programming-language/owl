import fs from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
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
import type { CheckOptions, ImportedModuleInfo } from "../check.mts";
import { generateHooDts } from "../dts_gen.mts";
import { OwlError, type Span } from "../errors.mts";
import {
  compileGoInlineFileToGo,
  compileHooFileToGo,
  shouldAutoSyncHooGo,
} from "../go_gen.mts";
import { loadHooModule } from "../module.mts";
import { extractHooRegions, extractTsImports, type HooRegion } from "./regions.mts";

interface AnalyzedRegion {
  readonly region: HooRegion;
  readonly analysis: OwlAnalysisResult;
  readonly checkOptions?: CheckOptions;
}

interface CachedDoc {
  readonly version: number;
  readonly regions: ReadonlyArray<AnalyzedRegion>;
}

const connection = createConnection(ProposedFeatures.all);
const documents = new TextDocuments(TextDocument);
const docCache = new Map<string, CachedDoc>();

function isHooDoc(doc: TextDocument): boolean {
  return doc.languageId === "hoo" || doc.uri.endsWith(".hoo");
}

function isGoDoc(doc: TextDocument): boolean {
  return doc.languageId === "go" || doc.uri.endsWith(".go");
}

function isGeneratedGoDoc(doc: TextDocument): boolean {
  const base = doc.uri.slice(doc.uri.lastIndexOf("/") + 1);
  return (
    /_(?:inline_)?hoo(?:_[A-Za-z0-9_]+)*\.gen(?:_[A-Za-z0-9_]+)*\.go$/.test(base) ||
    /^hoo_inline(?:_[A-Za-z0-9_]+)?\.gen(?:_test)?\.go$/.test(base)
  );
}

function getDocTextForUri(uri: string): string | null {
  const openDoc = documents.get(uri);
  if (openDoc) {
    return openDoc.getText();
  }
  if (uri.startsWith("file://")) {
    try {
      return fs.readFileSync(fileURLToPath(uri), "utf8");
    } catch {
      return null;
    }
  }
  return null;
}

function findOpenDocByFsPath(absPath: string): TextDocument | undefined {
  const targetUri = pathToFileURL(path.resolve(absPath)).href;
  return documents.get(targetUri);
}

function buildSourceOverrides(): Map<string, string> {
  const overrides = new Map<string, string>();
  for (const d of documents.all()) {
    if (d.uri.startsWith("file://") && (d.uri.endsWith(".hoo") || d.uri.endsWith(".go"))) {
      overrides.set(path.resolve(fileURLToPath(d.uri)), d.getText());
    }
  }
  return overrides;
}

function shiftSpan(span: Span, delta: number): Span {
  if (delta === 0) return span;
  return { ...span, offset: span.offset + delta };
}

function shiftModuleSpans(info: ImportedModuleInfo, docUri: string, startOffset: number): ImportedModuleInfo {
  const defSpans = new Map<string, Span>();
  const defUris = new Map<string, string>();
  if (info.defSpans) {
    for (const [k, s] of info.defSpans) {
      const existingUri = info.defUris?.get(k);
      if (existingUri && existingUri !== docUri) {
        defSpans.set(k, s);
        defUris.set(k, existingUri);
      } else {
        defSpans.set(k, shiftSpan(s, startOffset));
        defUris.set(k, docUri);
      }
    }
  }
  const recordFieldSpans = new Map<string, Map<string, Span>>();
  const fieldDefUris = new Map<string, Map<string, string>>();
  if (info.recordFieldSpans) {
    for (const [sig, m] of info.recordFieldSpans) {
      const shifted = new Map<string, Span>();
      const uris = new Map<string, string>();
      for (const [f, s] of m) {
        const existingUri = info.fieldDefUris?.get(sig)?.get(f);
        if (existingUri && existingUri !== docUri) {
          shifted.set(f, s);
          uris.set(f, existingUri);
        } else {
          shifted.set(f, shiftSpan(s, startOffset));
          uris.set(f, docUri);
        }
      }
      recordFieldSpans.set(sig, shifted);
      fieldDefUris.set(sig, uris);
    }
  }
  const enumVariantSpans = new Map<string, Map<string, Span>>();
  const enumVariantDefUris = new Map<string, Map<string, string>>();
  if (info.enumVariantSpans) {
    for (const [eName, m] of info.enumVariantSpans) {
      const shifted = new Map<string, Span>();
      const uris = new Map<string, string>();
      for (const [v, s] of m) {
        const existingUri = info.enumVariantDefUris?.get(eName)?.get(v);
        if (existingUri && existingUri !== docUri) {
          shifted.set(v, s);
          uris.set(v, existingUri);
        } else {
          shifted.set(v, shiftSpan(s, startOffset));
          uris.set(v, docUri);
        }
      }
      enumVariantSpans.set(eName, shifted);
      enumVariantDefUris.set(eName, uris);
    }
  }
  return {
    checked: info.checked,
    uri: docUri,
    defSpans,
    defUris,
    recordFieldSpans,
    fieldDefUris,
    enumVariantSpans,
    enumVariantDefUris,
  };
}

function analyzeHooFile(
  absPath: string,
  stack: ReadonlyArray<string> = [],
): ImportedModuleInfo {
  const resolved = path.resolve(absPath);
  if (stack.includes(resolved)) {
    const cycle = [...stack, resolved].map((p) => path.basename(p)).join(" -> ");
    throw new OwlError("Module", `Circular Owl import detected: ${cycle}`);
  }
  const targetUri = pathToFileURL(resolved).href;
  const openDoc = findOpenDocByFsPath(resolved);
  const source = openDoc ? openDoc.getText() : fs.readFileSync(resolved, "utf8");
  const nextStack = [...stack, resolved];
  const res = analyzeHoo(
    source,
    {
      importResolver: (spec, span) => {
        const childPath = path.resolve(path.dirname(resolved), spec);
        try {
          return analyzeHooFile(childPath, nextStack);
        } catch (err) {
          if (err instanceof OwlError) throw err;
          const msg = err instanceof Error ? err.message : String(err);
          throw new OwlError("Module", `Failed to import '${spec}': ${msg}`, source, span);
        }
      },
    },
    targetUri,
  );
  return {
    ...res.moduleInfo,
    uri: targetUri,
  };
}

function buildCheckOptionsForRegion(
  doc: TextDocument,
  region: HooRegion,
  priorModules: ReadonlyMap<string, ImportedModuleInfo>,
): CheckOptions {
  const docDir = doc.uri.startsWith("file://")
    ? path.dirname(fileURLToPath(doc.uri))
    : process.cwd();
  const baseStack =
    doc.uri.startsWith("file://") && isHooDoc(doc)
      ? [path.resolve(fileURLToPath(doc.uri))]
      : [];

  const modules = new Map<string, ImportedModuleInfo>();
  if (region.deps.length > 0) {
    const tsImports = new Map<string, string>();
    for (const imp of extractTsImports(doc.getText())) {
      tsImports.set(imp.localName, imp.specifier);
    }
    for (const dep of region.deps) {
      const localMod = priorModules.get(dep.sourceIdent);
      if (localMod) {
        modules.set(dep.alias, localMod);
        continue;
      }
      const spec = tsImports.get(dep.sourceIdent);
      if (spec && spec.endsWith(".hoo")) {
        try {
          const targetPath = path.resolve(docDir, spec);
          modules.set(dep.alias, analyzeHooFile(targetPath, baseStack));
        } catch {
          // Leave missing so checker reports clear module diagnostic
        }
      }
    }
  }

  return {
    ...(modules.size > 0 ? { modules } : {}),
    importResolver: (spec, span) => {
      const childPath = path.resolve(docDir, spec);
      try {
        return analyzeHooFile(childPath, baseStack);
      } catch (err) {
        if (err instanceof OwlError) throw err;
        const msg = err instanceof Error ? err.message : String(err);
        throw new OwlError("Module", `Failed to import '${spec}': ${msg}`, region.cookedCode ?? region.code, span);
      }
    },
  };
}

function extractRegionsForDoc(doc: TextDocument): HooRegion[] {
  const text = doc.getText();
  if (isHooDoc(doc)) {
    return [{ startOffset: 0, endOffset: text.length, code: text, deps: [] }];
  }
  if (isGoDoc(doc)) {
    if (isGeneratedGoDoc(doc)) {
      return [];
    }
    return extractHooRegions(text, { language: "go" });
  }
  return extractHooRegions(text, { language: "ts" });
}

function getOrAnalyzeDocument(doc: TextDocument): CachedDoc {
  const existing = docCache.get(doc.uri);
  if (existing && existing.version === doc.version) {
    return existing;
  }
  const rawRegions = extractRegionsForDoc(doc);
  const localModules = new Map<string, ImportedModuleInfo>();
  const analyzed: AnalyzedRegion[] = rawRegions.map((region) => {
    const checkOptions = buildCheckOptionsForRegion(doc, region, localModules);
    const analysis = analyzeHoo(region.cookedCode ?? region.code, checkOptions, doc.uri);
    if (region.bindingName) {
      localModules.set(
        region.bindingName,
        shiftModuleSpans(analysis.moduleInfo, doc.uri, region.startOffset),
      );
    }
    return { region, analysis, checkOptions };
  });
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
    case "law":
      return CompletionItemKind.Property;
  }
}

function revalidateOpenDependents(): void {
  for (const openDoc of documents.all()) {
    docCache.delete(openDoc.uri);
    validateDocument(openDoc);
  }
}

function writeFileIfChanged(targetPath: string, content: string): void {
  const prev = fs.existsSync(targetPath) ? fs.readFileSync(targetPath, "utf8") : null;
  if (prev !== content) {
    fs.writeFileSync(targetPath, content, "utf8");
  }
}

function syncGeneratedOnSave(doc: TextDocument): void {
  if (!doc.uri.startsWith("file://")) {
    return;
  }
  const cached = getOrAnalyzeDocument(doc);
  if (cached.regions.some((r) => r.analysis.diagnostics.length > 0)) {
    return;
  }

  try {
    const sourceOverrides = buildSourceOverrides();
    if (isHooDoc(doc)) {
      const hooPath = path.resolve(fileURLToPath(doc.uri));
      const meta = loadHooModule(hooPath, { sourceOverrides });
      const dts = generateHooDts(meta, hooPath);
      const dtsPath = path.join(
        path.dirname(hooPath),
        `${path.basename(hooPath, ".hoo")}.d.hoo.ts`,
      );
      writeFileIfChanged(dtsPath, dts);

      if (shouldAutoSyncHooGo(hooPath, doc.getText())) {
        const goRes = compileHooFileToGo(hooPath, { sourceOverrides });
        writeFileIfChanged(goRes.outPath, goRes.goCode);
      }
      return;
    }

    if (isGoDoc(doc) && !isGeneratedGoDoc(doc) && cached.regions.length > 0) {
      const goPath = path.resolve(fileURLToPath(doc.uri));
      const goRes = compileGoInlineFileToGo(goPath, { sourceOverrides });
      writeFileIfChanged(goRes.outPath, goRes.goCode);
      if (goRes.needsInlineStub && goRes.inlineStubPath && goRes.inlineStubCode) {
        writeFileIfChanged(goRes.inlineStubPath, goRes.inlineStubCode);
      }
    }
  } catch {
    // Non-fatal: diagnostics already surfaced in editor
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
  if (isHooDoc(change.document)) {
    revalidateOpenDependents();
  } else {
    validateDocument(change.document);
  }
});

documents.onDidSave((event) => {
  syncGeneratedOnSave(event.document);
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
  if (hover.defUri) {
    const targetText = getDocTextForUri(hover.defUri);
    if (targetText === null) return null;
    const targetDoc = TextDocument.create(hover.defUri, "hoo", 0, targetText);
    return Location.create(hover.defUri, {
      start: targetDoc.positionAt(rel.start),
      end: targetDoc.positionAt(rel.end),
    });
  }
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
  const regions = extractRegionsForDoc(doc);
  const idx = regions.findIndex(
    (r) => docOffset >= r.startOffset && docOffset <= r.endOffset,
  );
  if (idx < 0) return [];
  const region = regions[idx]!;

  const localModules = new Map<string, ImportedModuleInfo>();
  for (let i = 0; i < idx; i++) {
    const prev = regions[i]!;
    if (prev.bindingName) {
      const prevOpts = buildCheckOptionsForRegion(doc, prev, localModules);
      const prevRes = analyzeHoo(prev.code, prevOpts, doc.uri);
      localModules.set(
        prev.bindingName,
        shiftModuleSpans(prevRes.moduleInfo, doc.uri, prev.startOffset),
      );
    }
  }
  const checkOptions = buildCheckOptionsForRegion(doc, region, localModules);
  const innerOffset = docOffset - region.startOffset;
  const items = completeHoo(region.cookedCode ?? region.code, innerOffset, checkOptions);
  return items.map((item) => ({
    label: item.label,
    kind: mapCompletionKind(item.kind),
    detail: item.detail,
    ...(item.kind !== "keyword"
      ? {
          documentation: {
            kind: MarkupKind.Markdown,
            value: `\`\`\`hoo\n${item.label}: ${item.detail}\n\`\`\``,
          },
        }
      : {}),
    ...(item.insertText !== undefined ? { insertText: item.insertText } : {}),
    ...(item.isSnippet ? { insertTextFormat: InsertTextFormat.Snippet } : {}),
  }));
});

documents.listen(connection);
connection.listen();
