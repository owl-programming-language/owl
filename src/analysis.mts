import {
  checkProgram,
  type AnalysisCollector,
  type AnalysisDiagnostic,
  type CheckedProgram,
  type CheckOptions,
  type HoverRecord,
  type ImportedModuleInfo,
  type ScopeSymbolInfo,
} from "./check.mts";
import { OwlError, type Span } from "./errors.mts";
import {
  dummyInstantiateRecordFields,
  evalCore,
  prettyValue,
  type GlobalEnv,
  type Value,
} from "./nbe.mts";
import { parseProgram } from "./parser.mts";

export interface OwlAnalysisResult {
  readonly diagnostics: ReadonlyArray<AnalysisDiagnostic>;
  readonly hovers: ReadonlyArray<HoverRecord>;
  readonly globals: GlobalEnv;
  readonly moduleInfo: ImportedModuleInfo;
}

export interface OwlCompletionItem {
  readonly label: string;
  readonly kind: "field" | "enumVariant" | "var" | "fn" | "type" | "enum" | "law" | "keyword" | "tactic";
  readonly detail: string;
  readonly insertText?: string;
  readonly isSnippet?: boolean;
}

const COMPLETION_TOKEN = "__owl_complete__";

function createCollector(): AnalysisCollector {
  return {
    diagnostics: [],
    hovers: [],
    defSpans: new Map(),
    defUris: new Map(),
    recordFieldSpans: new Map(),
    fieldDefUris: new Map(),
    enumVariantSpans: new Map(),
    enumVariantDefUris: new Map(),
    completionToken: COMPLETION_TOKEN,
    completionHit: null,
    moduleCompletionHit: null,
    scopeAtCompletion: [],
  };
}

export function analyzeHoo(
  code: string,
  options?: CheckOptions,
  docUri?: string,
): OwlAnalysisResult {
  const collector = createCollector();
  const emptyChecked: CheckedProgram = {
    globals: new Map(),
    enumDefs: new Map(),
    declOrder: [],
    laws: [],
  };
  try {
    const decls = parseProgram(code);
    const mergedOptions: CheckOptions = {
      ...options,
      ...(docUri !== undefined && options?.moduleId === undefined ? { moduleId: docUri } : {}),
    };
    const checked = checkProgram(decls, code, collector, mergedOptions);
    const moduleInfo: ImportedModuleInfo = {
      checked,
      ...(docUri !== undefined ? { uri: docUri } : {}),
      defSpans: collector.defSpans,
      defUris: collector.defUris,
      recordFieldSpans: collector.recordFieldSpans,
      fieldDefUris: collector.fieldDefUris,
      enumVariantSpans: collector.enumVariantSpans,
      enumVariantDefUris: collector.enumVariantDefUris,
    };
    return {
      diagnostics: collector.diagnostics,
      hovers: collector.hovers,
      globals: checked.globals,
      moduleInfo,
    };
  } catch (err) {
    if (err instanceof OwlError) {
      return {
        diagnostics: [
          ...collector.diagnostics,
          { phase: err.phase, message: err.rawMessage, span: err.span },
        ],
        hovers: collector.hovers,
        globals: new Map(),
        moduleInfo: { checked: emptyChecked },
      };
    }
    throw err;
  }
}

export interface OwlDocumentHighlight {
  readonly span: Span;
  readonly kind: "write" | "read";
}

export function findHoverAtOffset(
  hovers: ReadonlyArray<HoverRecord>,
  innerOffset: number,
): HoverRecord | null {
  let best: HoverRecord | null = null;
  let bestLen = Infinity;
  for (const h of hovers) {
    const start = h.span.offset;
    const end = start + Math.max(1, h.span.length);
    if (innerOffset >= start && innerOffset <= end) {
      const len = end - start;
      if (len <= bestLen) {
        best = h;
        bestLen = len;
      }
    }
  }
  return best;
}

export function findHighlightsAtOffset(
  hovers: ReadonlyArray<HoverRecord>,
  innerOffset: number,
): OwlDocumentHighlight[] {
  const target = findHoverAtOffset(hovers, innerOffset);
  if (!target?.defSpan) {
    return [];
  }
  const targetUri = target.defUri ?? "";
  const bySpanKey = new Map<string, OwlDocumentHighlight>();
  for (const h of hovers) {
    if (!h.defSpan) continue;
    if ((h.defUri ?? "") !== targetUri) continue;
    if (h.defSpan.offset !== target.defSpan.offset || h.defSpan.length !== target.defSpan.length) {
      continue;
    }
    const isWrite =
      !h.defUri && h.span.offset === h.defSpan.offset && h.span.length === h.defSpan.length;
    const key = `${h.span.offset}:${h.span.length}`;
    const existing = bySpanKey.get(key);
    if (!existing || (isWrite && existing.kind !== "write")) {
      bySpanKey.set(key, {
        span: h.span,
        kind: isWrite ? "write" : "read",
      });
    }
  }
  return [...bySpanKey.values()].sort((a, b) => a.span.offset - b.span.offset);
}

const BUILTIN_COMPLETIONS: ReadonlyArray<OwlCompletionItem> = [
  { label: "Nat", kind: "type", detail: "Natural numbers (bigint >= 0n)" },
  { label: "Int", kind: "type", detail: "Signed integers (bigint)" },
  { label: "Bool", kind: "type", detail: "Boolean (true | false)" },
  { label: "String", kind: "type", detail: "UTF-8 String" },
  { label: "Unit", kind: "type", detail: "Unit type" },
  { label: "Type", kind: "type", detail: "Type universe (Sort 1)" },
  { label: "Prop", kind: "type", detail: "Proposition universe (Sort 0)" },
  { label: "refl", kind: "tactic", detail: "Reflexivity equality proof" },
  { label: "by linear", kind: "tactic", detail: "Linear arithmetic & Nat inequality prover" },
  { label: "absurd", kind: "tactic", detail: "Discharge unreachable branch from contradiction", insertText: "absurd($1)", isSnippet: true },
  { label: "sym", kind: "tactic", detail: "Symmetry of equality", insertText: "sym($1)", isSnippet: true },
  { label: "trans", kind: "tactic", detail: "Transitivity of equality", insertText: "trans($1, $2)", isSnippet: true },
  { label: "rewrite", kind: "tactic", detail: "Rewrite goal using equality proof", insertText: "rewrite $1 in $2", isSnippet: true },
  { label: "import", kind: "keyword", detail: "Import declarations from another .hoo module" },
  { label: "use", kind: "keyword", detail: "Bring injected module declarations into scope" },
  { label: "type", kind: "keyword", detail: "Define a type alias or record type" },
  { label: "enum", kind: "keyword", detail: "Define an algebraic enum / inductive type" },
  { label: "inductive", kind: "keyword", detail: "Define a recursive or parametric inductive type" },
  { label: "fn", kind: "keyword", detail: "Define a verified pure function" },
  { label: "law", kind: "keyword", detail: "Declare a mathematical law / invariant" },
  { label: "match", kind: "keyword", detail: "Exhaustive dependent pattern match" },
  { label: "let", kind: "keyword", detail: "Local binding" },
];

export function completeHoo(
  code: string,
  innerOffset: number,
  options?: CheckOptions,
): OwlCompletionItem[] {
  const before = code.slice(0, innerOffset);

  // 1. Dot completion: `target.` or `target.par`
  const dotMatch = /\.([a-zA-Z_][a-zA-Z0-9_]*)?$/.exec(before);
  if (dotMatch) {
    const dotIndex = before.length - dotMatch[0].length;
    const prefix = dotMatch[1] ?? "";
    const candidates = [
      code.slice(0, dotIndex) + `.${COMPLETION_TOKEN}` + code.slice(innerOffset),
      code.slice(0, dotIndex) + `.${COMPLETION_TOKEN};` + code.slice(innerOffset),
    ];

    for (const probed of candidates) {
      const collector = createCollector();
      try {
        const decls = parseProgram(probed);
        const checked = checkProgram(decls, probed, collector, options);
        if (collector.moduleCompletionHit) {
          const { mod } = collector.moduleCompletionHit;
          const modItems: OwlCompletionItem[] = [];
          for (const expName of mod.checked.declOrder) {
            if (!expName.startsWith(prefix)) continue;
            const entry = mod.checked.globals.get(expName);
            if (!entry) continue;
            const evalGlobals =
              entry.tag === "Fn" || entry.tag === "Law"
                ? (entry.moduleGlobals ?? mod.checked.globals)
                : mod.checked.globals;
            if (entry.tag === "TypeAlias") {
              modItems.push({ label: expName, kind: "type", detail: prettyValue(0, entry.value, []) });
            } else if (entry.tag === "Enum") {
              modItems.push({
                label: expName,
                kind: "enum",
                detail: `enum ${expName} { ${entry.variants.map((v) => v.name).join(", ")} }`,
              });
            } else if (entry.tag === "Fn") {
              const fnTy = evalCore([], evalGlobals, entry.fullType);
              modItems.push({ label: expName, kind: "fn", detail: prettyValue(0, fnTy, []) });
            } else if (entry.tag === "Law") {
              const lawTy = evalCore([], evalGlobals, entry.fullType);
              modItems.push({ label: expName, kind: "law", detail: prettyValue(0, lawTy, []) });
            }
          }
          return modItems;
        }
        if (collector.completionHit) {
          const { targetType, depth, names } = collector.completionHit;
          if (targetType.tag === "VRecordType") {
            return dummyInstantiateRecordFields(targetType, depth)
              .filter((f) => f.name.startsWith(prefix))
              .map((f) => ({
                label: f.name,
                kind: "field" as const,
                detail: prettyValue(depth, f.ty, names),
              }));
          }
          if (targetType.tag === "VEnumType") {
            const gEnum = checked.globals.get(targetType.enumName);
            const enumDef = gEnum?.tag === "Enum" ? gEnum : checked.enumDefs.get(targetType.enumName);
            if (enumDef) {
              const paramSlice = targetType.typeArgs.slice(0, enumDef.params.length);
              const typeEnv: Value[] =
                paramSlice.length === enumDef.params.length
                  ? [...paramSlice]
                  : enumDef.params.map((p, idx) =>
                      ({ tag: "VNeutral", ty: { tag: "VSort", level: 1 }, neu: { tag: "NVar", level: idx, debugName: p.name } }) as const,
                    );
              const envDepth = paramSlice.length === enumDef.params.length ? 0 : enumDef.params.length;
              const envNames = paramSlice.length === enumDef.params.length ? [] : enumDef.params.map((p) => p.name);
              return enumDef.variants
                .filter((v) => v.name.startsWith(prefix))
                .map((v) => {
                  const explicitFields = v.fields.filter((f) => !f.implicit);
                  const curEnv = [...typeEnv];
                  const curNames = [...envNames];
                  const renderedParts: string[] = [];
                  for (const f of v.fields) {
                    const ft = evalCore(curEnv, checked.globals, f.ty);
                    if (!f.implicit) {
                      renderedParts.push(`${f.name}: ${prettyValue(envDepth + curNames.length - envNames.length, ft, curNames)}`);
                    }
                    curEnv.push({ tag: "VNeutral", ty: ft, neu: { tag: "NVar", level: envDepth + curNames.length, debugName: f.name } });
                    curNames.push(f.name);
                  }
                  const detail =
                    explicitFields.length === 0
                      ? targetType.enumName
                      : `(${renderedParts.join(", ")}) -> ${targetType.enumName}`;
                  if (explicitFields.length === 0) {
                    return { label: v.name, kind: "enumVariant" as const, detail };
                  }
                  const snippetArgs = explicitFields.map((f, idx) => `\${${idx + 1}:${f.name}}`).join(", ");
                  return {
                    label: v.name,
                    kind: "enumVariant" as const,
                    detail,
                    insertText: `${v.name}(${snippetArgs})`,
                    isSnippet: true,
                  };
                });
            }
          }
        }
      } catch {
        // Try next probe candidate
      }
    }
    return [];
  }

  // 2. Scope / identifier completion
  const identMatch = /([a-zA-Z_][a-zA-Z0-9_]*)$/.exec(before);
  const prefix = identMatch ? identMatch[1]! : "";
  const replaceStart = innerOffset - prefix.length;

  let scopeSymbols: ScopeSymbolInfo[] = [];
  const probed = code.slice(0, replaceStart) + COMPLETION_TOKEN + code.slice(innerOffset);
  const collector = createCollector();
  try {
    const decls = parseProgram(probed);
    checkProgram(decls, probed, collector, options);
    scopeSymbols = collector.scopeAtCompletion;
  } catch {
    // Fallback: analyze original code for globals
    const res = analyzeHoo(code, options);
    for (const [name, g] of res.globals) {
      if (name.includes("::")) continue;
      if (g.tag === "Fn") {
        scopeSymbols.push({ name, detail: "fn", kind: "fn" });
      } else if (g.tag === "TypeAlias") {
        scopeSymbols.push({ name, detail: "type", kind: "type" });
      } else if (g.tag === "Enum") {
        scopeSymbols.push({ name, detail: "enum", kind: "enum" });
      } else if (g.tag === "Law") {
        scopeSymbols.push({ name, detail: "law", kind: "law" });
      }
    }
  }

  const items: OwlCompletionItem[] = [];
  const seen = new Set<string>();
  for (const sym of scopeSymbols) {
    if (sym.name.startsWith(prefix) && !seen.has(sym.name)) {
      seen.add(sym.name);
      items.push({
        label: sym.name,
        kind: sym.kind,
        detail: sym.detail,
      });
    }
  }
  for (const b of BUILTIN_COMPLETIONS) {
    if (b.label.startsWith(prefix) && !seen.has(b.label)) {
      seen.add(b.label);
      items.push(b);
    }
  }
  return items;
}

export function spanToRangeOffsets(span: Span): { readonly start: number; readonly end: number } {
  return { start: span.offset, end: span.offset + Math.max(1, span.length) };
}
