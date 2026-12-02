# Owl Language VS Code Extension

Provides syntax highlighting and an embedded Language Server (`owl-lsp`) for inline `hoo(\`...\`)` dependently-typed (`λC`) business-rule and proof blocks inside `.ts` and `.mts` files:

- Syntax highlighting via TextMate grammar injection
- Real-time `λC` & linear arithmetic proof diagnostics with concrete counterexamples
- Lean-style proof-state hovers (`Hypotheses` + `Goal`) and branch-refined variable types
- Dot-completions on records (`w.`) and algebraic enums (`OrderStatus.`)
- Go-to-definition inside `hoo(...)` blocks

## Syntax Highlighting Note

TextMate grammar injections (`injectTo`) require VS Code's TextMate tokenizer rather than the experimental Tree-sitter TypeScript tokenizer. This extension sets `"editor.experimental.preferTreeSitter.typescript": false` via `configurationDefaults` (and `.vscode/settings.json` in this workspace); if your User `settings.json` explicitly forces `"editor.experimental.preferTreeSitter.typescript": true`, switch it to `false` for global template-injection highlighting across other projects.
