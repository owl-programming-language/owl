import path from "node:path";
import {
  languages,
  window,
  type Disposable,
  type ExtensionContext,
} from "vscode";
import {
  DocumentHighlightRequest,
  LanguageClient,
  TransportKind,
  type LanguageClientOptions,
  type ServerOptions,
} from "vscode-languageclient/node";

let client: LanguageClient | undefined;
let highlightDisposable: Disposable | undefined;

const DOCUMENT_SELECTOR: Array<{ readonly scheme: string; readonly language: string }> = [
  { scheme: "file", language: "hoo" },
  { scheme: "untitled", language: "hoo" },
  { scheme: "file", language: "typescript" },
  { scheme: "file", language: "typescriptreact" },
  { scheme: "untitled", language: "typescript" },
  { scheme: "untitled", language: "typescriptreact" },
  { scheme: "file", language: "go" },
  { scheme: "untitled", language: "go" },
];

export function activate(context: ExtensionContext): void {
  const serverModule = context.asAbsolutePath(path.join("dist", "server.cjs"));

  const serverOptions: ServerOptions = {
    run: { module: serverModule, transport: TransportKind.ipc },
    debug: {
      module: serverModule,
      transport: TransportKind.ipc,
      options: { execArgv: ["--nolazy", "--inspect=6009"] },
    },
  };

  const clientOptions: LanguageClientOptions = {
    documentSelector: DOCUMENT_SELECTOR,
    middleware: {
      // Managed explicitly below so owl-lsp keeps priority over tsgo on selection changes
      provideDocumentHighlights: () => undefined,
    },
  };

  const activeClient = new LanguageClient(
    "owlLanguageServer",
    "Owl Language Server",
    serverOptions,
    clientOptions,
  );
  client = activeClient;

  let clientReady = false;
  let lastRefreshMs = 0;

  const registerPriorityHighlight = (force = false): void => {
    const now = Date.now();
    if (!force && now - lastRefreshMs < 1000) {
      return;
    }
    lastRefreshMs = now;
    highlightDisposable?.dispose();
    highlightDisposable = languages.registerDocumentHighlightProvider(DOCUMENT_SELECTOR, {
      async provideDocumentHighlights(document, position, token) {
        if (!clientReady) {
          return undefined;
        }
        try {
          const result = await activeClient.sendRequest(
            DocumentHighlightRequest.type,
            activeClient.code2ProtocolConverter.asTextDocumentPositionParams(document, position),
            token,
          );
          if (token.isCancellationRequested || !result) {
            return undefined;
          }
          return await activeClient.protocol2CodeConverter.asDocumentHighlights(result, token);
        } catch {
          return undefined;
        }
      },
    });
  };

  registerPriorityHighlight(true);

  context.subscriptions.push(
    {
      dispose: () => {
        highlightDisposable?.dispose();
        highlightDisposable = undefined;
      },
    },
    window.onDidChangeActiveTextEditor(() => {
      registerPriorityHighlight(true);
    }),
    window.onDidChangeTextEditorSelection(() => {
      registerPriorityHighlight(false);
    }),
  );

  void activeClient.start().then(() => {
    clientReady = true;
    registerPriorityHighlight(true);
  });
}

export function deactivate(): Promise<void> | undefined {
  highlightDisposable?.dispose();
  highlightDisposable = undefined;
  if (!client) {
    return undefined;
  }
  return client.stop();
}
