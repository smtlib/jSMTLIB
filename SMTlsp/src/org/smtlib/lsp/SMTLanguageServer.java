package org.smtlib.lsp;

import org.eclipse.lsp4j.*;
import org.eclipse.lsp4j.services.*;

import java.util.List;
import java.util.concurrent.CompletableFuture;

/**
 * Top-level LSP server for SMT-LIB 2 files.
 *
 * Capabilities:
 * <ul>
 *   <li>textDocumentSync: Full — client sends the entire document on every change</li>
 *   <li>documentSymbol: declarations visible in the Outline panel</li>
 *   <li>workspaceSymbol: cross-file declaration search</li>
 *   <li>hover: prints the SMT-LIB command under the cursor</li>
 * </ul>
 */
public class SMTLanguageServer implements LanguageServer, LanguageClientAware {

    private final ServerConfiguration    configuration;
    private final SMTTextDocumentService textDocumentService;
    private final SMTWorkspaceService    workspaceService;
    private volatile LanguageClient client;

    private int exitCode = 1;

    public SMTLanguageServer(ServerConfiguration configuration) {
        this.configuration = configuration;
        textDocumentService = new SMTTextDocumentService(configuration);
        workspaceService = new SMTWorkspaceService(textDocumentService, configuration);
    }

    /** Reports a rejected configuration to the user and in the log */
    static void reportConfigurationError(LanguageClient client, String where,
            ServerConfiguration.ConfigurationException e) {
        String msg = "jSMTLIB: " + where + " not applied: " + e.getMessage();
        ServerLog.serverLog(msg);
        if (client != null) client.showMessage(new MessageParams(MessageType.Error, msg));
    }

    @Override
    public CompletableFuture<InitializeResult> initialize(InitializeParams params) {
        ServerLog.serverLog("[initialize] rootUri=" + params.getRootUri());
        try {
            List<String> args = ServerConfiguration.argsFrom(params.getInitializationOptions());
            if (args != null) configuration.setInitArgs(args);
        } catch (ServerConfiguration.ConfigurationException e) {
            reportConfigurationError(client, "initializationOptions.args", e);
        }

        var caps = new ServerCapabilities();
        caps.setTextDocumentSync(TextDocumentSyncKind.Full);
        caps.setDocumentSymbolProvider(Boolean.TRUE);
        caps.setWorkspaceSymbolProvider(Boolean.TRUE);
        caps.setHoverProvider(Boolean.TRUE);
        caps.setDefinitionProvider(Boolean.TRUE);
        caps.setDeclarationProvider(Boolean.TRUE);
        caps.setTypeDefinitionProvider(Boolean.TRUE);
        caps.setReferencesProvider(Boolean.TRUE);
        caps.setDocumentHighlightProvider(Boolean.TRUE);
        caps.setRenameProvider(new RenameOptions(true));
        caps.setFoldingRangeProvider(Boolean.TRUE);
        caps.setSelectionRangeProvider(Boolean.TRUE);
        caps.setDocumentFormattingProvider(Boolean.TRUE);
        caps.setDocumentRangeFormattingProvider(Boolean.TRUE);
        caps.setCompletionProvider(new CompletionOptions(false, List.of("(", ":")));
        caps.setSignatureHelpProvider(new SignatureHelpOptions(List.of(" ", "(")));
        caps.setSemanticTokensProvider(new SemanticTokensWithRegistrationOptions(
                SemanticTokensProvider.legend(), Boolean.TRUE, Boolean.FALSE));
        caps.setDiagnosticProvider(new DiagnosticRegistrationOptions(false, false));
        var textDocument = params.getCapabilities() == null ? null : params.getCapabilities().getTextDocument();
        boolean pull = textDocument != null && textDocument.getDiagnostic() != null;
        var ws = params.getCapabilities() == null ? null : params.getCapabilities().getWorkspace();
        textDocumentService.setPull(pull, pull && ws != null && ws.getDiagnostics() != null
                && Boolean.TRUE.equals(ws.getDiagnostics().getRefreshSupport()));
        caps.setCodeLensProvider(new CodeLensOptions(false));
        caps.setInlayHintProvider(Boolean.TRUE);
        caps.setCodeActionProvider(new CodeActionOptions(List.of(CodeActionKind.RefactorRewrite, CodeActionKind.Source)));
        caps.setExecuteCommandProvider(new ExecuteCommandOptions(
                List.of(RunReport.RUN_SOLVER, RunReport.CANCEL_RUN, RunReport.RUN_BATCH, RunReport.DESCRIBE_OPTIONS,
                        RunReport.QUERY, Explore.SESSION, Explore.MODEL, Explore.GET_VALUES, Explore.NEXT_MODEL,
                        Explore.UNSAT_CORE, Explore.CORE_SCRIPT, Solvers.LIST, Solvers.COMPARE)));

        var workspace = params.getCapabilities() == null ? null : params.getCapabilities().getWorkspace();
        textDocumentService.runs().setCodeLensRefresh(workspace != null && workspace.getCodeLens() != null
                && Boolean.TRUE.equals(workspace.getCodeLens().getRefreshSupport()));
        textDocumentService.runs().setInlayHintRefresh(workspace != null && workspace.getInlayHint() != null
                && Boolean.TRUE.equals(workspace.getInlayHint().getRefreshSupport()));
        var window = params.getCapabilities() == null ? null : params.getCapabilities().getWindow();
        textDocumentService.runs().setProgressCreate(window != null
                && Boolean.TRUE.equals(window.getWorkDoneProgress()));
        workspaceService.setPull(workspace != null && Boolean.TRUE.equals(workspace.getConfiguration()));
        registerConfiguration = workspace != null && workspace.getDidChangeConfiguration() != null
                && Boolean.TRUE.equals(workspace.getDidChangeConfiguration().getDynamicRegistration());

        return CompletableFuture.completedFuture(new InitializeResult(caps));
    }

    /** Whether to register for workspace/didChangeConfiguration (clients that send it only then) */
    private boolean registerConfiguration = false;

    /** Registers for configuration changes where the client wants that, and pulls jsmtlib.args */
    @Override
    public void initialized(InitializedParams params) {
        ServerLog.serverLog("[initialized]");
        if (registerConfiguration && client != null) {
            client.registerCapability(new RegistrationParams(List.of(
                    new Registration("jsmtlib-configuration", "workspace/didChangeConfiguration", null))));
        }
        workspaceService.pullSettings();
    }

    /** window/workDoneProgress/cancel: stops the run or batch the progress belongs to */
    @Override
    public void cancelProgress(WorkDoneProgressCancelParams params) {
        textDocumentService.runs().cancelProgress(params.getToken());
    }

    @Override
    public CompletableFuture<Object> shutdown() {
        exitCode = 0;
        textDocumentService.shutdown();
        return CompletableFuture.completedFuture(null);
    }

    @Override
    public void exit() {
        System.exit(exitCode);
    }

    @Override
    public TextDocumentService getTextDocumentService() {
        return textDocumentService;
    }

    @Override
    public WorkspaceService getWorkspaceService() {
        return workspaceService;
    }

    @Override
    public void connect(LanguageClient client) {
        this.client = client;
        textDocumentService.connect(client);
        workspaceService.connect(client);
    }
}
