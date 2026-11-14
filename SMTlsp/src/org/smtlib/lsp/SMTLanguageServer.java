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
        caps.setCodeLensProvider(new CodeLensOptions(false));
        caps.setExecuteCommandProvider(new ExecuteCommandOptions(List.of(RunReport.RUN_SOLVER, RunReport.CANCEL_RUN)));

        var workspace = params.getCapabilities() == null ? null : params.getCapabilities().getWorkspace();
        textDocumentService.setCodeLensRefresh(workspace != null && workspace.getCodeLens() != null
                && Boolean.TRUE.equals(workspace.getCodeLens().getRefreshSupport()));

        return CompletableFuture.completedFuture(new InitializeResult(caps));
    }

    @Override
    public void initialized(InitializedParams params) {
        ServerLog.serverLog("[initialized]");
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
