package org.smtlib.lsp;

import org.smtlib.Utils;

import com.google.gson.JsonNull;
import com.google.gson.JsonObject;
import com.google.gson.JsonPrimitive;
import org.eclipse.lsp4j.ConfigurationItem;
import org.eclipse.lsp4j.ConfigurationParams;
import org.eclipse.lsp4j.DidChangeConfigurationParams;
import org.eclipse.lsp4j.DidChangeWatchedFilesParams;
import org.eclipse.lsp4j.ExecuteCommandParams;
import org.eclipse.lsp4j.SymbolInformation;
import org.eclipse.lsp4j.WorkspaceSymbolParams;
import org.eclipse.lsp4j.jsonrpc.ResponseErrorException;
import org.eclipse.lsp4j.jsonrpc.messages.Either;
import org.eclipse.lsp4j.jsonrpc.messages.ResponseError;
import org.eclipse.lsp4j.jsonrpc.messages.ResponseErrorCode;
import org.eclipse.lsp4j.services.LanguageClient;
import org.eclipse.lsp4j.services.WorkspaceService;

import java.util.List;
import java.util.concurrent.CompletableFuture;

/**
 * Minimal workspace service for the SMT-LIB LSP server.
 *
 * Handles configuration changes and watched-file notifications (reparse on change).
 */
public class SMTWorkspaceService implements WorkspaceService {

    private final SMTTextDocumentService textDocumentService;
    private final ServerConfiguration configuration;
    private volatile LanguageClient client;

    public SMTWorkspaceService(SMTTextDocumentService textDocumentService, ServerConfiguration configuration) {
        this.textDocumentService = textDocumentService;
        this.configuration = configuration;
    }

    public void connect(LanguageClient client) {
        this.client = client;
    }

    /** Whether the client answers workspace/configuration, so that the setting is pulled */
    private volatile boolean pull = false;

    void setPull(boolean pull) {
        this.pull = pull;
    }

    /**
     * With a client that answers workspace/configuration, the notification only signals a change and
     * the setting is pulled. Otherwise jsmtlib.args is taken from the notification, if it is there.
     */
    @Override
    public void didChangeConfiguration(DidChangeConfigurationParams params) {
        ServerLog.serverLog("[workspace/didChangeConfiguration]");
        if (pull) {
            pullSettings();
            return;
        }
        applyMaxSessions(params.getSettings(), false);
        try {
            List<String> args = ServerConfiguration.argsFrom(params.getSettings());
            if (args == null) return;
            apply(args);
        } catch (ServerConfiguration.ConfigurationException e) {
            SMTLanguageServer.reportConfigurationError(client, "jsmtlib.args", e);
        }
    }

    /** Applies jsmtlib.maxSessions from the settings; if it is absent, the default when pulled, else no change */
    private void applyMaxSessions(Object settings, boolean pulled) {
        try {
            Integer max = ServerConfiguration.maxSessionsFrom(settings);
            if (max == null && pulled) max = Runs.DEFAULT_MAX_SESSIONS;
            if (max != null) textDocumentService.runs().setMaxSessions(max);
        } catch (ServerConfiguration.ConfigurationException e) {
            SMTLanguageServer.reportConfigurationError(client, "jsmtlib.maxSessions", e);
        }
    }

    /**
     * Asks the client for the jsmtlib section of its settings, if it answers such requests, and applies
     * its args; a client without the setting answers null, which leaves the setting's layer empty
     */
    void pullSettings() {
        LanguageClient c = client;
        if (!pull || c == null) return;
        ConfigurationItem item = new ConfigurationItem();
        item.setSection("jsmtlib");
        c.configuration(new ConfigurationParams(List.of(item))).thenAccept(values -> {
            try {
                Object section = values == null || values.isEmpty() ? null : values.get(0);
                applyMaxSessions(section, true);
                List<String> args = section == null || section instanceof JsonNull ? null
                        : ServerConfiguration.argsFrom(section);
                apply(args == null ? List.of() : args);
            } catch (ServerConfiguration.ConfigurationException e) {
                SMTLanguageServer.reportConfigurationError(c, "jsmtlib.args", e);
            }
        }).exceptionally(e -> {
            Utils.jacocoNeverExecuted();   // a client that declares workspace/configuration answers it
            ServerLog.serverLog("workspace/configuration failed: " + e);
            return null;
        });
    }

    /** Sets the setting's layer and rechecks the open documents; throws if the arguments are rejected */
    private void apply(List<String> args) throws ServerConfiguration.ConfigurationException {
        configuration.setSettingsArgs(args);
        textDocumentService.recheckAll();
    }

    /** Ignored: the server registers no file watchers, and the text of an open document is the editor's,
     *  whose changes come by textDocument/didChange; a closed document is not checked */
    @Override
    public void didChangeWatchedFiles(DidChangeWatchedFilesParams params) {
        ServerLog.serverLog("[workspace/didChangeWatchedFiles] ignored");
    }

    @Override
    public CompletableFuture<Either<List<? extends SymbolInformation>, List<? extends org.eclipse.lsp4j.WorkspaceSymbol>>>
            symbol(WorkspaceSymbolParams params) {
        String query = params.getQuery() != null ? params.getQuery().toLowerCase() : "";
        var results = textDocumentService.workspaceSymbols(query);
        return CompletableFuture.completedFuture(Either.forRight(results));
    }

    /** jsmtlib.runSolver and jsmtlib.cancelRun, whose argument is { "uri": ..., "args": [...] }, and
     *  jsmtlib.runSolverBatch (see Runs.runBatch) */
    @Override
    public CompletableFuture<Object> executeCommand(ExecuteCommandParams params) {
        String command = params.getCommand();
        ServerLog.serverLog("[workspace/executeCommand] command=" + command);
        List<Object> arguments = params.getArguments();
        JsonObject arg = arguments != null && !arguments.isEmpty() && arguments.get(0) instanceof JsonObject o ? o : null;
        if (RunReport.DESCRIBE_OPTIONS.equals(command)) {
            return CompletableFuture.completedFuture(configuration.describeOptions());
        }
        if (Solvers.LIST.equals(command)) {
            return CompletableFuture.completedFuture(Solvers.list(configuration));
        }
        if (RunReport.RUN_BATCH.equals(command)) {
            if (arg == null) return invalid(command + " expects an argument { \"uris\": [...] } or { \"folder\": ... }");
            return textDocumentService.runs().runBatch(arg, params.getWorkDoneToken());
        }
        String uri = arg != null && arg.get("uri") instanceof JsonPrimitive p && p.isString() ? p.getAsString() : null;
        if (uri == null) return invalid(command + " expects an argument { \"uri\": <document URI> }");
        try {
            switch (command) {
                case RunReport.RUN_SOLVER: {
                    List<String> extra = ServerConfiguration.argsFrom(arg);
                    int through = arg.get("through") instanceof JsonPrimitive t && t.isNumber() ? t.getAsInt() : -1;
                    return textDocumentService.runs().runSolver(uri, extra == null ? List.of() : extra,
                            params.getWorkDoneToken(), through);
                }
                case RunReport.QUERY: {
                    if (!(arg.get("command") instanceof JsonPrimitive q) || !q.isString()) {
                        return invalid(command + " expects { \"uri\": <document URI>, \"command\": <SMT-LIB commands> }");
                    }
                    return textDocumentService.runs().query(uri, q.getAsString());
                }
                case RunReport.CANCEL_RUN:
                    return CompletableFuture.completedFuture(textDocumentService.runs().cancelRun(uri));
                case Explore.SESSION:
                    return textDocumentService.explore().session(uri);
                case Explore.MODEL:
                    return textDocumentService.explore().model(uri);
                case Explore.GET_VALUES: {
                    List<String> terms = new java.util.ArrayList<>();
                    if (arg.get("terms") instanceof com.google.gson.JsonArray a) {
                        for (var e : a) {
                            if (e instanceof JsonPrimitive t && t.isString()) terms.add(t.getAsString());
                        }
                    }
                    if (terms.isEmpty()) return invalid(command + " expects \"terms\": a non-empty array of terms");
                    return textDocumentService.explore().getValues(uri, terms);
                }
                case Explore.NEXT_MODEL:
                    return textDocumentService.explore().nextModel(uri);
                case Explore.UNSAT_CORE:
                    return textDocumentService.explore().unsatCore(uri);
                case Explore.CORE_SCRIPT:
                    return textDocumentService.explore().coreScript(uri);
                case Solvers.COMPARE: {
                    Runs runs = textDocumentService.runs();
                    return Solvers.compare(uri, arg, configuration, textDocumentService, runs.client(),
                            runs.progressCreate(), params.getWorkDoneToken(), runs.executor());
                }
                default:
                    return invalid("Unknown command: " + command);
            }
        } catch (ServerConfiguration.ConfigurationException e) {
            Utils.jacocoNeverExecuted();   // the configuration was checked when it was set
            return invalid(e.getMessage());
        }
    }

    private static CompletableFuture<Object> invalid(String message) {
        return CompletableFuture.failedFuture(new ResponseErrorException(
                new ResponseError(ResponseErrorCode.InvalidParams, message, null)));
    }
}
