package org.smtlib.lsp;

import org.eclipse.lsp4j.*;
import org.eclipse.lsp4j.jsonrpc.ResponseErrorException;
import org.eclipse.lsp4j.jsonrpc.messages.Either;
import org.eclipse.lsp4j.jsonrpc.messages.ResponseError;
import org.eclipse.lsp4j.jsonrpc.messages.ResponseErrorCode;
import org.eclipse.lsp4j.services.LanguageClient;
import org.eclipse.lsp4j.services.TextDocumentService;
import org.smtlib.ICommand;
import org.smtlib.IPos;

import java.io.IOException;
import java.net.URI;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.ScheduledExecutorService;
import java.util.concurrent.ScheduledFuture;
import java.util.concurrent.TimeUnit;

/**
 * Handles text document lifecycle for SMT-LIB files.
 *
 * On open/change/save, the document is (re)parsed and diagnostics are published.
 * Document symbols, workspace symbols, hover and code lenses are derived from the parsed AST.
 * Solver runs ({@link #runSolver}) add their errors to the diagnostics and their check-sat answers to
 * the code lenses, until the document next changes.
 *
 * Changes are debounced by {@value #DEBOUNCE_MS} ms so rapid edits don't
 * trigger unnecessary re-parses.
 */
public class SMTTextDocumentService implements TextDocumentService {

    private static final long DEBOUNCE_MS = 300;

    private final ConcurrentHashMap<String, ParsedDocument> documents = new ConcurrentHashMap<>();
    private final ConcurrentHashMap<String, ScheduledFuture<?>> pending  = new ConcurrentHashMap<>();
    private final ScheduledExecutorService executor =
            Executors.newSingleThreadScheduledExecutor(r -> {
                var t = new Thread(r, "smtlib-lsp-parser");
                t.setDaemon(true);
                return t;
            });

    private final ServerConfiguration configuration;

    /** The latest text of each open document */
    private final ConcurrentHashMap<String, String> texts = new ConcurrentHashMap<>();
    /** The run in progress on each document */
    private final ConcurrentHashMap<String, SolverRunner> runs = new ConcurrentHashMap<>();
    /** The result of the last completed run on each document, until it changes */
    private final ConcurrentHashMap<String, SolverRunner.Result> results = new ConcurrentHashMap<>();
    private final ExecutorService runExecutor = Executors.newCachedThreadPool(r -> {
        var t = new Thread(r, "smtlib-lsp-run");
        t.setDaemon(true);
        return t;
    });

    private volatile LanguageClient client;
    private volatile boolean codeLensRefresh = false;

    public SMTTextDocumentService(ServerConfiguration configuration) {
        this.configuration = configuration;
    }

    public void connect(LanguageClient client) {
        this.client = client;
    }

    /** Whether the client accepts workspace/codeLens/refresh */
    void setCodeLensRefresh(boolean supported) {
        codeLensRefresh = supported;
    }

    /** Checks every open document again (after a configuration change) */
    void recheckAll() {
        texts.forEach(this::scheduleReparse);
    }

    // -----------------------------------------------------------------------
    // Text document notifications
    // -----------------------------------------------------------------------

    @Override
    public void didOpen(DidOpenTextDocumentParams params) {
        String uri  = params.getTextDocument().getUri();
        String text = params.getTextDocument().getText();
        texts.put(uri, text);
        scheduleReparse(uri, text);
    }

    @Override
    public void didChange(DidChangeTextDocumentParams params) {
        String uri = params.getTextDocument().getUri();
        var changes = params.getContentChanges();
        if (changes == null || changes.isEmpty()) return;
        // Full sync: last change entry contains the full document text.
        String text = changes.get(changes.size() - 1).getText();
        texts.put(uri, text);
        results.remove(uri);
        scheduleReparse(uri, text);
    }

    @Override
    public void didSave(DidSaveTextDocumentParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument cached = documents.get(uri);
        if (cached != null) {
            // Save doesn't provide new text in Full sync; reparse cached text to
            // ensure any save-hook transformations are reflected.
            scheduleReparse(uri, cached.text());
        }
    }

    @Override
    public void didClose(DidCloseTextDocumentParams params) {
        String uri = params.getTextDocument().getUri();
        texts.remove(uri);
        documents.remove(uri);
        results.remove(uri);
        cancelPending(uri);
        cancelRun(uri);
        // Clear diagnostics for this document.
        if (client != null)
            client.publishDiagnostics(new PublishDiagnosticsParams(uri, List.of()));
    }

    // -----------------------------------------------------------------------
    // Document symbols
    // -----------------------------------------------------------------------

    @Override
    public CompletableFuture<List<Either<SymbolInformation, DocumentSymbol>>>
            documentSymbol(DocumentSymbolParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument doc = documents.get(uri);
        List<Either<SymbolInformation, DocumentSymbol>> result = new ArrayList<>();
        if (doc != null) {
            for (DocumentSymbol ds : DocumentSymbolProvider.extract(doc.commands(), doc.source())) {
                result.add(Either.forRight(ds));
            }
        }
        return CompletableFuture.completedFuture(result);
    }

    // -----------------------------------------------------------------------
    // Hover
    // -----------------------------------------------------------------------

    @Override
    public CompletableFuture<Hover> hover(HoverParams params) {
        String uri = params.getTextDocument().getUri();
        Position pos = params.getPosition();
        ParsedDocument doc = documents.get(uri);
        if (doc == null || doc.source() == null) return CompletableFuture.completedFuture(null);

        ICommand found = commandAt(doc, pos);
        if (found == null) return CompletableFuture.completedFuture(null);

        org.smtlib.SMT smtForPrinting = new org.smtlib.SMT();
        String printed = smtForPrinting.smtConfig.defaultPrinter.toString(found);
        var content = new MarkupContent(MarkupKind.MARKDOWN, "```smt2\n" + printed + "\n```");
        return CompletableFuture.completedFuture(new Hover(content));
    }

    // -----------------------------------------------------------------------
    // Workspace symbols
    // -----------------------------------------------------------------------

    List<WorkspaceSymbol> workspaceSymbols(String queryLower) {
        var result = new ArrayList<WorkspaceSymbol>();
        for (ParsedDocument doc : documents.values()) {
            for (DocumentSymbol ds : DocumentSymbolProvider.extract(doc.commands(), doc.source())) {
                if (queryLower.isEmpty() || ds.getName().toLowerCase().contains(queryLower)) {
                    var ws = new WorkspaceSymbol();
                    ws.setName(ds.getName());
                    ws.setKind(ds.getKind());
                    ws.setLocation(Either.forRight(new WorkspaceSymbolLocation(doc.uri())));
                    result.add(ws);
                }
            }
        }
        return result;
    }

    // -----------------------------------------------------------------------
    // Reparse from disk (for watched-file changes)
    // -----------------------------------------------------------------------

    void reparseFromDisk(String uri) {
        try {
            Path path = Path.of(URI.create(uri));
            String text = Files.readString(path);
            scheduleReparse(uri, text);
        } catch (IOException e) {
            ServerLog.serverLog("Failed to read " + uri + " from disk: " + e.getMessage());
        }
    }

    // -----------------------------------------------------------------------
    // Shutdown
    // -----------------------------------------------------------------------

    public void shutdown() {
        executor.shutdownNow();
        for (String uri : runs.keySet()) cancelRun(uri);
        runExecutor.shutdownNow();
    }

    // -----------------------------------------------------------------------
    // Solver runs
    // -----------------------------------------------------------------------

    /**
     * Runs the solver on the document's latest text, with the given extra jSMTLIB arguments; a run in
     * progress on the document is cancelled. Cancelling the returned future stops the solver.
     */
    CompletableFuture<Object> runSolver(String uri, List<String> extraArgs) {
        String text = texts.get(uri);
        if (text == null) return failed(ResponseErrorCode.InvalidParams, "The document is not open: " + uri);
        List<String> args = configuration.args(extraArgs);
        try {
            ServerConfiguration.check(args);
        } catch (ServerConfiguration.ConfigurationException e) {
            return failed(ResponseErrorCode.InvalidParams, e.getMessage());
        }
        SolverRunner runner = new SolverRunner();
        SolverRunner previous = runs.put(uri, runner);
        if (previous != null) previous.cancel();
        CompletableFuture<Object> future = new CompletableFuture<>();
        future.whenComplete((r, ex) -> {
            if (future.isCancelled()) runner.cancel();
        });
        runExecutor.submit(() -> {
            try {
                SolverRunner.Result result = runner.run(uri, text, args);
                runs.remove(uri, runner);
                if (!result.cancelled() && text.equals(texts.get(uri))) {
                    results.put(uri, result);
                    publish(uri);
                    refreshCodeLenses();
                }
                report(result);
                future.complete(RunReport.toJson(result));
            } catch (ServerConfiguration.ConfigurationException | RuntimeException e) {
                runs.remove(uri, runner);
                future.completeExceptionally(e);
            }
        });
        return future;
    }

    /** Stops the run in progress on the document; returns whether there was one */
    boolean cancelRun(String uri) {
        SolverRunner runner = runs.remove(uri);
        if (runner == null) return false;
        runner.cancel();
        return true;
    }

    private static CompletableFuture<Object> failed(ResponseErrorCode code, String message) {
        return CompletableFuture.failedFuture(new ResponseErrorException(new ResponseError(code, message, null)));
    }

    /** Shows a run's summary as a message and its transcript in the log */
    private void report(SolverRunner.Result result) {
        LanguageClient c = client;
        if (c == null) return;
        c.logMessage(new MessageParams(MessageType.Log, RunReport.transcript(result)));
        c.showMessage(new MessageParams(result.exitCode() == 0 ? MessageType.Info : MessageType.Warning,
                RunReport.summary(result)));
    }

    private void refreshCodeLenses() {
        LanguageClient c = client;
        if (c != null && codeLensRefresh) c.refreshCodeLenses();
    }

    // -----------------------------------------------------------------------
    // Code lenses
    // -----------------------------------------------------------------------

    /** A lens on each check-sat that runs the solver; after a run it also shows that check-sat's answer */
    @Override
    public CompletableFuture<List<? extends CodeLens>> codeLens(CodeLensParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument doc = documents.get(uri);
        List<CodeLens> lenses = new ArrayList<>();
        if (doc != null) {
            SolverRunner.Result result = results.get(uri);
            String run = "Run " + configuration.solverName();
            for (ICommand cmd : doc.commands()) {
                if (!SolverRunner.isCheckSat(cmd) || cmd.pos() == null) continue;
                Range range = PositionUtils.toRange(cmd.pos());
                String answer = result == null ? null : result.answers().get(range.getStart().getLine());
                String title = answer == null ? run : answer + " (" + result.solver() + ")  " + run;
                lenses.add(new CodeLens(range,
                        new Command(title, RunReport.RUN_SOLVER, List.of(Map.of("uri", uri))), null));
            }
        }
        return CompletableFuture.completedFuture(lenses);
    }

    // -----------------------------------------------------------------------
    // Internal helpers
    // -----------------------------------------------------------------------

    private void scheduleReparse(String uri, String text) {
        cancelPending(uri);
        ScheduledFuture<?> future = executor.schedule(
                () -> doReparse(uri, text), DEBOUNCE_MS, TimeUnit.MILLISECONDS);
        pending.put(uri, future);
    }

    private void cancelPending(String uri) {
        ScheduledFuture<?> old = pending.remove(uri);
        if (old != null) old.cancel(false);
    }

    private void doReparse(String uri, String text) {
        pending.remove(uri);
        if (!text.equals(texts.get(uri))) return;   // closed, or changed again since
        ParsedDocument doc;
        try {
            List<String> args = configuration.args(List.of());
            doc = DocumentParser.parse(uri, text, args, Checker.check(uri, text, args));
        } catch (ServerConfiguration.ConfigurationException e) {
            // the configuration was checked when it was set
            ServerLog.serverLog("configuration rejected while checking " + uri + ": " + e.getMessage());
            return;
        } catch (RuntimeException e) {
            ServerLog.serverLog("failed to check " + uri + ": " + e);
            return;
        }
        documents.put(uri, doc);
        publish(uri);
    }

    /** Publishes the document's checking diagnostics, and those of the last solver run */
    private void publish(String uri) {
        LanguageClient c = client;
        ParsedDocument doc = documents.get(uri);
        if (c == null || doc == null) return;
        List<Diagnostic> all = new ArrayList<>(doc.diagnostics());
        SolverRunner.Result result = results.get(uri);
        if (result != null) all.addAll(result.diagnostics());
        c.publishDiagnostics(new PublishDiagnosticsParams(uri, all));
    }

    /**
     * Finds the innermost command whose position contains the given LSP cursor position.
     * Falls back to the first command if none contains the position exactly.
     */
    private ICommand commandAt(ParsedDocument doc, Position pos) {
        if (doc.source() == null) return null;
        ICommand best = null;
        for (ICommand cmd : doc.commands()) {
            if (cmd instanceof IPos.IPosable p) {
                IPos ipos = p.pos();
                if (ipos != null) {
                    Range r = PositionUtils.toRange(ipos);
                    if (containsPosition(r, pos)) {
                        best = cmd;
                    }
                }
            }
        }
        return best;
    }

    private static boolean containsPosition(Range range, Position pos) {
        Position s = range.getStart();
        Position e = range.getEnd();
        if (pos.getLine() < s.getLine() || pos.getLine() > e.getLine()) return false;
        if (pos.getLine() == s.getLine() && pos.getCharacter() < s.getCharacter()) return false;
        if (pos.getLine() == e.getLine() && pos.getCharacter() > e.getCharacter()) return false;
        return true;
    }

}
