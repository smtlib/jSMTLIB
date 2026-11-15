package org.smtlib.lsp;

import org.eclipse.lsp4j.*;
import org.eclipse.lsp4j.jsonrpc.messages.Either;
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
import java.util.concurrent.Executors;
import java.util.concurrent.ScheduledExecutorService;
import java.util.concurrent.ScheduledFuture;
import java.util.concurrent.TimeUnit;

/**
 * Handles text document lifecycle for SMT-LIB files.
 *
 * On open/change/save, the document is (re)parsed and diagnostics are published.
 * Document symbols, workspace symbols, hover and code lenses are derived from the parsed AST.
 * Solver runs ({@link Runs}) add their errors to the diagnostics and their check-sat answers to
 * the code lenses, until the document next changes.
 *
 * Changes are debounced by {@value #DEBOUNCE_MS} ms so rapid edits don't
 * trigger unnecessary re-parses.
 */
public final class SMTTextDocumentService implements TextDocumentService {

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
    private final Runs runs;

    private volatile LanguageClient client;

    public SMTTextDocumentService(ServerConfiguration configuration) {
        this.configuration = configuration;
        this.runs = new Runs(configuration, this);
    }

    public void connect(LanguageClient client) {
        this.client = client;
        runs.connect(client);
    }

    /** The solver runs of the documents */
    Runs runs() {
        return runs;
    }

    /** The latest text of the open document, or null if it is not open */
    String text(String uri) {
        return texts.get(uri);
    }

    /** The number of check-sat commands in the document's text */
    int queryCount(String uri, String text) {
        ParsedDocument doc = documents.get(uri);
        List<ICommand> commands;
        if (doc != null && doc.text().equals(text)) {
            commands = doc.commands();
        } else {
            try {
                commands = DocumentParser.parse(uri, text, configuration.args(List.of()), List.of()).commands();
            } catch (ServerConfiguration.ConfigurationException e) {
                return 0;   // the configuration was checked when it was set
            }
        }
        return (int) commands.stream().filter(SolverRunner::isCheckSat).count();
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
        runs.forget(uri);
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
        runs.forget(uri);
        cancelPending(uri);
        runs.cancelRun(uri);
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
        runs.shutdown();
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
            SolverRunner.Result result = runs.result(uri);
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
    void publish(String uri) {
        LanguageClient c = client;
        ParsedDocument doc = documents.get(uri);
        if (c == null || doc == null) return;
        List<Diagnostic> all = new ArrayList<>(doc.diagnostics());
        SolverRunner.Result result = runs.result(uri);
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
