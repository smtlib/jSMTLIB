package org.smtlib.lsp;

import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import com.google.gson.JsonPrimitive;
import org.eclipse.lsp4j.MessageParams;
import org.eclipse.lsp4j.MessageType;
import org.eclipse.lsp4j.PublishDiagnosticsParams;
import org.eclipse.lsp4j.jsonrpc.ResponseErrorException;
import org.eclipse.lsp4j.jsonrpc.messages.Either;
import org.eclipse.lsp4j.jsonrpc.messages.ResponseError;
import org.eclipse.lsp4j.jsonrpc.messages.ResponseErrorCode;
import org.eclipse.lsp4j.services.LanguageClient;
import org.smtlib.Utils;

import java.io.IOException;
import java.net.URI;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.PathMatcher;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.Callable;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.CopyOnWriteArrayList;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicReference;
import java.util.stream.Stream;

/**
 * Solver runs: one document at a time (jsmtlib.runSolver), or many (jsmtlib.runSolverBatch), with
 * work-done progress and cancellation. The results of a run of an open document are kept, for its
 * diagnostics and code lenses, until the document changes. A run of one document keeps its solver as
 * the document's session, for queries (jsmtlib.query, model values on hover), until the document's next
 * run or close; at most maxSessions sessions are kept, the least recently used being closed first.
 */
final class Runs {

    private final ServerConfiguration configuration;
    private final SMTTextDocumentService documents;

    /** The run in progress on each document */
    private final ConcurrentHashMap<String, SolverRunner> runs = new ConcurrentHashMap<>();
    /** The result of the last completed run on each open document, until it changes */
    private final ConcurrentHashMap<String, SolverRunner.Result> results = new ConcurrentHashMap<>();
    /** What cancelling each progress token stops */
    private final ConcurrentHashMap<String, Runnable> cancels = new ConcurrentHashMap<>();
    private final ExecutorService executor = Executors.newCachedThreadPool(daemon("smtlib-lsp-run"));

    /** The sessions, least recently used first */
    private final LinkedHashMap<String, SolverRunner> sessions = new LinkedHashMap<>(16, 0.75f, true);
    private int maxSessions = DEFAULT_MAX_SESSIONS;
    static final int DEFAULT_MAX_SESSIONS = 4;

    private volatile LanguageClient client;
    private volatile boolean codeLensRefresh = false;
    private volatile boolean progressCreate = false;
    private volatile boolean inlayHintRefresh = false;

    Runs(ServerConfiguration configuration, SMTTextDocumentService documents) {
        this.configuration = configuration;
        this.documents = documents;
    }

    void connect(LanguageClient client) {
        this.client = client;
    }

    /** Whether the client accepts workspace/codeLens/refresh */
    void setCodeLensRefresh(boolean supported) {
        codeLensRefresh = supported;
    }

    /** Whether the client accepts workspace/inlayHint/refresh */
    void setInlayHintRefresh(boolean supported) {
        inlayHintRefresh = supported;
    }

    /** Whether the client accepts window/workDoneProgress/create */
    void setProgressCreate(boolean supported) {
        progressCreate = supported;
    }

    /** Runs tasks of the server's runs and queries */
    ExecutorService executor() {
        return executor;
    }

    /** The client, once connected */
    LanguageClient client() {
        return client;
    }

    /** Whether the client accepts window/workDoneProgress/create */
    boolean progressCreate() {
        return progressCreate;
    }

    /** Sets (or, with null, removes) what cancelling the progress token stops */
    void onCancel(String key, Runnable cancel) {
        if (cancel == null) cancels.remove(key);
        else cancels.put(key, cancel);
    }

    /** The result of the last run of the document, if it has not changed since */
    SolverRunner.Result result(String uri) {
        return results.get(uri);
    }

    /** Forgets the document's last run (it changed or was closed) */
    void forget(String uri) {
        results.remove(uri);
    }

    void shutdown() {
        for (String uri : runs.keySet()) cancelRun(uri);
        synchronized (this) {
            for (SolverRunner r : sessions.values()) r.close();
            sessions.clear();
        }
        for (Runnable c : cancels.values()) c.run();
        executor.shutdownNow();
    }

    /** Cancels what the progress token belongs to (window/workDoneProgress/cancel) */
    void cancelProgress(Either<String, Integer> token) {
        Runnable c = cancels.get(Progress.key(token));
        if (c != null) c.run();
    }

    // -----------------------------------------------------------------------
    // One document
    // -----------------------------------------------------------------------

    /**
     * Runs the solver on the open document's latest text, with the given extra jSMTLIB arguments; a run
     * in progress on the document is cancelled. Progress counts the check-sat commands answered.
     * Cancelling the returned future stops the solver.
     */
    CompletableFuture<Object> runSolver(String uri, List<String> extraArgs, Either<String, Integer> token,
            int through) {
        String text = documents.text(uri);
        if (text == null) return failed("The document is not open: " + uri);
        List<String> args = configuration.args(extraArgs);
        try {
            ServerConfiguration.check(args);
        } catch (ServerConfiguration.ConfigurationException e) {
            return failed(e.getMessage());
        }
        String runText = text;
        if (through >= 0) {
            int end = documents.checkSatEnd(uri, text, through);
            if (end < 0) return failed("There is no check-sat on line " + (through + 1));
            runText = text.substring(0, end);
        }
        String toRun = runText;
        int queries = documents.queryCount(uri, toRun);
        CompletableFuture<Object> future = new CompletableFuture<>();
        // the runner is registered at once, so that cancelRun finds it; its progress is attached once created
        AtomicReference<Progress> progressRef = new AtomicReference<>(Progress.none());
        SolverRunner runner = new SolverRunner(k ->
                progressRef.get().report(Progress.count(k, queries, "queries"), Progress.percent(k, queries)),
                true);
        SolverRunner previous = runs.put(uri, runner);
        if (previous != null) previous.cancel();
        closeSession(uri);   // the new run replaces the document's session
        future.whenComplete((r, ex) -> {
            if (future.isCancelled()) runner.cancel();
        });
        executor.submit(() -> {
            Progress progress = Progress.create(client, token, progressCreate);
            progressRef.set(progress);
            String key = progress.key();
            if (key != null) cancels.put(key, runner::cancel);
            try {
                progress.begin("Running " + configuration.solverName(), Progress.count(0, queries, "queries"),
                        Progress.percent(0, queries));
                SolverRunner.Result result = runner.run(uri, toRun, args);
                runs.remove(uri, runner);
                if (!result.cancelled() && runner.hasSolver()) putSession(uri, runner);
                else runner.close();
                if (!result.cancelled() && text.equals(documents.text(uri))) {
                    results.put(uri, result);
                    documents.publish(uri);
                    refreshCodeLenses();
                }
                progress.end(RunReport.summary(result));
                report(result);
                future.complete(RunReport.toJson(result));
            } catch (ServerConfiguration.ConfigurationException | RuntimeException e) {
                Utils.jacocoNeverExecuted();   // the configuration was checked when it was set, and a run throws nothing
                runs.remove(uri, runner);
                runner.close();
                progress.end("failed: " + e.getMessage());
                future.completeExceptionally(e);
            } finally {
                if (key != null) cancels.remove(key);
            }
        });
        return future;
    }

    // -----------------------------------------------------------------------
    // Sessions
    // -----------------------------------------------------------------------

    /** The document's session, or null; counts as a use of it */
    synchronized SolverRunner session(String uri) {
        return sessions.get(uri);
    }

    private synchronized void putSession(String uri, SolverRunner runner) {
        SolverRunner old = sessions.put(uri, runner);
        if (old != null && old != runner) old.close();
        evict();
    }

    /** Ends the document's session, if it has one */
    synchronized void closeSession(String uri) {
        SolverRunner old = sessions.remove(uri);
        if (old != null) old.close();
    }

    /** Sets the most sessions kept (0 keeps none), closing the least recently used beyond it */
    synchronized void setMaxSessions(int n) {
        maxSessions = n;
        evict();
    }

    private void evict() {
        while (sessions.size() > maxSessions) {
            var eldest = sessions.entrySet().iterator().next();
            sessions.remove(eldest.getKey());
            eldest.getValue().close();
            ServerLog.serverLog("closed the session of " + eldest.getKey() + " (more than " + maxSessions + ")");
        }
    }

    /**
     * Sends SMT-LIB commands to the document's session (jsmtlib.query) and returns the result as
     * runSolver does; the response goes to the log and as a message
     */
    CompletableFuture<Object> query(String uri, String commands) {
        CompletableFuture<Object> future = new CompletableFuture<>();
        executor.submit(() -> {
            SolverRunner session = session(uri);
            SolverRunner.Result r = session == null ? null : session.query(commands);
            if (r == null) {
                future.completeExceptionally(error("The document has no session (run it first): " + uri));
                return;
            }
            LanguageClient c = client;
            if (c != null) {
                String response = RunReport.responses(r);
                c.logMessage(new MessageParams(MessageType.Log, "jSMTLIB query to " + r.solver() + ": " + commands
                        + "\n" + response));
                c.showMessage(new MessageParams(r.exitCode() == 0 ? MessageType.Info : MessageType.Warning, response));
            }
            future.complete(RunReport.toJson(r));
        });
        return future;
    }

    /** Values got by get-value, for one session and check-sat answer */
    private record Values(SolverRunner session, int answer, Map<String, String> byTerm) {}
    private final ConcurrentHashMap<String, Values> values = new ConcurrentHashMap<>();
    private final org.smtlib.IPrinter printer = new org.smtlib.SMT().smtConfig.defaultPrinter;

    /**
     * The value (alone, not get-value's term-value pair) of a term in the model of the document's session, if
     * the session's last check-sat answered sat and nothing has changed the assertions since; else, or if
     * get-value gives no value, null. Cached for each answer.
     */
    CompletableFuture<String> modelValue(String uri, String term) {
        return CompletableFuture.supplyAsync(() -> {
            SolverRunner session = session(uri);
            if (session == null || !"sat".equals(session.lastAnswer())) return null;
            int answer = session.answerCount();
            Values v = values.compute(uri, (k, old) -> old != null && old.session() == session
                    && old.answer() == answer ? old : new Values(session, answer, new ConcurrentHashMap<>()));
            String value = v.byTerm().computeIfAbsent(term, t -> {
                SolverRunner.Result r = session.query("(get-value (" + t + "))");
                boolean ok = r != null && r.responses().size() == 1
                        && r.responses().get(0) instanceof org.smtlib.IResponse.IValueResponse vr
                        && vr.values().size() == 1;
                if (!ok) return "";
                var pair = ((org.smtlib.IResponse.IValueResponse) r.responses().get(0)).values().get(0);
                return printer.toString(pair.second());
            });
            return value.isEmpty() ? null : value;
        }, executor);
    }

    /** Stops the run in progress on the document; returns whether there was one */
    boolean cancelRun(String uri) {
        SolverRunner runner = runs.remove(uri);
        if (runner == null) return false;
        runner.cancel();
        return true;
    }

    /** Shows a run's summary as a message and its transcript in the log */
    private void report(SolverRunner.Result result) {
        LanguageClient c = client;
        if (c == null) return;
        c.logMessage(new MessageParams(MessageType.Log, RunReport.transcript(result)));
        c.showMessage(new MessageParams(result.exitCode() == 0 ? MessageType.Info : MessageType.Warning,
                RunReport.summary(result)));
    }

    /** Asks the client to fetch the code lenses and inlay hints again (a run or query changed the answers) */
    void refreshCodeLenses() {
        LanguageClient c = client;
        if (c != null && codeLensRefresh) c.refreshCodeLenses();
        if (c != null && inlayHintRefresh) c.refreshInlayHints();
    }

    // -----------------------------------------------------------------------
    // Many documents
    // -----------------------------------------------------------------------

    /**
     * Runs the solver on many documents: those listed in "uris", or the files under the directory
     * "folder" whose names match the glob "pattern" (default *.smt2). Open documents are run from the
     * editor's text, others from disk; at most "parallel" at a time (default half the processors). Each
     * document's solver errors are published as its diagnostics. Progress counts the documents finished;
     * cancelling stops every run. The result lists, per document, the outcome of its run.
     */
    CompletableFuture<Object> runBatch(JsonObject arg, Either<String, Integer> token) {
        List<String> uris;
        List<String> extra;
        int parallel;
        try {
            uris = batchDocuments(arg);
            List<String> e = ServerConfiguration.argsFrom(arg);
            extra = e == null ? List.of() : e;
            ServerConfiguration.check(configuration.args(extra));
            parallel = arg.get("parallel") instanceof JsonPrimitive p && p.isNumber() ? p.getAsInt()
                    : Math.max(1, Runtime.getRuntime().availableProcessors() / 2);
            if (parallel < 1) throw new IllegalArgumentException("parallel must be at least 1: " + parallel);
        } catch (ServerConfiguration.ConfigurationException | IOException | IllegalArgumentException e) {
            return failed(e.getMessage());
        }
        List<String> args = configuration.args(extra);
        CompletableFuture<Object> future = new CompletableFuture<>();
        AtomicBoolean cancelled = new AtomicBoolean(false);
        List<SolverRunner> active = new CopyOnWriteArrayList<>();
        Runnable cancel = () -> {
            cancelled.set(true);
            for (SolverRunner r : active) r.cancel();
        };
        future.whenComplete((r, ex) -> {
            if (future.isCancelled()) cancel.run();
        });
        executor.submit(() -> {
            Progress progress = Progress.create(client, token, progressCreate);
            String key = progress.key();
            if (key != null) cancels.put(key, cancel);
            int n = uris.size();
            AtomicInteger done = new AtomicInteger();
            ExecutorService pool = Executors.newFixedThreadPool(parallel, daemon("smtlib-lsp-batch"));
            try {
                progress.begin("Running " + configuration.solverName() + " on " + n + " documents",
                        Progress.count(0, n, "documents"), Progress.percent(0, n));
                List<Callable<Map<String, Object>>> tasks = new ArrayList<>();
                for (String uri : uris) {
                    tasks.add(() -> {
                        Map<String, Object> entry = runOne(uri, args, cancelled, active);
                        // counted and sent together, so the reports go out in order
                        synchronized (done) {
                            int k = done.incrementAndGet();
                            progress.report(Progress.count(k, n, "documents"), Progress.percent(k, n));
                        }
                        return entry;
                    });
                }
                List<Map<String, Object>> entries = new ArrayList<>();
                for (var f : pool.invokeAll(tasks)) entries.add(f.get());
                refreshCodeLenses();
                Map<String, Object> json = new LinkedHashMap<>();
                json.put("documents", n);
                json.put("cancelled", cancelled.get());
                json.put("results", entries);
                String summary = RunReport.batchSummary(entries, cancelled.get());
                progress.end(summary);
                LanguageClient c = client;
                if (c != null) {
                    c.logMessage(new MessageParams(MessageType.Log, RunReport.batchTranscript(entries)));
                    c.showMessage(new MessageParams(MessageType.Info, summary));
                }
                future.complete(json);
            } catch (Exception e) {
                progress.end("failed: " + e.getMessage());
                future.completeExceptionally(e);
            } finally {
                pool.shutdownNow();
                if (key != null) cancels.remove(key);
            }
        });
        return future;
    }

    /** Runs one document of a batch and publishes its solver errors; returns its entry in the result */
    private Map<String, Object> runOne(String uri, List<String> args, AtomicBoolean cancelled,
            List<SolverRunner> active) {
        Map<String, Object> entry = new LinkedHashMap<>();
        entry.put("uri", uri);
        if (cancelled.get()) {
            entry.put("cancelled", true);
            return entry;
        }
        String text = documents.text(uri);
        try {
            if (text == null) text = Files.readString(Path.of(URI.create(uri)));
        } catch (IOException | IllegalArgumentException e) {
            entry.put("error", "Cannot read " + uri + ": "
                    + (e instanceof java.nio.file.NoSuchFileException ? "no such file" : e.getMessage()));
            return entry;
        }
        SolverRunner runner = new SolverRunner();
        active.add(runner);
        if (cancelled.get()) runner.cancel();
        long start = System.nanoTime();
        try {
            SolverRunner.Result result = runner.run(uri, text, args);
            entry.put("solver", result.solver());
            entry.put("exitCode", result.exitCode());
            entry.put("status", result.status());
            entry.put("cancelled", result.cancelled());
            entry.put("milliseconds", (System.nanoTime() - start) / 1_000_000);
            if (result.cancelled()) return entry;
            if (text.equals(documents.text(uri))) {
                results.put(uri, result);
                documents.publish(uri);
            } else if (documents.text(uri) == null) {
                LanguageClient c = client;
                if (c != null) c.publishDiagnostics(new PublishDiagnosticsParams(uri, result.diagnostics()));
            }
        } catch (ServerConfiguration.ConfigurationException | RuntimeException e) {
            Utils.jacocoNeverExecuted();   // the configuration was checked when it was set, and a run throws nothing
            entry.put("error", e.getMessage());
        } finally {
            active.remove(runner);
        }
        return entry;
    }

    /** The documents a batch names: its "uris", or the matching files under its "folder" */
    private static List<String> batchDocuments(JsonObject arg) throws IOException {
        JsonElement uris = arg.get("uris");
        if (uris instanceof JsonArray a) {
            List<String> list = new ArrayList<>();
            for (JsonElement e : a) {
                if (!(e instanceof JsonPrimitive p) || !p.isString()) {
                    throw new IllegalArgumentException("uris must be an array of strings: " + a);
                }
                list.add(p.getAsString());
            }
            return list;
        }
        if (arg.get("folder") instanceof JsonPrimitive f && f.isString()) {
            String glob = arg.get("pattern") instanceof JsonPrimitive p && p.isString() ? p.getAsString() : "*.smt2";
            PathMatcher matcher = FileSystems.getDefault().getPathMatcher("glob:" + glob);
            Path folder = Path.of(URI.create(f.getAsString()));
            if (!Files.isDirectory(folder)) throw new IllegalArgumentException("Not a folder: " + f.getAsString());
            try (Stream<Path> paths = Files.walk(folder)) {
                return paths.filter(Files::isRegularFile).filter(p -> matcher.matches(p.getFileName()))
                        .sorted().map(p -> p.toUri().toString()).toList();
            }
        }
        throw new IllegalArgumentException("jsmtlib.runSolverBatch expects \"uris\" (an array) or \"folder\"");
    }

    // -----------------------------------------------------------------------

    static CompletableFuture<Object> failed(String message) {
        return CompletableFuture.failedFuture(error(message));
    }

    private static ResponseErrorException error(String message) {
        return new ResponseErrorException(new ResponseError(ResponseErrorCode.InvalidParams, message, null));
    }

    private static java.util.concurrent.ThreadFactory daemon(String name) {
        return r -> {
            var t = new Thread(r, name);
            t.setDaemon(true);
            return t;
        };
    }
}
