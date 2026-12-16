package org.smtlib.lsp;

import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import com.google.gson.JsonPrimitive;
import org.eclipse.lsp4j.jsonrpc.messages.Either;
import org.eclipse.lsp4j.services.LanguageClient;
import org.smtlib.SMT;
import org.smtlib.Utils;

import java.io.File;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Properties;
import java.util.TreeSet;
import java.util.concurrent.Callable;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.CopyOnWriteArrayList;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;

/** The solvers jSMTLIB knows (jsmtlib.listSolvers), and runs of several solvers on one document
 *  (jsmtlib.compareSolvers) */
final class Solvers {

    static final String LIST = "jsmtlib.listSolvers";
    static final String COMPARE = "jsmtlib.compareSolvers";

    private Solvers() {}

    /**
     * The solvers named in the jsmtlib.properties files read under the configuration, plus the configured
     * solver, each with the executable it resolves to and whether that exists; "test" is not listed
     */
    static List<Map<String, Object>> list(ServerConfiguration configuration) {
        SMT smt = new SMT();
        try {
            ServerConfiguration.configure(smt, configuration.args(List.of()), null);
        } catch (ServerConfiguration.ConfigurationException e) {
            Utils.jacocoNeverExecuted();   // the configuration was checked when it was set
            // checked when set; the defaults then serve
        }
        SMT.Configuration c = smt.smtConfig;
        if (c.props == null) c.props = c.readProperties();
        Properties props = c.props;
        TreeSet<String> names = new TreeSet<>();
        for (String key : props.stringPropertyNames()) {
            if (!key.startsWith(Utils.PROPS_SOLVER_PREFIX)) continue;
            String rest = key.substring(Utils.PROPS_SOLVER_PREFIX.length());
            for (String suffix : List.of(Utils.PROPS_EXEC_SUFFIX, Utils.PROPS_ADAPTER_SUFFIX, Utils.PROPS_COMMAND_SUFFIX)) {
                int k = rest.lastIndexOf(suffix);
                if (k > 0 && (rest.length() == k + suffix.length() || rest.charAt(k + suffix.length()) == '.')) {
                    names.add(rest.substring(0, k));
                    break;
                }
            }
        }
        // versioned executables in SMT_SOLVER_DIR (such as z3-4.16.0), which can be used by name
        String dir = System.getenv("SMT_SOLVER_DIR");
        File[] files = dir == null ? null : new File(dir).listFiles();
        if (files != null) {
            for (File f : files) {
                String n = f.getName();
                if (f.isFile() && f.canExecute() && n.matches("[A-Za-z][A-Za-z0-9]*(-[A-Za-z]+)?-[0-9][0-9.]*")) names.add(n);
            }
        }
        if (c.solvername != null) names.add(c.solvername);
        names.remove("test");
        List<Map<String, Object>> list = new ArrayList<>();
        for (String name : names) {
            String exec = null;
            try {
                exec = smt.resolveExecutableForSolver(name);
            } catch (RuntimeException e) {
                // unresolvable: listed as unavailable
            }
            // a solver run by a .command property has no single executable to check
            boolean available = exec != null ? new File(exec).canExecute()
                    : props.getProperty(Utils.PROPS_SOLVER_PREFIX + name + Utils.PROPS_COMMAND_SUFFIX) != null;
            Map<String, Object> m = new java.util.LinkedHashMap<>();
            m.put("name", name);
            m.put("executable", exec);
            m.put("available", available);
            list.add(m);
        }
        return list;
    }

    /**
     * Runs each named solver on the open document's text, at most "parallel" at a time (default half the
     * processors), with the extra "args"; the document's own results and session are left alone. Progress
     * counts the solvers finished; cancelling stops them all.
     */
    static CompletableFuture<Object> compare(String uri, JsonObject arg, ServerConfiguration configuration,
            SMTTextDocumentService documents, LanguageClient client, boolean progressCreate,
            Either<String, Integer> token, ExecutorService executor) {
        String text = documents.text(uri);
        if (text == null) return Runs.failed("The document is not open: " + uri);
        List<String> solvers = new ArrayList<>();
        if (arg.get("solvers") instanceof JsonArray a) {
            for (JsonElement e : a) {
                if (e instanceof JsonPrimitive p && p.isString()) solvers.add(p.getAsString());
            }
        }
        if (solvers.isEmpty()) return Runs.failed(COMPARE + " expects \"solvers\": a non-empty array of names");
        List<String> extra;
        int parallel;
        try {
            List<String> e = ServerConfiguration.argsFrom(arg);
            extra = e == null ? List.of() : e;
            ServerConfiguration.check(configuration.args(extra));
            parallel = arg.get("parallel") instanceof JsonPrimitive p && p.isNumber() ? p.getAsInt()
                    : Math.max(1, Runtime.getRuntime().availableProcessors() / 2);
            if (parallel < 1) return Runs.failed("parallel must be at least 1: " + parallel);
        } catch (ServerConfiguration.ConfigurationException e) {
            return Runs.failed(e.getMessage());
        }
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
            int n = solvers.size();
            AtomicInteger done = new AtomicInteger();
            ExecutorService pool = Executors.newFixedThreadPool(parallel, r -> {
                var t = new Thread(r, "smtlib-lsp-compare");
                t.setDaemon(true);
                return t;
            });
            String key = progress.key();
            if (key != null) documents.runs().onCancel(key, cancel);
            try {
                progress.begin("Comparing " + n + " solvers", Progress.count(0, n, "solvers"), Progress.percent(0, n));
                List<Callable<Map<String, Object>>> tasks = new ArrayList<>();
                for (String solver : solvers) {
                    tasks.add(() -> {
                        Map<String, Object> entry = runOne(uri, text, solver, configuration, extra, cancelled, active);
                        synchronized (done) {
                            int k = done.incrementAndGet();
                            progress.report(Progress.count(k, n, "solvers"), Progress.percent(k, n));
                        }
                        return entry;
                    });
                }
                List<Map<String, Object>> results = new ArrayList<>();
                for (var f : pool.invokeAll(tasks)) results.add(f.get());
                progress.end(n + " solvers" + (cancelled.get() ? " (cancelled)" : ""));
                Map<String, Object> json = new java.util.LinkedHashMap<>();
                json.put("cancelled", cancelled.get());
                json.put("results", results);
                future.complete(json);
            } catch (Exception e) {
                progress.end("failed: " + e.getMessage());
                future.completeExceptionally(e);
            } finally {
                pool.shutdownNow();
                if (key != null) documents.runs().onCancel(key, null);
            }
        });
        return future;
    }

    private static Map<String, Object> runOne(String uri, String text, String solver,
            ServerConfiguration configuration, List<String> extra, AtomicBoolean cancelled,
            List<SolverRunner> active) {
        Map<String, Object> entry = new java.util.LinkedHashMap<>();
        entry.put("solver", solver);
        if (cancelled.get()) {
            entry.put("cancelled", true);
            return entry;
        }
        List<String> more = new ArrayList<>(extra);
        more.add("--solver");
        more.add(solver);
        SolverRunner runner = new SolverRunner();
        active.add(runner);
        if (cancelled.get()) runner.cancel();
        long start = System.nanoTime();
        try {
            SolverRunner.Result r = runner.run(uri, text, configuration.args(more));
            entry.put("exitCode", r.exitCode());
            entry.put("status", r.status());
            entry.put("cancelled", r.cancelled());
            List<Map<String, Object>> answers = new ArrayList<>();
            for (var a : new java.util.TreeMap<>(r.answers()).entrySet()) {
                Map<String, Object> am = new java.util.LinkedHashMap<>();
                am.put("line", a.getKey());
                am.put("answer", a.getValue());
                answers.add(am);
            }
            entry.put("answers", answers);
            entry.put("milliseconds", (System.nanoTime() - start) / 1_000_000);
            entry.put("errors", r.diagnostics().stream().map(d -> d.getMessage().isLeft()
                    ? d.getMessage().getLeft() : d.getMessage().getRight().getValue()).toList());
        } catch (ServerConfiguration.ConfigurationException | RuntimeException e) {
            Utils.jacocoNeverExecuted();   // the configuration was checked when it was set, and running a solver throws nothing
            entry.put("error", e.getMessage());
        } finally {
            active.remove(runner);
        }
        return entry;
    }
}
