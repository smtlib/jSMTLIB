package org.smtlib.lsp;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/** The custom commands' names, and how a solver run's result is presented to the client */
final class RunReport {

    static final String RUN_SOLVER = "jsmtlib.runSolver";
    static final String CANCEL_RUN = "jsmtlib.cancelRun";
    static final String RUN_BATCH = "jsmtlib.runSolverBatch";
    static final String DESCRIBE_OPTIONS = "jsmtlib.describeOptions";
    static final String QUERY = "jsmtlib.query";

    private RunReport() {}

    /** The result of jsmtlib.runSolver, as documented in USERGUIDE.md */
    static Map<String, Object> toJson(SolverRunner.Result r) {
        Map<String, Object> json = new LinkedHashMap<>();
        json.put("solver", r.solver());
        json.put("exitCode", r.exitCode());
        json.put("status", r.status());
        json.put("cancelled", r.cancelled());
        List<Map<String, Object>> transcript = new ArrayList<>();
        for (SolverRunner.Entry e : r.transcript()) {
            Map<String, Object> entry = new LinkedHashMap<>();
            entry.put("line", e.line());
            entry.put("kind", e.kind());
            entry.put("text", e.text());
            transcript.add(entry);
        }
        json.put("transcript", transcript);
        return json;
    }

    /** The responses and errors of a run or query, one per line (for a message) */
    static String responses(SolverRunner.Result r) {
        StringBuilder sb = new StringBuilder();
        for (SolverRunner.Entry e : r.transcript()) {
            if (e.kind().equals("diagnostic")) continue;
            if (sb.length() > 0) sb.append('\n');
            sb.append(e.kind().equals("error") ? "(error \"" + e.text() + "\")" : e.text());
        }
        return sb.toString();
    }

    /** The transcript as text, each entry prefixed by its 1-based line */
    static String transcript(SolverRunner.Result r) {
        StringBuilder sb = new StringBuilder("jSMTLIB run of " + r.solver() + ":");
        for (SolverRunner.Entry e : r.transcript()) {
            sb.append('\n').append(e.line() < 0 ? "    " : String.format("%3d ", e.line() + 1)).append(e.text());
        }
        return sb.toString();
    }

    /** One line for a batch: how many documents ended with each answer, failed, or were cancelled */
    static String batchSummary(List<Map<String, Object>> entries, boolean cancelled) {
        Map<String, Integer> counts = new LinkedHashMap<>();
        for (Map<String, Object> e : entries) {
            String outcome = e.containsKey("error") ? "failed"
                    : Boolean.TRUE.equals(e.get("cancelled")) ? "cancelled"
                    : !Integer.valueOf(0).equals(e.get("exitCode")) ? "with errors"
                    : e.get("status") == null ? "no check-sat" : (String) e.get("status");
            counts.merge(outcome, 1, Integer::sum);
        }
        StringBuilder sb = new StringBuilder("jSMTLIB batch of " + entries.size() + " documents"
                + (cancelled ? " (cancelled)" : "") + ":");
        String sep = " ";
        for (var c : counts.entrySet()) {
            sb.append(sep).append(c.getValue()).append(' ').append(c.getKey());
            sep = ", ";
        }
        return sb.toString();
    }

    /** One line per document of a batch: its URI and outcome */
    static String batchTranscript(List<Map<String, Object>> entries) {
        StringBuilder sb = new StringBuilder("jSMTLIB batch:");
        for (Map<String, Object> e : entries) {
            sb.append('\n').append(e.get("uri")).append(": ");
            if (e.containsKey("error")) sb.append("failed: ").append(e.get("error"));
            else if (Boolean.TRUE.equals(e.get("cancelled"))) sb.append("cancelled");
            else sb.append(e.get("status") == null ? "no check-sat" : e.get("status"))
                    .append(" (exit code ").append(e.get("exitCode")).append(')');
        }
        return sb.toString();
    }

    /** One line for a message: the solver, the last check-sat answer, and whether there were errors */
    static String summary(SolverRunner.Result r) {
        String outcome = r.cancelled() ? "cancelled"
                : r.status() != null ? r.status()
                : "no check-sat answered";
        long errors = r.transcript().stream().filter(e -> e.kind().equals("error")).count();
        return r.solver() + ": " + outcome
                + (errors == 0 ? "" : errors == 1 ? " (1 error)" : " (" + errors + " errors)");
    }
}
