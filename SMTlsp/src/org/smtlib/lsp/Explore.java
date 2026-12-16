package org.smtlib.lsp;

import org.eclipse.lsp4j.Range;
import org.eclipse.lsp4j.jsonrpc.ResponseErrorException;
import org.eclipse.lsp4j.jsonrpc.messages.ResponseError;
import org.eclipse.lsp4j.jsonrpc.messages.ResponseErrorCode;
import org.smtlib.Utils;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IPrinter;
import org.smtlib.IResponse;
import org.smtlib.IVisitor;
import org.smtlib.sexpr.ISexpr;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.Executor;

/**
 * Exploring a session's results: the model after sat, the unsat core after unsat, values of terms, further
 * models (the commands jsmtlib.session, model, getValues, nextModel, unsatCore and coreScript; see
 * USECASES.md). Ranges are in the document's current text, found by name.
 */
final class Explore {

    static final String SESSION = "jsmtlib.session";
    static final String MODEL = "jsmtlib.model";
    static final String GET_VALUES = "jsmtlib.getValues";
    static final String NEXT_MODEL = "jsmtlib.nextModel";
    static final String UNSAT_CORE = "jsmtlib.unsatCore";
    static final String CORE_SCRIPT = "jsmtlib.coreScript";

    /** One element of a model: a constant (no parameters) or a function */
    record ModelEntry(String name, List<String[]> parameters, String sort, String value) {}

    private final SMTTextDocumentService documents;
    private final Executor executor;
    private final IPrinter printer = new org.smtlib.SMT().smtConfig.defaultPrinter;

    /** The model of each session, cached for the answer it belongs to (SolverRunner.answerCount) */
    private final Map<SolverRunner, Map.Entry<Integer, List<ModelEntry>>> models =
            java.util.Collections.synchronizedMap(new java.util.WeakHashMap<>());

    Explore(SMTTextDocumentService documents, Executor executor) {
        this.documents = documents;
        this.executor = executor;
    }

    // -----------------------------------------------------------------------
    // Session state
    // -----------------------------------------------------------------------

    /** The session's state as JSON, or null if the document has none */
    CompletableFuture<Object> session(String uri) {
        SolverRunner s = documents.runs().session(uri);
        return CompletableFuture.completedFuture(s == null ? null : state(uri, s));
    }

    private Map<String, Object> state(String uri, SolverRunner s) {
        Map<String, Object> json = new LinkedHashMap<>();
        json.put("solver", s.solverName());
        json.put("answer", s.lastAnswer());
        json.put("line", s.lastAnswerLine());
        json.put("stale", stale(uri, s));
        return json;
    }

    /** Whether the document's text no longer begins with the text the session ran */
    private boolean stale(String uri, SolverRunner s) {
        String text = documents.text(uri);
        return text == null || !text.startsWith(s.runText());
    }

    /** The document's session, if its last answer is the one given; else an error */
    private SolverRunner sessionAnswering(String uri, String answer) {
        SolverRunner s = documents.runs().session(uri);
        if (s == null) throw error("The document has no session (run it first): " + uri);
        if (!answer.equals(s.lastAnswer())) {
            throw error("The session's last answer is " + (s.lastAnswer() == null
                    ? "no longer current (the assertions changed since)" : s.lastAnswer()) + ", not " + answer);
        }
        return s;
    }

    // -----------------------------------------------------------------------
    // Models
    // -----------------------------------------------------------------------

    /** The model after sat, with each entry's declaration range */
    CompletableFuture<Object> model(String uri) {
        return CompletableFuture.supplyAsync(() -> {
            SolverRunner s = sessionAnswering(uri, "sat");
            List<ModelEntry> entries = modelOf(s);
            Map<String, Range> declarations = declarations(current(uri));
            // in declaration order; entries not declared in the text last, as the solver gave them
            List<ModelEntry> sorted = new ArrayList<>(entries);
            List<String> order = new ArrayList<>(declarations.keySet());
            sorted.sort(java.util.Comparator.comparingInt(e -> {
                int k = order.indexOf(e.name());
                return k < 0 ? Integer.MAX_VALUE : k;
            }));
            List<Map<String, Object>> list = new ArrayList<>();
            for (ModelEntry e : sorted) {
                Map<String, Object> m = new LinkedHashMap<>();
                m.put("name", e.name());
                List<Map<String, String>> params = new ArrayList<>();
                for (String[] p : e.parameters()) {
                    Map<String, String> pm = new LinkedHashMap<>();
                    pm.put("name", p[0]);
                    pm.put("sort", p[1]);
                    params.add(pm);
                }
                m.put("parameters", params);
                m.put("sort", e.sort());
                m.put("value", e.value());
                m.put("range", declarations.get(e.name()));
                list.add(m);
            }
            Map<String, Object> json = new LinkedHashMap<>();
            json.put("solver", s.solverName());
            json.put("line", s.lastAnswerLine());
            json.put("stale", stale(uri, s));
            json.put("entries", list);
            return json;
        }, executor);
    }

    /** The session's model (it answered sat), from the cache or by get-model */
    List<ModelEntry> modelOf(SolverRunner s) {
        int answer = s.answerCount();
        var cached = models.get(s);
        if (cached != null && cached.getKey() == answer) return cached.getValue();
        IResponse r = single(s.query("(get-model)"), "get-model");
        if (!(r instanceof ISexpr.ISeq seq)) throw error("Unexpected get-model response: " + printer.toString(r));
        List<ModelEntry> entries = new ArrayList<>();
        for (ISexpr e : seq.sexprs()) {
            // (define-fun name ((p S) ...) S value)
            if (!(e instanceof ISexpr.ISeq d) || d.sexprs().size() != 5) continue;
            List<ISexpr> parts = d.sexprs();
            if (!"define-fun".equals(text(parts.get(0)))) continue;
            List<String[]> params = new ArrayList<>();
            if (parts.get(2) instanceof ISexpr.ISeq ps) {
                for (ISexpr p : ps.sexprs()) {
                    if (p instanceof ISexpr.ISeq pp && pp.sexprs().size() == 2) {
                        params.add(new String[] { text(pp.sexprs().get(0)), text(pp.sexprs().get(1)) });
                    }
                }
            }
            entries.add(new ModelEntry(text(parts.get(1)), params, text(parts.get(3)), text(parts.get(4))));
        }
        models.put(s, Map.entry(answer, entries));
        return entries;
    }

    /** The value of a constant in the session's model, as printed, or null if the model lacks it */
    String constantValue(SolverRunner s, String name) {
        for (ModelEntry e : modelOf(s)) {
            if (e.parameters().isEmpty() && e.name().equals(name)) return e.value();
        }
        return null;
    }

    /** The values of terms after sat, each by its own get-value, so that one error spoils no other */
    CompletableFuture<Object> getValues(String uri, List<String> terms) {
        return CompletableFuture.supplyAsync(() -> {
            SolverRunner s = sessionAnswering(uri, "sat");
            List<Map<String, Object>> values = new ArrayList<>();
            for (String term : terms) {
                Map<String, Object> v = new LinkedHashMap<>();
                v.put("term", term);
                SolverRunner.Result r = s.query("(get-value (" + term + "))");
                IResponse resp = r == null || r.responses().isEmpty() ? null : r.responses().get(0);
                if (resp instanceof IResponse.IValueResponse vr && !vr.values().isEmpty()) {
                    v.put("value", printer.toString(vr.values().get(0).second()));
                } else if (resp instanceof IResponse.IError err) {
                    v.put("error", err.errorMsg());
                } else {
                    Utils.jacocoNeverExecuted();   // get-value answers values or an error
                    v.put("error", r == null ? "the session ended" : RunReport.responses(r));
                }
                values.add(v);
            }
            return Map.of("values", values);
        }, executor);
    }

    /**
     * After sat, asserts in the session that the constants of the model do not all keep their values, and
     * checks again; answers the new session state. Constants whose values are abstract (solver-specific
     * names such as z3's @uc_ or as-array) cannot be written in an assertion and are left out.
     */
    CompletableFuture<Object> nextModel(String uri) {
        return CompletableFuture.supplyAsync(() -> {
            SolverRunner s = sessionAnswering(uri, "sat");
            List<String> equalities = new ArrayList<>();
            for (ModelEntry e : modelOf(s)) {
                if (!e.parameters().isEmpty() || e.value().contains("@") || e.value().contains("as-array")
                        || e.value().contains("!")) continue;
                equalities.add("(= " + e.name() + " " + e.value() + ")");
            }
            if (equalities.isEmpty()) throw error("The model has no constants whose values can be excluded");
            String block = equalities.size() == 1 ? equalities.get(0) : "(and " + String.join(" ", equalities) + ")";
            SolverRunner.Result r = s.query("(assert (not " + block + "))\n(check-sat)");
            if (r == null) throw error("The session ended");
            documents.runs().refreshCodeLenses();
            if (r.exitCode() != 0) throw error(RunReport.responses(r));
            return state(uri, s);
        }, executor);
    }

    // -----------------------------------------------------------------------
    // Unsat cores
    // -----------------------------------------------------------------------

    /** A named term of an assertion: its name, its range, and the assertion's range */
    record Named(String name, Range range, Range assertion, ICommand.Iassert command) {}

    /** The unsat core after unsat, with the ranges of the named terms; or the unsat assumptions */
    CompletableFuture<Object> unsatCore(String uri) {
        return CompletableFuture.supplyAsync(() -> {
            SolverRunner s = sessionAnswering(uri, "unsat");
            ParsedDocument doc = current(uri);
            ICommand check = commandOnLine(doc, s.lastAnswerLine());
            Map<String, Object> json = new LinkedHashMap<>();
            json.put("solver", s.solverName());
            json.put("line", s.lastAnswerLine());
            json.put("stale", stale(uri, s));
            List<Map<String, Object>> core = new ArrayList<>();
            if (check instanceof ICommand.Icheck_sat_assuming csa) {
                json.put("kind", "assumptions");
                IResponse r = single(s.query("(get-unsat-assumptions)"), "get-unsat-assumptions");
                if (!(r instanceof IResponse.IUnsatAssumptionsResponse ua)) {
                    Utils.jacocoNeverExecuted();   // the solver answered the command (an error is handled first)
                    throw error("Unexpected get-unsat-assumptions response: " + printer.toString(r));
                }
                for (IExpr t : ua.assumptions()) {
                    String name = printer.toString(t);
                    Range range = null;
                    for (IExpr a : csa.terms()) {
                        if (printer.toString(a).equals(name) && a.pos() != null) range = PositionUtils.toRange(a.pos());
                    }
                    core.add(entry(name, range, !PositionUtils.positioned(check) ? null : PositionUtils.toRange(check.pos())));
                }
                json.put("core", core);
                json.put("named", List.of());
                return json;
            }
            json.put("kind", "names");
            IResponse r = single(s.query("(get-unsat-core)"), "get-unsat-core");
            if (!(r instanceof IResponse.IUnsatCoreResponse uc)) {
                Utils.jacocoNeverExecuted();   // the solver answered the command (an error is handled first)
                throw error("Unexpected get-unsat-core response: " + printer.toString(r));
            }
            List<Named> named = namedAssertions(doc, stale(uri, s) ? -1 : s.lastAnswerLine());
            for (IExpr.ISymbol n : uc.names()) {
                String name = printer.toString(n);
                Named found = named.stream().filter(x -> x.name().equals(name)).reduce((a, b) -> b).orElse(null);
                core.add(entry(name, found == null ? null : found.range(), found == null ? null : found.assertion()));
            }
            List<Map<String, Object>> all = new ArrayList<>();
            for (Named x : named) all.add(entry(x.name(), x.range(), x.assertion()));
            json.put("core", core);
            json.put("named", all);
            return json;
        }, executor);
    }

    /**
     * After unsat, the text that was run, through the query, with each assertion whose names are all outside
     * the core commented out (assertions without names are kept)
     */
    CompletableFuture<Object> coreScript(String uri) {
        return CompletableFuture.supplyAsync(() -> {
            SolverRunner s = sessionAnswering(uri, "unsat");
            IResponse r = single(s.query("(get-unsat-core)"), "get-unsat-core");
            if (!(r instanceof IResponse.IUnsatCoreResponse uc)) {
                Utils.jacocoNeverExecuted();   // the solver answered the command (an error is handled first)
                throw error("Unexpected get-unsat-core response: " + printer.toString(r));
            }
            Set<String> core = new LinkedHashSet<>();
            for (IExpr.ISymbol n : uc.names()) core.add(printer.toString(n));
            String text = s.runText();
            ParsedDocument doc = documents.parse(uri, text);
            int end = text.length();
            ICommand check = commandOnLine(doc, s.lastAnswerLine());
            if (check != null && PositionUtils.positioned(check)) end = check.pos().charEnd();
            Map<ICommand.Iassert, Boolean> keep = new LinkedHashMap<>();
            for (Named x : namedAssertions(doc, -1)) {
                keep.merge(x.command(), core.contains(x.name()), Boolean::logicalOr);
            }
            StringBuilder sb = new StringBuilder();
            int at = 0;
            for (var k : keep.entrySet()) {
                if (k.getValue() || k.getKey().pos() == null) continue;
                int start = k.getKey().pos().charStart();
                int stop = k.getKey().pos().charEnd();
                if (start >= end) break;
                sb.append(text, at, start);
                String cmd = text.substring(start, stop);
                sb.append("; not in the core: ").append(cmd.replace("\n", "\n; "));
                if (stop < text.length() && text.charAt(stop) != '\n') sb.append('\n');
                at = stop;
            }
            sb.append(text, at, end).append('\n');
            return Map.of("text", sb.toString());
        }, executor);
    }

    /**
     * The named terms of the assertions in the document, in order, up to the command on the given line
     * (-1 for all)
     */
    private List<Named> namedAssertions(ParsedDocument doc, int throughLine) {
        List<Named> list = new ArrayList<>();
        if (doc == null) return list;
        for (ICommand cmd : doc.commands()) {
            if (PositionUtils.positioned(cmd) && throughLine >= 0
                    && PositionUtils.toRange(cmd.pos()).getStart().getLine() > throughLine) break;
            if (!(cmd instanceof ICommand.Iassert a) || !PositionUtils.positioned(cmd)) continue;
            Range assertion = PositionUtils.toRange(cmd.pos());
            try {
                a.expr().accept(new IVisitor.TreeVisitor<Void>() {
                    @Override
                    public Void visit(IExpr.IAttributedExpr e) throws IVisitor.VisitorException {
                        for (var attr : e.attributes()) {
                            if (":named".equals(printer.toString(attr.keyword())) && attr.attrValue() != null) {
                                list.add(new Named(printer.toString(attr.attrValue()),
                                        e.pos() == null ? assertion : PositionUtils.toRange(e.pos()), assertion, a));
                            }
                        }
                        return super.visit(e);
                    }
                });
            } catch (IVisitor.VisitorException e) {
                Utils.jacocoNeverExecuted();   // the visitor throws nothing
                ServerLog.serverLog("walking an assertion: " + e);
            }
        }
        return list;
    }

    // -----------------------------------------------------------------------

    /** The document's current text, parsed (the last check may be of older text) */
    private ParsedDocument current(String uri) {
        String text = documents.text(uri);
        return text == null ? null : documents.parse(uri, text);
    }

    /** The ranges of the document's declarations and definitions, by name (the last of each name) */
    private Map<String, Range> declarations(ParsedDocument doc) {
        Map<String, Range> map = new LinkedHashMap<>();
        if (doc == null) return map;
        for (ICommand cmd : doc.commands()) {
            IExpr.ISymbol sym = cmd instanceof ICommand.Ideclare_const c ? c.symbol()
                    : cmd instanceof ICommand.Ideclare_fun f ? f.symbol()
                    : cmd instanceof ICommand.Idefine_fun f ? f.symbol()
                    : cmd instanceof ICommand.Idefine_fun_rec f ? f.symbol() : null;
            if (sym != null && sym.pos() != null) map.put(printer.toString(sym), PositionUtils.toRange(sym.pos()));
        }
        return map;
    }

    /** The check-sat command on the given line of the document, or null */
    private static ICommand commandOnLine(ParsedDocument doc, int line) {
        if (doc == null) return null;
        for (ICommand cmd : doc.commands()) {
            if (SolverRunner.isCheckSat(cmd) && PositionUtils.positioned(cmd)
                    && PositionUtils.toRange(cmd.pos()).getStart().getLine() == line) return cmd;
        }
        return null;
    }

    private static Map<String, Object> entry(String name, Range range, Range assertion) {
        Map<String, Object> m = new LinkedHashMap<>();
        m.put("name", name);
        m.put("range", range);
        m.put("assertion", assertion);
        return m;
    }

    /** The one response to a query, or an error carrying the solver's message */
    private IResponse single(SolverRunner.Result r, String what) {
        if (r == null) throw error("The session ended");
        if (r.responses().isEmpty()) throw error("No response to " + what);
        IResponse resp = r.responses().get(0);
        if (resp instanceof IResponse.IError e) {
            String hint = what.equals("get-model") ? " (is :produce-models set?)"
                    : what.startsWith("get-unsat") ? " (is :produce-unsat-cores or :produce-unsat-assumptions set?)" : "";
            throw error(what + " failed: " + e.errorMsg() + hint);
        }
        return resp;
    }

    private String text(ISexpr e) {
        return printer.toString(e);
    }

    static ResponseErrorException error(String message) {
        return new ResponseErrorException(new ResponseError(ResponseErrorCode.InvalidParams, message, null));
    }
}
