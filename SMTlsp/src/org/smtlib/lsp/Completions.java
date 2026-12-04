package org.smtlib.lsp;

import org.eclipse.lsp4j.CompletionItem;
import org.eclipse.lsp4j.CompletionItemKind;
import org.smtlib.ICommand;
import org.smtlib.SMT;
import org.smtlib.sexpr.ScriptText;

import java.io.File;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeSet;

/**
 * Completion from the context at the cursor, read from the tokens before it: command names after a
 * top-level parenthesis, logic names in set-logic, option and info keywords in the commands that take
 * them, attribute keywords in a "!" term, and otherwise the symbols a term may use: the logic's theory
 * symbols, the document's declared functions and constants, and the variables of the binders around the
 * cursor. Only items that start with the text already typed are offered.
 */
final class Completions {

    private Completions() {}

    /** SMT-LIB's get-info keywords (SMT-LIB 2.7, Sec. 4.1.8) */
    private static final List<String> INFO = List.of(":all-statistics", ":assertion-stack-levels", ":authors",
            ":error-behavior", ":name", ":reason-unknown", ":version");

    /** Attribute keywords of a "!" term */
    private static final List<String> ATTRIBUTES = List.of(":named", ":pattern");

    private static final Set<String> BINDERS = Set.of("let", "forall", "exists", "lambda");

    /** One open list before the cursor: its head (its first element if an atom, else null), its elements
     *  so far as text (a list as "(...)"), and for each closed child list, the heads of that child's
     *  children (for (let ((x t) (y u)) ...), the variable list gives [x, y]) */
    static final class Open {
        String head;
        final List<String> elements = new ArrayList<>();
        final List<String> childHeads = new ArrayList<>();
        final List<List<String>> childLists = new ArrayList<>();
    }

    /** The lists open before the offset (innermost first) and the part of an atom typed before it */
    record Context(Deque<Open> open, String prefix) {}

    static Context context(SMT.Configuration config, String text, int offset) {
        ScriptText st = ScriptText.of(config, text);
        Deque<Open> open = new ArrayDeque<>();
        String prefix = "";
        for (ScriptText.Token t : st.tokens()) {
            int s = t.start();
            int e = s + t.text().length();
            if (s >= offset) break;
            if (e >= offset && t.kind() == ScriptText.Kind.ATOM) {
                prefix = t.text().substring(0, offset - s);
                break;
            }
            switch (t.kind()) {
                case LP -> open.push(new Open());
                case RP -> {
                    if (!open.isEmpty()) {
                        Open closed = open.pop();
                        if (!open.isEmpty()) {
                            Open parent = open.peek();
                            parent.elements.add("(...)");
                            parent.childHeads.add(closed.head);
                            parent.childLists.add(closed.childHeads);
                        }
                    }
                }
                default -> {
                    if (!open.isEmpty()) {
                        Open o = open.peek();
                        if (o.elements.isEmpty()) o.head = t.text();
                        o.elements.add(t.text());
                    }
                }
            }
        }
        return new Context(open, prefix);
    }

    static List<CompletionItem> at(SMT.Configuration config, String uri, String text, int offset, ParsedDocument doc) {
        Context ctx = context(config, text, offset);
        Deque<Open> open = ctx.open();
        String prefix = ctx.prefix();
        List<CompletionItem> items = new ArrayList<>();
        if (open.isEmpty()) return items;
        Open inner = open.peek();
        String head = inner.head;
        // the elements after the head
        int args = Math.max(0, inner.elements.size() - 1);
        if (inner.elements.isEmpty() && open.size() == 1) {
            // the command names: the reserved words that are not reserved for other uses
            Set<String> commands = new TreeSet<>(config.reservedWords);
            commands.removeAll(config.reservedWordsNotCommands);
            add(items, commands, prefix, CompletionItemKind.Keyword);
        } else if ("set-logic".equals(head) && args == 0 && open.size() == 1) {
            add(items, logicNames(config), prefix, CompletionItemKind.Module);
        } else if (prefix.startsWith(":") && open.size() == 1
                && ("set-option".equals(head) || "get-option".equals(head))) {
            Set<String> options = new TreeSet<>(config.utils.boolOptions);
            options.addAll(config.utils.numericOptions);
            options.addAll(config.utils.stringOptions);
            add(items, options, prefix, CompletionItemKind.Keyword);
        } else if (prefix.startsWith(":") && open.size() == 1
                && ("get-info".equals(head) || "set-info".equals(head))) {
            add(items, INFO, prefix, CompletionItemKind.Keyword);
        } else if (prefix.startsWith(":")) {
            if ("!".equals(head)) add(items, ATTRIBUTES, prefix, CompletionItemKind.Keyword);
        } else if (open.size() > 1 || head != null) {
            // in a binder's body (its variable list closed), the binder's variables
            Set<String> variables = new LinkedHashSet<>();
            for (Open o : open) {
                if (o.head != null && BINDERS.contains(o.head) && !o.childLists.isEmpty()) {
                    for (String name : o.childLists.get(0)) if (name != null) variables.add(name);
                }
            }
            add(items, variables, prefix, CompletionItemKind.Variable);
            add(items, declared(doc), prefix, CompletionItemKind.Function);
            if (doc != null) {
                int first = items.size();
                add(items, doc.index().theorySymbols(), prefix, CompletionItemKind.Function);
                // completionItem/resolve finds the documentation through the document
                for (CompletionItem i : items.subList(first, items.size())) i.setData(uri);
            }
        }
        return items;
    }

    private static Set<String> declared(ParsedDocument doc) {
        Set<String> names = new TreeSet<>();
        if (doc == null) return names;
        org.smtlib.IPrinter p = new SMT().smtConfig.defaultPrinter;
        for (ICommand cmd : doc.commands()) {
            if (cmd instanceof ICommand.Ideclare_fun f) names.add(p.toString(f.symbol()));
            else if (cmd instanceof ICommand.Ideclare_const c) names.add(p.toString(c.symbol()));
            else if (cmd instanceof ICommand.Idefine_fun f) names.add(p.toString(f.symbol()));
            else if (cmd instanceof ICommand.Idefine_fun_rec f) names.add(p.toString(f.symbol()));
        }
        return names;
    }

    private static void add(List<CompletionItem> items, java.util.Collection<String> names, String prefix,
            CompletionItemKind kind) {
        for (String n : names) {
            if (!n.startsWith(prefix)) continue;
            if (items.stream().anyMatch(i -> i.getLabel().equals(n))) continue;
            CompletionItem item = new CompletionItem(n);
            item.setKind(kind);
            items.add(item);
        }
    }

    private static SortedSet<String> logics;

    /** The logics jSMTLIB can load: the .smt2 files beside its classes (and in --logics) that are logics */
    static synchronized SortedSet<String> logicNames(SMT.Configuration config) {
        if (logics != null) return logics;
        SortedSet<String> names = new TreeSet<>();
        Set<String> candidates = new TreeSet<>();
        try {
            File where = new File(SMT.class.getProtectionDomain().getCodeSource().getLocation().toURI());
            if (where.isFile()) {
                try (var jar = new java.util.zip.ZipFile(where)) {
                    jar.stream().map(java.util.zip.ZipEntry::getName)
                       .filter(n -> n.endsWith(".smt2") && n.indexOf('/') < 0)
                       .forEach(n -> candidates.add(n.substring(0, n.length() - 5)));
                }
            }
        } catch (Exception e) {
            ServerLog.serverLog("listing logics: " + e);
        }
        if (config.logicPath != null) {
            File[] files = new File(config.logicPath).listFiles((d, n) -> n.endsWith(".smt2"));
            if (files != null) for (File f : files) candidates.add(f.getName().substring(0, f.getName().length() - 5));
        }
        for (String c : candidates) {
            try {
                config.utils.findLogic(c, null);
                names.add(c);
            } catch (RuntimeException | org.smtlib.Utils.SMTLIBException e) {
                // a theory, not a logic
            }
        }
        logics = names;
        return names;
    }
}
