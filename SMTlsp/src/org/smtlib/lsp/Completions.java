package org.smtlib.lsp;

import org.eclipse.lsp4j.CompletionItem;
import org.eclipse.lsp4j.CompletionItemKind;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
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
        /** For each closed child list, its elements */
        final List<List<String>> childElements = new ArrayList<>();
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
                            parent.childElements.add(closed.elements);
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
        } else {
            Role role = role(open);
            if (role == Role.SORT) {
                Scope scope = scope(doc, offset);
                add(items, sortParameters(open), prefix, CompletionItemKind.TypeParameter);
                add(items, scope.sorts, prefix, CompletionItemKind.Struct);
                if (doc != null) add(items, doc.index().theorySorts(), prefix, CompletionItemKind.Struct);
                return items;
            }
            if (role != Role.TERM) return items;
            // in a binder's body (its variable list closed), the binder's variables
            Set<String> variables = new LinkedHashSet<>();
            for (Open o : open) {
                if (o.head != null && BINDERS.contains(o.head) && !o.childLists.isEmpty()) {
                    for (String name : o.childLists.get(0)) if (name != null) variables.add(name);
                }
            }
            // in a define-fun's body, its parameters
            Open command = open.peekLast();
            if (("define-fun".equals(command.head) || "define-fun-rec".equals(command.head))
                    && command.childLists.size() >= 1 && command.elements.size() >= 4) {
                for (String name : command.childLists.get(0)) if (name != null) variables.add(name);
            }
            add(items, variables, prefix, CompletionItemKind.Variable);
            Scope scope = scope(doc, offset);
            add(items, scope.functions, prefix, CompletionItemKind.Function);
            add(items, scope.constructors, prefix, CompletionItemKind.Constructor);
            add(items, scope.selectors, prefix, CompletionItemKind.Field);
            if (doc != null) {
                int first = items.size();
                add(items, doc.index().theorySymbols(), prefix, CompletionItemKind.Function);
                // completionItem/resolve finds the documentation through the document
                for (CompletionItem i : items.subList(first, items.size())) i.setData(uri);
            }
        }
        return items;
    }

    /** What the element being typed is: a sort, a term, or something else (a name being declared, a
     *  keyword, an index) for which nothing is offered */
    enum Role { COMMAND, TERM, TERMS, SORT, SORTS, VARIABLES, VARIABLE, BINDINGS, BINDING, CASES, CASE,
        DATATYPES, DATATYPE, CONSTRUCTORS, CONSTRUCTOR, SELECTOR, OTHER }

    /** The role of the element being typed in the innermost open list, found by walking the open lists from
     *  the command inward: each list's role follows from its parent's role, head and the list's index */
    static Role role(Deque<Open> open) {
        List<Open> outerFirst = new ArrayList<>(open);
        java.util.Collections.reverse(outerFirst);
        Role role = Role.COMMAND;
        for (int i = 0; i + 1 < outerFirst.size(); i++) {
            Open parent = outerFirst.get(i);
            role = childRole(role, parent.head, parent.elements.size());
        }
        Open inner = outerFirst.get(outerFirst.size() - 1);
        return childRole(role, inner.head, inner.elements.size());
    }

    /** The role of element index of a list with the given role and head */
    private static Role childRole(Role role, String head, int index) {
        return switch (role) {
            case COMMAND -> head == null ? Role.OTHER : switch (head) {
                case "declare-fun" -> index == 2 ? Role.SORTS : index == 3 ? Role.SORT : Role.OTHER;
                case "declare-const" -> index == 2 ? Role.SORT : Role.OTHER;
                case "define-fun", "define-fun-rec" ->
                        index == 2 ? Role.VARIABLES : index == 3 ? Role.SORT : index == 4 ? Role.TERM : Role.OTHER;
                case "define-sort" -> index == 3 ? Role.SORT : Role.OTHER;
                case "declare-datatype" -> index == 2 ? Role.DATATYPE : Role.OTHER;
                case "declare-datatypes" -> index == 2 ? Role.DATATYPES : Role.OTHER;
                case "define-funs-rec" -> index == 2 ? Role.TERMS : Role.OTHER;
                case "assert", "simplify", "eval" -> index == 1 ? Role.TERM : Role.OTHER;
                case "check-sat-assuming", "get-value" -> index == 1 ? Role.TERMS : Role.OTHER;
                default -> Role.OTHER;
            };
            case TERMS -> Role.TERM;
            case SORTS -> Role.SORT;
            case VARIABLES -> Role.VARIABLE;
            case VARIABLE -> index == 1 ? Role.SORT : Role.OTHER;
            case BINDINGS -> Role.BINDING;
            case BINDING -> index == 1 ? Role.TERM : Role.OTHER;
            case CASES -> Role.CASE;
            case CASE -> index == 1 ? Role.TERM : Role.OTHER;
            case DATATYPES -> Role.DATATYPE;
            // (par (T ...) (constructors)) or the constructors themselves
            case DATATYPE -> "par".equals(head) ? (index == 2 ? Role.CONSTRUCTORS : Role.OTHER) : Role.CONSTRUCTOR;
            case CONSTRUCTORS -> Role.CONSTRUCTOR;
            case CONSTRUCTOR -> index >= 1 ? Role.SELECTOR : Role.OTHER;
            case SELECTOR -> index == 1 ? Role.SORT : Role.OTHER;
            // (F S ...) applies a sort family; (_ F i ...) is indexed
            case SORT -> "_".equals(head) && index >= 1 ? Role.OTHER : Role.SORT;
            case TERM -> head == null ? Role.TERM : switch (head) {
                case "forall", "exists", "lambda" -> index == 1 ? Role.VARIABLES : Role.TERM;
                case "let" -> index == 1 ? Role.BINDINGS : Role.TERM;
                case "match" -> index == 2 ? Role.CASES : Role.TERM;
                case "as" -> index == 2 ? Role.SORT : Role.TERM;
                case "!" -> index == 1 ? Role.TERM : Role.OTHER;
                case "_" -> index == 0 ? Role.TERM : Role.OTHER;
                default -> Role.TERM;
            };
            default -> Role.OTHER;
        };
    }

    /** The sort parameters of the define-sort or par lists around the cursor */
    private static Set<String> sortParameters(Deque<Open> open) {
        Set<String> names = new TreeSet<>();
        for (Open o : open) {
            if (("par".equals(o.head) || "define-sort".equals(o.head)) && !o.childElements.isEmpty()) {
                names.addAll(o.childElements.get(0));
            }
        }
        return names;
    }

    /** The names declared before the cursor and still in scope there */
    static final class Scope {
        final Set<String> functions = new TreeSet<>();
        final Set<String> constructors = new TreeSet<>();
        final Set<String> selectors = new TreeSet<>();
        final Set<String> sorts = new TreeSet<>();
    }

    /** The document's declarations in scope at the offset: those of the commands that end before it, as push,
     *  pop, reset and reset-assertions leave them (all kept with :global-declarations), and those of a
     *  define-fun-rec, define-funs-rec or datatype declaration the offset is in (which may refer to themselves) */
    static Scope scope(ParsedDocument doc, int offset) {
        Scope scope = new Scope();
        if (doc == null) return scope;
        org.smtlib.IPrinter p = new SMT().smtConfig.defaultPrinter;
        // each frame: its names, as [kind, name] pairs
        Deque<List<String[]>> frames = new ArrayDeque<>();
        frames.push(new ArrayList<>());
        boolean global = false;
        for (ICommand cmd : doc.commands()) {
            if (cmd.pos() == null || cmd.pos().charStart() >= offset) break;
            boolean inside = cmd.pos().charEnd() > offset;
            List<String[]> top = frames.peek();
            if (inside) {
                if (cmd instanceof ICommand.Idefine_fun_rec f) top.add(new String[] {"f", p.toString(f.symbol())});
                else if (cmd instanceof ICommand.Idefine_funs_rec f) {
                    for (var d : f.declarations()) top.add(new String[] {"f", p.toString(d.symbol())});
                } else if (cmd instanceof ICommand.Ideclare_datatypes d) {
                    for (IExpr.ISortDeclaration sd : d.sortDeclarations()) top.add(new String[] {"s", p.toString(sd.symbol())});
                } else if (cmd instanceof ICommand.Ideclare_datatype d) {
                    top.add(new String[] {"s", p.toString(d.sortDeclaration().symbol())});
                }
                break;
            }
            if (cmd instanceof ICommand.Iset_option o && org.smtlib.Utils.GLOBAL_DECLARATIONS.equals(o.option().value())) {
                global = o.value() != null && "true".equals(o.value().toString());
            } else if (cmd instanceof ICommand.Ipush push) {
                int n = push.number() == null ? 1 : push.number().intValue();
                if (!global) for (int i = 0; i < n; i++) frames.push(new ArrayList<>());
            } else if (cmd instanceof ICommand.Ipop pop) {
                int n = pop.number() == null ? 1 : pop.number().intValue();
                if (!global) for (int i = 0; i < n && frames.size() > 1; i++) frames.pop();
            } else if (cmd instanceof ICommand.Ireset) {
                frames.clear();
                frames.push(new ArrayList<>());
                global = false;
            } else if (cmd instanceof ICommand.Ireset_assertions) {
                if (!global) {
                    frames.clear();
                    frames.push(new ArrayList<>());
                }
            } else {
                declarations(cmd, p, top);
            }
        }
        for (List<String[]> frame : frames) {
            for (String[] kn : frame) {
                switch (kn[0]) {
                    case "f" -> scope.functions.add(kn[1]);
                    case "c" -> scope.constructors.add(kn[1]);
                    case "l" -> scope.selectors.add(kn[1]);
                    default -> scope.sorts.add(kn[1]);
                }
            }
        }
        return scope;
    }

    /** Adds the names a command declares to the frame: f(unction), c(onstructor), (se)l(ector), s(ort) */
    private static void declarations(ICommand cmd, org.smtlib.IPrinter p, List<String[]> frame) {
        if (cmd instanceof ICommand.Ideclare_fun f) frame.add(new String[] {"f", p.toString(f.symbol())});
        else if (cmd instanceof ICommand.Ideclare_const c) frame.add(new String[] {"f", p.toString(c.symbol())});
        else if (cmd instanceof ICommand.Idefine_fun f) frame.add(new String[] {"f", p.toString(f.symbol())});
        else if (cmd instanceof ICommand.Idefine_fun_rec f) frame.add(new String[] {"f", p.toString(f.symbol())});
        else if (cmd instanceof ICommand.Idefine_funs_rec f) {
            for (var d : f.declarations()) frame.add(new String[] {"f", p.toString(d.symbol())});
        } else if (cmd instanceof ICommand.Ideclare_sort d) frame.add(new String[] {"s", p.toString(d.sortSymbol())});
        else if (cmd instanceof ICommand.Idefine_sort d) frame.add(new String[] {"s", p.toString(d.sortSymbol())});
        else if (cmd instanceof ICommand.Ideclare_datatypes d) {
            for (IExpr.ISortDeclaration sd : d.sortDeclarations()) frame.add(new String[] {"s", p.toString(sd.symbol())});
            for (org.smtlib.ISort.IDatatype dt : d.datatypes()) datatype(dt, p, frame);
        } else if (cmd instanceof ICommand.Ideclare_datatype d) {
            frame.add(new String[] {"s", p.toString(d.sortDeclaration().symbol())});
            datatype(d.datatype(), p, frame);
        }
    }

    private static void datatype(org.smtlib.ISort.IDatatype dt, org.smtlib.IPrinter p, List<String[]> frame) {
        for (IExpr.IConstructor c : dt.constructors()) {
            frame.add(new String[] {"c", p.toString(c.symbol())});
            for (IExpr.ISelector sel : c.selectors()) frame.add(new String[] {"l", p.toString(sel.symbol())});
        }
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
