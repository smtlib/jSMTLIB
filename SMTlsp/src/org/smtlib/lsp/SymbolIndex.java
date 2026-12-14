package org.smtlib.lsp;

import org.eclipse.lsp4j.Position;
import org.eclipse.lsp4j.Range;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IPrinter;
import org.smtlib.ISource;
import org.smtlib.IVisitor;
import org.smtlib.SMT;

import java.util.ArrayList;
import java.util.List;

/**
 * The identifiers of a checked document, each with the declaration type checking linked it to and its
 * sort (#226), recorded as each command is checked: the test solver clears what it records on the nodes
 * of assertions that a pop removes, so the links are taken at once. Declaration sites (declared and defined
 * functions and constants, their parameters, and binders) are identifiers too, linked to themselves.
 */
public final class SymbolIndex {

    /** An identifier in the document: its node, range, declaration (itself for a declaration site, null if
     *  not linked), sort as printed (or null), whether it names a sort, and where its sort is declared */
    public record Occurrence(IExpr.IIdentifier node, Range range, IExpr.IIdentifier declaration, String sort,
            boolean sortName, SortTarget sortTarget) {}

    /** Where a sort is declared: its range in this document, or else (for a theory sort) a note saying so;
     *  both null if unknown */
    public record SortTarget(Range range, String note) {
        static final SortTarget NONE = new SortTarget(null, null);
    }

    private final List<Occurrence> occurrences = new ArrayList<>();
    /** The declaration of each identifier recorded, as type checking found it (a popped scope's links are
     *  cleared afterwards) */
    private final java.util.Map<IExpr.IIdentifier, IExpr.IIdentifier> links = new java.util.IdentityHashMap<>();

    /** A term of the document other than an identifier: its range, sort as printed, text printed, where
     *  its sort is declared, and the term itself */
    public record Term(Range range, String sort, String printed, SortTarget sortTarget, IExpr expr) {}

    /** The terms, in the order they were checked: each after the terms that contain it */
    private final List<Term> terms = new ArrayList<>();

    /** What a declaration site declares */
    public enum Kind { FUNCTION, CONSTANT, VARIABLE, TYPE }

    /** The kind of each declaration site (by identity) */
    private final java.util.Map<IExpr.IIdentifier, Kind> kinds = new java.util.IdentityHashMap<>();
    /** The sort declared for a site that has one: a constant's or function's (result) sort, a parameter's or
     *  bound variable's sort */
    private final java.util.Map<IExpr.IIdentifier, org.smtlib.ISort> siteSorts = new java.util.IdentityHashMap<>();
    /** The names of the functions and constants of the logic's theories, as printed (for completion) */
    private java.util.SortedSet<String> theorySymbols = new java.util.TreeSet<>();
    /** The sort names of the logic's theories, as used in their function signatures (for completion) */
    private java.util.SortedSet<String> theorySorts = new java.util.TreeSet<>();
    /** For each theory function name, the positions of its declarations in the theory files */
    private java.util.Map<String, List<org.smtlib.IPos>> theoryPositions = new java.util.HashMap<>();
    /** For each theory function name, its signatures: each the printed argument sorts and result sort */
    private java.util.Map<String, List<List<String>>> signatures = new java.util.HashMap<>();
    /** The signatures of the functions the document declares or defines, recorded as each is checked (the
     *  test solver's scopes are gone when checking ends) */
    private final java.util.Map<String, List<List<String>>> userSignatures = new java.util.HashMap<>();
    private final ISource source;
    private final IPrinter printer = new SMT().smtConfig.defaultPrinter;

    SymbolIndex(ISource source) {
        this.source = source;
    }

    /** An index with nothing in it */
    static SymbolIndex empty() {
        return new SymbolIndex(null);
    }

    /** Records the identifiers of a command that has just been checked */
    void add(ICommand cmd) {
        if (source == null) return;
        if (cmd instanceof ICommand.Ideclare_fun f) {
            site(f.symbol(), f.argSorts().isEmpty() ? Kind.CONSTANT : Kind.FUNCTION, f.resultSort());
            List<org.smtlib.ISort> args = f.argSorts();
            signature(f.symbol(), args, f.resultSort());
            for (org.smtlib.ISort a : args) sort(a);
            sort(f.resultSort());
        } else if (cmd instanceof ICommand.Ideclare_const c) {
            site(c.symbol(), Kind.CONSTANT, c.resultSort());
            sort(c.resultSort());
        } else if (cmd instanceof ICommand.Ideclare_sort d) {
            site(d.sortSymbol(), Kind.TYPE);
        } else if (cmd instanceof ICommand.Ideclare_sort_parameter d) {
            site(d.sortSymbol(), Kind.TYPE);
        } else if (cmd instanceof ICommand.Idefine_sort d) {
            site(d.sortSymbol(), Kind.TYPE);
            for (org.smtlib.ISort.IParameter p : d.parameters()) site(p.symbol(), Kind.TYPE);
            sort(d.expression());
        } else if (cmd instanceof ICommand.Ideclare_datatypes d) {
            for (IExpr.ISortDeclaration sd : d.sortDeclarations()) site(sd.symbol(), Kind.TYPE);
            for (org.smtlib.ISort.IDatatype dt : d.datatypes()) datatype(dt);
        } else if (cmd instanceof ICommand.Ideclare_datatype d) {
            site(d.sortDeclaration().symbol(), Kind.TYPE);
            datatype(d.datatype());
        } else if (cmd instanceof ICommand.Idefine_fun f) {
            site(f.symbol(), f.parameters().isEmpty() ? Kind.CONSTANT : Kind.FUNCTION, f.resultSort());
            List<org.smtlib.ISort> args = new ArrayList<>();
            for (IExpr.IDeclaration d : f.parameters()) {
                site(d.parameter(), Kind.VARIABLE, d.sort());
                args.add(d.sort());
                sort(d.sort());
            }
            signature(f.symbol(), args, f.resultSort());
            sort(f.resultSort());
            walk(f.expression());
        } else if (cmd instanceof ICommand.Idefine_fun_rec f) {
            site(f.symbol(), f.parameters().isEmpty() ? Kind.CONSTANT : Kind.FUNCTION, f.resultSort());
            List<org.smtlib.ISort> args = new ArrayList<>();
            for (IExpr.IDeclaration d : f.parameters()) {
                site(d.parameter(), Kind.VARIABLE, d.sort());
                args.add(d.sort());
                sort(d.sort());
            }
            signature(f.symbol(), args, f.resultSort());
            sort(f.resultSort());
            walk(f.expression());
        } else if (cmd instanceof ICommand.Idefine_funs_rec f) {
            for (IExpr.IFunctionDeclaration d : f.declarations()) {
                site(d.symbol(), d.parameters().isEmpty() ? Kind.CONSTANT : Kind.FUNCTION, d.sort());
                List<org.smtlib.ISort> args = new ArrayList<>();
                for (IExpr.IDeclaration p : d.parameters()) {
                    site(p.parameter(), Kind.VARIABLE, p.sort());
                    args.add(p.sort());
                    sort(p.sort());
                }
                signature(d.symbol(), args, d.sort());
                sort(d.sort());
            }
            for (IExpr body : f.bodies()) walk(body);
        } else if (cmd instanceof ICommand.Iassert a) {
            walk(a.expr());
        } else if (cmd instanceof ICommand.Icheck_sat_assuming c) {
            for (IExpr e : c.terms()) walk(e);
        } else if (cmd instanceof ICommand.Iget_value g) {
            for (IExpr e : g.exprs()) walk(e);
        }
    }

    /** Records a datatype's constructors and selectors as sites, and the sort names of its selectors */
    private void datatype(org.smtlib.ISort.IDatatype dt) {
        // the par parameters, if any
        if (dt.symbols() != null) for (IExpr.ISymbol p : dt.symbols()) site(p, Kind.TYPE);
        for (IExpr.IConstructor c : dt.constructors()) {
            site(c.symbol(), c.selectors().isEmpty() ? Kind.CONSTANT : Kind.FUNCTION);
            for (IExpr.ISelector sel : c.selectors()) {
                site(sel.symbol(), Kind.FUNCTION);
                sort(sel.sort());
            }
        }
    }

    /** Records the sort names written in a sort expression, with the declarations they were linked to */
    private void sort(org.smtlib.ISort s) {
        if (s instanceof org.smtlib.ISort.IParameter p) {
            // a use of a sort parameter, linked to the parameter when parsed (#231); not the declaration itself
            IExpr.ISymbol written = p.symbol();
            if (written.declaration() != null && written.pos() != null && written.pos().source() == source) {
                occurrences.add(new Occurrence(written, PositionUtils.toRange(written.pos()),
                        written.declaration(), null, true, new SortTarget(siteRange(written.declaration()), null)));
            }
        } else if (s instanceof org.smtlib.ISort.IApplication a) {
            // an indexed sort, (_ BitVec 8), is recorded at its head symbol, with the family's link
            IExpr.IIdentifier written = a.family() instanceof IExpr.IParameterizedIdentifier p ? p.headSymbol() : a.family();
            if (written.pos() != null && written.pos().source() == source) {
                occurrences.add(new Occurrence(written, PositionUtils.toRange(written.pos()),
                        a.family().declaration(), null, true, sortTarget(a)));
            }
            for (org.smtlib.ISort p : a.parameters()) sort(p);
        }
    }

    /** Records the signature of a function the document declares or defines */
    private void signature(IExpr.IIdentifier name, List<org.smtlib.ISort> args, org.smtlib.ISort result) {
        if (args.isEmpty()) return;   // a constant: nothing to help with
        List<String> sig = new ArrayList<>();
        for (org.smtlib.ISort a : args) sig.add(printer.toString(a));
        sig.add(printer.toString(result));
        userSignatures.computeIfAbsent(printer.toString(name), k -> new ArrayList<>()).add(sig);
    }

    private void site(IExpr.IIdentifier id, Kind kind) {
        site(id, kind, null);
    }

    private void site(IExpr.IIdentifier id, Kind kind, org.smtlib.ISort sort) {
        kinds.put(id, kind);
        if (sort != null) siteSorts.put(id, sort);
        record(id, id);
    }

    /** The declaration of an identifier of this document, as type checking found it, or null */
    public IExpr.IIdentifier declarationOf(IExpr.IIdentifier id) {
        return links.get(id);
    }

    /** What the declaration declares, if it is a site in this document; else null */
    public Kind kind(IExpr.IIdentifier declaration) {
        return declaration == null ? null : kinds.get(declaration);
    }

    /** The identifiers recorded, in the order they were checked */
    public List<Occurrence> occurrences() {
        return occurrences;
    }

    /** Records the identifiers in the expression: binders as sites, others with their links */
    private void walk(IExpr e) {
        try {
            e.accept(new IVisitor.TreeVisitor<Void>() {
                @Override
                public Void visit(IExpr.ISymbol s) {
                    record(s, s.declaration());
                    return null;
                }

                @Override
                public Void visit(IExpr.IDeclaration d) throws IVisitor.VisitorException {
                    site(d.parameter(), Kind.VARIABLE, d.sort());
                    sort(d.sort());
                    return null;
                }

                @Override
                public Void visit(IExpr.IPattern p) throws IVisitor.VisitorException {
                    // the constructor links to its declaration (or, alone, may be a variable it binds)
                    IExpr.ISymbol c = p.constructor();
                    if (c.declaration() != null) record(c, c.declaration());
                    else site(c, Kind.VARIABLE);
                    for (IExpr.ISymbol v : p.params()) site(v, Kind.VARIABLE);
                    return null;
                }

                @Override
                public Void visit(IExpr.IAsIdentifier q) throws IVisitor.VisitorException {
                    q.head().accept(this);
                    sort(q.qualifier());
                    return null;
                }

                @Override
                public Void visit(IExpr.IFcnExpr t) throws IVisitor.VisitorException {
                    term(t);
                    return super.visit(t);
                }

                @Override
                public Void visit(IExpr.ILet t) throws IVisitor.VisitorException {
                    term(t);
                    return super.visit(t);
                }

                @Override
                public Void visit(IExpr.IForall t) throws IVisitor.VisitorException {
                    term(t);
                    return super.visit(t);
                }

                @Override
                public Void visit(IExpr.IExists t) throws IVisitor.VisitorException {
                    term(t);
                    return super.visit(t);
                }

                @Override
                public Void visit(IExpr.ILambda t) throws IVisitor.VisitorException {
                    term(t);
                    return super.visit(t);
                }

                @Override
                public Void visit(IExpr.IMatch t) throws IVisitor.VisitorException {
                    term(t);
                    return super.visit(t);
                }

                @Override
                public Void visit(IExpr.IAttributedExpr t) throws IVisitor.VisitorException {
                    term(t);
                    return super.visit(t);
                }

                @Override
                public Void visit(IExpr.INumeral t) {
                    term(t);
                    return null;
                }

                @Override
                public Void visit(IExpr.IDecimal t) {
                    term(t);
                    return null;
                }

                @Override
                public Void visit(IExpr.IStringLiteral t) {
                    term(t);
                    return null;
                }

                @Override
                public Void visit(IExpr.IHexLiteral t) {
                    term(t);
                    return null;
                }

                @Override
                public Void visit(IExpr.IBinaryLiteral t) {
                    term(t);
                    return null;
                }

                @Override
                public Void visit(IExpr.IBinding b) throws IVisitor.VisitorException {
                    site(b.parameter(), Kind.VARIABLE, b.expr().sort());
                    b.expr().accept(this);
                    return null;
                }
            });
        } catch (IVisitor.VisitorException ex) {
            ServerLog.serverLog("indexing symbols: " + ex);
        }
    }

    /** Records a term of this document whose sort type checking computed */
    private void term(IExpr t) {
        if (t.pos() == null || t.pos().source() != source || t.sort() == null) return;
        terms.add(new Term(PositionUtils.toRange(t.pos()), printer.toString(t.sort()), printer.toString(t),
                sortTarget(t.sort()), t));
    }

    /** The innermost term containing the position, or null */
    public Term termAt(Position p) {
        Term found = null;
        for (Term t : terms) {
            if (contains(t.range(), p) && (found == null || contains(found.range(), t.range().getStart())
                    && contains(found.range(), t.range().getEnd()))) {
                found = t;
            }
        }
        return found;
    }

    private void record(IExpr.IIdentifier id, IExpr.IIdentifier declaration) {
        if (id.pos() == null || id.pos().source() != source) return;
        if (declaration != null) links.put(id, declaration);
        org.smtlib.ISort s = id instanceof IExpr ex ? ex.sort() : null;
        boolean sortName = kinds.get(id) == Kind.TYPE;
        occurrences.add(new Occurrence(id, PositionUtils.toRange(id.pos()), declaration,
                s == null ? null : printer.toString(s), sortName,
                sortName ? new SortTarget(siteRange(declaration), null) : sortTarget(s != null ? s : siteSorts.get(id))));
    }

    /** Where the sort's head (a sort family or a sort parameter) is declared: in this document, or in a theory;
     *  an alias's expansion is not followed */
    private SortTarget sortTarget(org.smtlib.ISort s) {
        if (s instanceof org.smtlib.ISort.IApplication a) {
            // a sort built by type checking has its definition but no link on its name
            IExpr.IIdentifier d = a.family().declaration();
            if (d == null && a.definition() != null) d = a.definition().identifier();
            if (inDocument(d)) return new SortTarget(PositionUtils.toRange(d.pos()), null);
            if (d == null) return SortTarget.NONE;
            IExpr.IIdentifier f = a.family() instanceof IExpr.IParameterizedIdentifier pi ? pi.headSymbol() : a.family();
            String theory = theoryOf(d.pos());
            return new SortTarget(null, printer.toString(f) + (theory == null ? " is a theory sort" : " is a sort of " + theory));
        }
        if (s instanceof org.smtlib.ISort.IParameter p) return new SortTarget(siteRange(p.symbol().declaration()), null);
        return SortTarget.NONE;
    }

    /** "the theory T" (or "the logic L") for a position in a theory or logic file; null otherwise (a
     *  declaration built in code) */
    private static String theoryOf(org.smtlib.IPos pos) {
        if (pos == null || pos.source() == null) return null;
        java.util.regex.Matcher m = THEORY_NAME.matcher(pos.source().chars());
        return m.lookingAt() || m.find() ? "the " + m.group(1) + " " + m.group(2) : null;
    }

    /** For an identifier declared by a theory, not this document, a note saying so; else null */
    public String definitionNote(Occurrence o) {
        if (o.sortName()) return o.sortTarget().note();
        IExpr.IIdentifier d = o.declaration();
        if (d == null || inDocument(d)) return null;
        String theory = theoryOf(d.pos());
        return printer.toString(o.node()) + (theory == null ? " is a theory symbol" : " is a symbol of " + theory);
    }

    private Range siteRange(IExpr.IIdentifier declaration) {
        return inDocument(declaration) ? PositionUtils.toRange(declaration.pos()) : null;
    }

    /** The names theory files use to give the sorts of literals; not symbols a term can use */
    private static final java.util.Set<String> LITERAL_PLACEHOLDERS = java.util.Set.of(
            org.smtlib.sexpr.Utils.NUMERAL, org.smtlib.sexpr.Utils.DECIMAL, org.smtlib.sexpr.Utils.STRING,
            org.smtlib.sexpr.Utils.BINARY, org.smtlib.sexpr.Utils.HEXADECIMAL);

    /** Records the theory symbols in the symbol table at the end of checking: those not declared in
     *  this document */
    void addTheorySymbols(org.smtlib.SymbolTable table) {
        java.util.SortedSet<String> names = new java.util.TreeSet<>();
        java.util.Map<String, List<List<String>>> sigs = new java.util.HashMap<>();
        java.util.Map<String, List<org.smtlib.IPos>> positions = new java.util.HashMap<>();
        java.util.SortedSet<String> sorts = new java.util.TreeSet<>();
        for (var it = table.iterator(); it.hasNext();) {
            org.smtlib.SymbolTable.Entry e = it.next();
            if (e.name.pos() != null) {
                // argument sorts then the result sort, for signature help
                List<String> sig = new ArrayList<>();
                for (org.smtlib.ISort s : e.sort.argSorts()) sig.add(printer.toString(s));
                sig.add(printer.toString(e.sort.resultSort()));
                sigs.computeIfAbsent(printer.toString(e.name), k -> new ArrayList<>()).add(sig);
            }
            // declared in this document, or a placeholder built in code (e.g. NUMERAL), not from a theory file
            if (e.name.pos() == null || e.name.pos().source() == source) continue;
            for (org.smtlib.ISort s : e.sort.argSorts()) theorySort(s, sorts);
            theorySort(e.sort.resultSort(), sorts);
            if (LITERAL_PLACEHOLDERS.contains(printer.toString(e.name))) continue;
            names.add(printer.toString(e.name));
            positions.computeIfAbsent(printer.toString(e.name), k -> new ArrayList<>()).add(e.name.pos());
        }
        theorySymbols = names;
        theoryPositions = positions;
        // the sort families SymbolTable.lookupSort builds in code
        if (table.bitVectorTheorySet) sorts.add(org.smtlib.Utils.BITVEC);
        if (table.floatingPointTheorySet) {
            sorts.addAll(List.of(org.smtlib.Utils.FLOATINGPOINT, "Float16", "Float32", "Float64", "Float128"));
        }
        theorySorts = sorts;
        signatures = sigs;
    }

    /** The signatures of the named function (argument sorts, then result sort), at the end of checking */
    public List<List<String>> signatures(String name) {
        List<List<String>> user = userSignatures.get(name);
        return user != null ? user : signatures.getOrDefault(name, List.of());
    }

    private static final java.util.regex.Pattern THEORY_NAME =
            java.util.regex.Pattern.compile("\\(\\s*(theory|logic)\\s+([^\\s()]+)");

    /** Markdown documenting a theory symbol: for each theory (or logic) file that declares it, the file's name
     *  and the lines that declare it, as written there (attributes and comments kept); null if the name
     *  is not a theory symbol */
    public String theoryDocumentation(String name) {
        List<org.smtlib.IPos> positions = theoryPositions.get(name);
        if (positions == null) return null;
        java.util.Map<String, java.util.Set<String>> byTheory = new java.util.LinkedHashMap<>();
        for (org.smtlib.IPos p : positions) {
            ISource src = p.source();
            if (src == null) continue;
            java.util.regex.Matcher m = THEORY_NAME.matcher(src.chars());
            String theory = m.lookingAt() || m.find() ? m.group(1) + " " + m.group(2) : String.valueOf(src.location());
            byTheory.computeIfAbsent(theory, k -> new java.util.LinkedHashSet<>()).add(src.textLine(p.charStart()).strip());
        }
        StringBuilder sb = new StringBuilder();
        for (var e : byTheory.entrySet()) {
            if (sb.length() > 0) sb.append("\n\n");
            sb.append('*').append(e.getKey()).append("*\n\n```smt2\n");
            for (String line : e.getValue()) sb.append(line).append('\n');
            sb.append("```");
        }
        return sb.toString();
    }

    /** Adds the names of the sort families in the sort (a family indexed, (_ BitVec m), by its head) */
    private void theorySort(org.smtlib.ISort s, java.util.Set<String> names) {
        if (!(s instanceof org.smtlib.ISort.IApplication a)) return;
        IExpr.IIdentifier f = a.family() instanceof IExpr.IParameterizedIdentifier pi ? pi.headSymbol() : a.family();
        names.add(printer.toString(f));
        for (org.smtlib.ISort arg : a.parameters()) theorySort(arg, names);
    }

    /** The sort names of the logic's theories */
    public java.util.SortedSet<String> theorySorts() {
        return theorySorts;
    }

    /** The names of the logic's functions and constants */
    public java.util.SortedSet<String> theorySymbols() {
        return theorySymbols;
    }

    /** The identifier at the position, or null */
    public Occurrence at(Position p) {
        for (Occurrence o : occurrences) {
            if (contains(o.range(), p)) return o;
        }
        return null;
    }

    /** Whether the declaration is in this document (not a theory's) */
    public boolean inDocument(IExpr.IIdentifier declaration) {
        return declaration != null && declaration.pos() != null && declaration.pos().source() == source;
    }

    /** The range of the occurrence's declaration in this document, or null */
    public Range definition(Occurrence o) {
        return inDocument(o.declaration()) ? PositionUtils.toRange(o.declaration().pos()) : null;
    }

    /** Where the sort of the identifier, or else of the innermost term, at the position is declared; on a
     *  sort name, that sort */
    public SortTarget typeDefinition(Position p) {
        Occurrence o = at(p);
        if (o != null && o.sortTarget().range() == null && o.sortTarget().note() == null && o.node() == o.declaration()) {
            // a site with no declared sort (a match pattern's variable): the sort of a use of it
            for (Occurrence x : occurrences) {
                if (x.declaration() == o.node() && (x.sortTarget().range() != null || x.sortTarget().note() != null)) {
                    return x.sortTarget();
                }
            }
        }
        if (o != null) return o.sortTarget();
        Term t = termAt(p);
        return t == null ? SortTarget.NONE : t.sortTarget();
    }

    /** The ranges of every occurrence with the same declaration as o (the declaration's own included if
     *  asked and in this document), in document order; empty if o is not linked */
    public List<Range> references(Occurrence o, boolean includeDeclaration) {
        List<Range> list = new ArrayList<>();
        IExpr.IIdentifier key = o.declaration();
        if (key == null) return list;
        for (Occurrence x : occurrences) {
            if (x.declaration() != key) continue;
            if (x.node() == key && !includeDeclaration) continue;
            if (!list.contains(x.range())) list.add(x.range());
        }
        if (includeDeclaration && inDocument(key)) {
            Range r = PositionUtils.toRange(key.pos());
            if (!list.contains(r)) list.add(0, r);
        }
        list.sort((a, b) -> a.getStart().getLine() != b.getStart().getLine()
                ? Integer.compare(a.getStart().getLine(), b.getStart().getLine())
                : Integer.compare(a.getStart().getCharacter(), b.getStart().getCharacter()));
        return list;
    }

    static boolean contains(Range r, Position p) {
        Position s = r.getStart();
        Position e = r.getEnd();
        if (p.getLine() < s.getLine() || p.getLine() > e.getLine()) return false;
        if (p.getLine() == s.getLine() && p.getCharacter() < s.getCharacter()) return false;
        return !(p.getLine() == e.getLine() && p.getCharacter() > e.getCharacter());
    }
}
