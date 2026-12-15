package org.smtlib.lsp;

import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.ISort;
import org.smtlib.IVisitor;
import org.smtlib.SMT;
import org.smtlib.SymbolTable;
import org.smtlib.TypeChecker;
import org.smtlib.command.C_declare_fun;
import org.smtlib.command.C_declare_sort;
import org.smtlib.command.C_declare_sort_parameter;
import org.smtlib.sexpr.ErrorCommand;
import org.smtlib.sexpr.ILexToken;
import org.smtlib.solvers.Solver_test;

import java.util.ArrayList;
import java.util.List;

/**
 * A declaration that failed still declares as much as is understood of it, so that later uses are checked
 * against it rather than each reported as an unknown symbol (#262): a function's name with its signature, a
 * sort's name with its arity (a defined sort becomes an uninterpreted one), a datatype's sort with those of
 * its constructors whose sorts resolve. What is declared is read from the failed command, or, if it did not
 * parse, from the partly parsed nodes of its ErrorCommand. Nothing already declared is redeclared. The logic's
 * restrictions on declarations are not applied: the failed command has reported its error. CLI checking is
 * unchanged: there a failed command has no effect.
 */
final class FailedDeclarations {

    private FailedDeclarations() {}

    /** Declares what is understood of a failed command; returns commands holding what was declared, for the
     *  symbol index */
    static List<ICommand> declare(Solver_test solver, boolean global, ICommand cmd) {
        List<ICommand> declared = new ArrayList<>();
        SymbolTable symTable = solver.symbolTable();
        SMT.Configuration config = symTable.smtConfig;
        if (cmd instanceof ICommand.Idefine_funs_rec f) {
            for (IExpr.IFunctionDeclaration d : f.declarations()) {
                function(symTable, global, new C_declare_fun(d.symbol(), sorts(d.parameters()), d.sort()), declared);
            }
        } else if (cmd instanceof ICommand.Ideclare_sort d) {
            sort(symTable, global, d.sortSymbol(), d.arity(), declared);
        } else if (cmd instanceof ICommand.Ideclare_sort_parameter d) {
            sortParameter(symTable, global, d.sortSymbol(), declared);
        } else if (cmd instanceof ICommand.Idefine_sort d) {
            sort(symTable, global, d.sortSymbol(), config.exprFactory.numeral(d.parameters().size()), declared);
        } else if (cmd instanceof ICommand.Ideclare_datatypes d) {
            datatypes(solver, d.sortDeclarations(), d.datatypes(), declared);
        } else if (cmd instanceof ICommand.Ideclare_datatype d) {
            datatypes(solver, List.of(d.sortDeclaration()), List.of(d.datatype()), declared);
        } else if (cmd instanceof ErrorCommand e) {
            new Elements(e.elements()).declare(solver, global, declared);
        } else {
            C_declare_fun header = header(cmd);
            if (header != null) function(symTable, global, header, declared);
        }
        return declared;
    }

    /** The header of a declare-fun, declare-const, define-fun, define-fun-rec or define-const, as a
     *  declare-fun of the same name and signature (holding the command's own nodes); null if there is none */
    private static C_declare_fun header(ICommand cmd) {
        if (cmd instanceof ICommand.Ideclare_fun f) {
            return new C_declare_fun(f.symbol(), f.argSorts(), f.resultSort(), f.attributes(), f.parameters());
        } else if (cmd instanceof ICommand.Ideclare_const c) {
            return new C_declare_fun(c.symbol(), List.of(), c.resultSort());
        } else if (cmd instanceof ICommand.Idefine_fun f) {
            return new C_declare_fun(f.symbol(), sorts(f.parameters()), f.resultSort());
        } else if (cmd instanceof ICommand.Idefine_fun_rec f) {
            return new C_declare_fun(f.symbol(), sorts(f.parameters()), f.resultSort());
        }
        return null;
    }

    private static List<ISort> sorts(List<IExpr.IDeclaration> parameters) {
        List<ISort> sorts = new ArrayList<>();
        for (IExpr.IDeclaration d : parameters) sorts.add(d.sort());
        return sorts;
    }

    /** Declares the header's name with its signature, if its sorts are known and the name is not already
     *  declared; a par declaration is declared as an overload, as Solver_test declares it */
    private static void function(SymbolTable symTable, boolean global, C_declare_fun header, List<ICommand> declared) {
        SymbolTable.Entry entry = entry(symTable, header);
        if (entry != null && symTable.add(entry, global, header.parameters() != null)) declared.add(header);
    }

    /** The header's symbol table entry, or null if its sorts are not all known */
    private static SymbolTable.Entry entry(SymbolTable symTable, C_declare_fun header) {
        List<ISort.IParameter> params = header.parameters();
        symTable.push();
        try {
            if (params != null) {
                for (ISort.IParameter p : params) if (!symTable.addSortParameter(p, false)) return null;
            }
            TypeChecker checker = new TypeChecker(symTable);
            ISort[] args = new ISort[header.argSorts().size()];
            for (int i = 0; i < args.length; i++) {
                args[i] = header.argSorts().get(i).accept(checker);
                if (args[i] == null) return null;
            }
            ISort result = header.resultSort().accept(checker);
            if (result == null || !checker.result.isEmpty()) return null;
            ISort.IFcnSort sort = symTable.smtConfig.sortFactory.createFcnSort(args, result);
            SymbolTable.Entry entry = new SymbolTable.Entry(header.symbol(), sort, header.attributes(), params);
            return symTable.checkAttributes(entry) == null ? entry : new SymbolTable.Entry(header.symbol(), sort, null, params);
        } catch (IVisitor.VisitorException e) {
            return null;
        } finally {
            symTable.pop();
        }
    }

    /** Declares a sort parameter, if the name is not already a sort */
    private static void sortParameter(SymbolTable symTable, boolean global, IExpr.ISymbol name, List<ICommand> declared) {
        if (symTable.lookupSort(name) == null && symTable.addSortParameter(name, global)) {
            declared.add(new C_declare_sort_parameter(name));
        }
    }

    /** Declares an uninterpreted sort, if the name is not already a sort */
    private static void sort(SymbolTable symTable, boolean global, IExpr.ISymbol name, IExpr.INumeral arity,
            List<ICommand> declared) {
        if (symTable.addSortDefinition(name, arity, null, global)) declared.add(new C_declare_sort(name, arity));
    }

    private static void datatypes(Solver_test solver, List<IExpr.ISortDeclaration> sortDecls,
            List<ISort.IDatatype> datatypes, List<ICommand> declared) {
        declared.addAll(solver.declareDatatypesBestEffort(sortDecls, datatypes));
    }

    /**
     * The tokens and nodes of a command that did not parse, read as far as they make sense. A part in error
     * is a "(" followed by the tokens and complete nodes it holds, up to its ")", so it can be skipped.
     */
    private static final class Elements {
        final List<Object> elements;
        int i;

        Elements(List<Object> elements) {
            this.elements = elements;
        }

        Object peek() {
            return i < elements.size() ? elements.get(i) : null;
        }

        boolean lp() {
            if (!(peek() instanceof ILexToken t && t.isLP())) return false;
            i++;
            return true;
        }

        boolean rp() {
            if (!(peek() instanceof ILexToken t && t.isRP())) return false;
            i++;
            return true;
        }

        IExpr.ISymbol symbol() {
            if (!(peek() instanceof IExpr.ISymbol s)) return null;
            i++;
            return s;
        }

        IExpr.INumeral numeral() {
            if (!(peek() instanceof IExpr.INumeral n)) return null;
            i++;
            return n;
        }

        /** Skips one element: a "(" with all it holds, up to its ")", or any other token or node */
        void skip() {
            int depth = 0;
            do {
                if (lp()) depth++;
                else if (rp()) depth--;
                else i++;
            } while (depth > 0 && i < elements.size());
        }

        /** Declares what the elements give: "(" command-name, then the command's arguments */
        void declare(Solver_test solver, boolean global, List<ICommand> declared) {
            SymbolTable symTable = solver.symbolTable();
            SMT.Configuration config = symTable.smtConfig;
            IExpr.ISymbol command;
            if (!lp() || (command = symbol()) == null) return;
            switch (command.value()) {
                case "declare-const", "define-const", "declare-fun", "define-fun", "define-fun-rec" -> {
                    C_declare_fun header = readHeader(command.value(), config);
                    if (header != null) function(symTable, global, header, declared);
                }
                case "define-funs-rec" -> {
                    if (!lp()) return;
                    while (peek() instanceof IExpr.IFunctionDeclaration d) {
                        i++;
                        function(symTable, global, new C_declare_fun(d.symbol(), sorts(d.parameters()), d.sort()), declared);
                    }
                }
                case "declare-sort-parameter" -> {
                    IExpr.ISymbol name = symbol();
                    if (name != null) sortParameter(symTable, global, name, declared);
                }
                case "declare-sort" -> {
                    IExpr.ISymbol name = symbol();
                    if (name == null) return;
                    IExpr.INumeral arity = numeral();
                    sort(symTable, global, name, arity != null ? arity : config.exprFactory.numeral(0), declared);
                }
                case "define-sort" -> {
                    IExpr.ISymbol name = symbol();
                    if (name == null) return;
                    int arity = 0;
                    if (lp()) {
                        while (symbol() != null) arity++;
                    }
                    sort(symTable, global, name, config.exprFactory.numeral(arity), declared);
                }
                case "declare-datatype" -> {
                    IExpr.ISymbol name = symbol();
                    if (name == null) return;
                    ISort.IDatatype dt = readDatatype(config);
                    int arity = lastParams == null ? 0 : lastParams.size();
                    datatypes(solver, List.of(config.exprFactory.sortDeclaration(name, config.exprFactory.numeral(arity))),
                            dt == null ? List.of() : List.of(dt), declared);
                }
                case "declare-datatypes" -> {
                    if (!lp()) return;
                    List<IExpr.ISortDeclaration> sortDecls = new ArrayList<>();
                    while (true) {
                        // a sort declaration is a node when it parsed, else its tokens
                        if (peek() instanceof IExpr.ISortDeclaration sd) {
                            i++;
                            sortDecls.add(sd);
                            continue;
                        }
                        if (!lp()) break;
                        IExpr.ISymbol name = symbol();
                        IExpr.INumeral arity = numeral();
                        if (name == null || arity == null || !rp()) break;
                        sortDecls.add(config.exprFactory.sortDeclaration(name, arity));
                    }
                    List<ISort.IDatatype> dts = new ArrayList<>();
                    if (rp() && lp()) {
                        ISort.IDatatype dt;
                        while (dts.size() < sortDecls.size() && (dt = readDatatype(config)) != null) dts.add(dt);
                    }
                    if (!sortDecls.isEmpty()) datatypes(solver, sortDecls, dts, declared);
                }
                default -> { }
            }
        }

        /** The header after the command name: name, then "(" sort* ")" sort for declare-fun, "(" declaration* ")"
         *  sort for define-fun and define-fun-rec, or a sort for declare-const and define-const */
        C_declare_fun readHeader(String command, SMT.Configuration config) {
            IExpr.ISymbol name = symbol();
            if (name == null) return null;
            if (command.equals("declare-fun") && name.value().equals("par")) return readParHeader(config);
            List<ISort> args = new ArrayList<>();
            if (!command.equals("declare-const") && !command.equals("define-const")) {
                boolean declare = command.equals("declare-fun");
                if (!lp()) return null;
                while (!rp()) {
                    Object o = peek();
                    if (declare && o instanceof ISort s) args.add(s);
                    else if (!declare && o instanceof IExpr.IDeclaration d) args.add(d.sort());
                    else return null;
                    i++;
                }
            }
            return peek() instanceof ISort result ? new C_declare_fun(name, args, result) : null;
        }

        /** After "declare-fun par": "(" symbol+ ")" "(" name sort+, the last sort being the result */
        C_declare_fun readParHeader(SMT.Configuration config) {
            List<ISort.IParameter> params = new ArrayList<>();
            if (!lp()) return null;
            IExpr.ISymbol p;
            while ((p = symbol()) != null) params.add(config.sortFactory.createSortParameter(p));
            IExpr.ISymbol name;
            if (params.isEmpty() || !rp() || !lp() || (name = symbol()) == null) return null;
            List<ISort> sorts = new ArrayList<>();
            ISort sort;
            while ((sort = readSort(config)) != null) sorts.add(sort);
            if (sorts.isEmpty()) return null;
            ISort result = sorts.remove(sorts.size() - 1);
            return new C_declare_fun(name, sorts, result, null, params);
        }

        /** A constructor: a node, or (after the point of a parse error) the tokens "(" symbol ("(" symbol
         *  sort ")")* ")"; null, reading nothing, if there is none */
        IExpr.IConstructor readConstructor(SMT.Configuration config) {
            if (peek() instanceof IExpr.IConstructor c) {
                i++;
                return c;
            }
            int start = i;
            IExpr.ISymbol name;
            if (lp() && (name = symbol()) != null) {
                List<IExpr.ISelector> selectors = new ArrayList<>();
                while (true) {
                    if (rp()) return config.exprFactory.constructor(name, selectors);
                    IExpr.ISymbol sel;
                    ISort sort;
                    if (!lp() || (sel = symbol()) == null || (sort = readSort(config)) == null || !rp()) break;
                    selectors.add(config.exprFactory.selector(sel, sort));
                }
            }
            i = start;
            return null;
        }

        /** A sort: a node, or the tokens of one (an identifier, or "(" identifier sort+ ")"); null, reading
         *  nothing, if there is none */
        ISort readSort(SMT.Configuration config) {
            if (peek() instanceof ISort s) {
                i++;
                return s;
            }
            int start = i;
            IExpr.IIdentifier id = readIdentifier(config);
            if (id != null) return config.sortFactory.createSortExpression(id);
            if (lp() && (id = readIdentifier(config)) != null) {
                List<ISort> args = new ArrayList<>();
                ISort arg;
                while ((arg = readSort(config)) != null) args.add(arg);
                if (!args.isEmpty() && rp()) return config.sortFactory.createSortExpression(id, args);
            }
            i = start;
            return null;
        }

        /** An identifier: a symbol, or "(" "_" symbol index+ ")"; null, reading nothing, if there is none */
        IExpr.IIdentifier readIdentifier(SMT.Configuration config) {
            IExpr.ISymbol s = symbol();
            if (s != null) return s;
            int start = i;
            IExpr.ISymbol head;
            if (lp() && symbol() instanceof IExpr.ISymbol u && u.value().equals("_") && (head = symbol()) != null) {
                List<IExpr.IIndex> indices = new ArrayList<>();
                while (peek() instanceof IExpr.IIndex x) {
                    indices.add(x);
                    i++;
                }
                if (!indices.isEmpty() && rp()) return config.exprFactory.id(head, indices);
            }
            i = start;
            return null;
        }

        /** The sort parameters of the datatype last read by readDatatype, even if it gave null; null if none */
        /*@Nullable*/ List<IExpr.ISymbol> lastParams;

        /** A datatype with its complete constructors, skipping those in error: "(" constructor* ")" or
         *  "(" par "(" symbol* ")" "(" constructor* ")" ")"; null if it does not begin as one or no constructor
         *  of it is understood */
        ISort.IDatatype readDatatype(SMT.Configuration config) {
            lastParams = null;
            // a datatype is a node when it parsed, else its tokens
            if (peek() instanceof ISort.IDatatype dt) {
                i++;
                lastParams = dt.symbols();
                return dt;
            }
            if (!lp()) return null;
            List<IExpr.ISymbol> params = null;
            if (peek() instanceof IExpr.ISymbol par && par.value().equals("par")) {
                i++;
                params = new ArrayList<>();
                lastParams = params;
                if (lp()) {
                    IExpr.ISymbol p;
                    while ((p = symbol()) != null) params.add(p);
                    rp();
                }
                if (!lp()) return null;
            }
            List<IExpr.IConstructor> constructors = new ArrayList<>();
            while (peek() != null && !rp()) {
                IExpr.IConstructor c = readConstructor(config);
                if (c != null) constructors.add(c);
                else skip();
            }
            if (params != null) rp();
            // none understood: no datatype, so its sort is declared as a plain sort
            return constructors.isEmpty() ? null : config.exprFactory.datatype(constructors, params);
        }
    }
}
