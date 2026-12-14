package org.smtlib.lsp;

import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.ISort;
import org.smtlib.IVisitor;
import org.smtlib.SymbolTable;
import org.smtlib.TypeChecker;
import org.smtlib.command.C_declare_fun;
import org.smtlib.sexpr.ErrorCommand;
import org.smtlib.sexpr.ILexToken;

import java.util.ArrayList;
import java.util.List;

/**
 * A declaration that failed still declares its name when its header (name, argument sorts, result sort) is
 * understood, so that later uses are checked against its signature rather than each reported as an unknown
 * symbol (#262). The header is read from the failed command, or, if it did not parse, from the partly parsed
 * nodes of its ErrorCommand. CLI checking is unchanged: there a failed command has no effect.
 */
final class FailedDeclarations {

    private FailedDeclarations() {}

    /** The header of a failed declare-fun, declare-const, define-fun, define-fun-rec or define-const, as a
     *  declare-fun of the same name and signature (holding the command's own nodes); null if there is none */
    static C_declare_fun header(ICommand cmd) {
        if (cmd instanceof ICommand.Ideclare_fun f) {
            return f.parameters() == null ? new C_declare_fun(f.symbol(), f.argSorts(), f.resultSort()) : null;
        } else if (cmd instanceof ICommand.Ideclare_const c) {
            return new C_declare_fun(c.symbol(), List.of(), c.resultSort());
        } else if (cmd instanceof ICommand.Idefine_fun f) {
            return new C_declare_fun(f.symbol(), sorts(f.parameters()), f.resultSort());
        } else if (cmd instanceof ICommand.Idefine_fun_rec f) {
            return new C_declare_fun(f.symbol(), sorts(f.parameters()), f.resultSort());
        } else if (cmd instanceof ErrorCommand e) {
            return header(e.sourceElements());
        }
        return null;
    }

    private static List<ISort> sorts(List<IExpr.IDeclaration> parameters) {
        List<ISort> sorts = new ArrayList<>();
        for (IExpr.IDeclaration d : parameters) sorts.add(d.sort());
        return sorts;
    }

    /** The header in the tokens and nodes of input that did not parse: "(" command-name name, then
     *  "(" sort* ")" sort for declare-fun, "(" declaration* ")" sort for define-fun and define-fun-rec,
     *  or a sort for declare-const and define-const */
    private static C_declare_fun header(List<Object> elements) {
        if (elements.size() < 4 || !isLP(elements.get(0))
                || !(elements.get(1) instanceof IExpr.ISymbol command)
                || !(elements.get(2) instanceof IExpr.ISymbol name)) {
            return null;
        }
        int i = 3;
        List<ISort> args = new ArrayList<>();
        switch (command.value()) {
            case "declare-const", "define-const" -> { }
            case "declare-fun", "define-fun", "define-fun-rec" -> {
                boolean declare = command.value().equals("declare-fun");
                if (!isLP(elements.get(i++))) return null;
                while (i < elements.size() && !isRP(elements.get(i))) {
                    Object o = elements.get(i++);
                    if (declare && o instanceof ISort s) args.add(s);
                    else if (!declare && o instanceof IExpr.IDeclaration d) args.add(d.sort());
                    else return null;
                }
                i++;
            }
            default -> { return null; }
        }
        return i < elements.size() && elements.get(i) instanceof ISort result
                ? new C_declare_fun(name, args, result) : null;
    }

    private static boolean isLP(Object o) {
        return o instanceof ILexToken t && t.isLP();
    }

    private static boolean isRP(Object o) {
        return o instanceof ILexToken t && t.isRP();
    }

    /** Declares the header's name in the table with its signature, if its sorts are known and the name is
     *  not already declared; returns whether it did. The logic's restrictions on declarations are not
     *  applied: the failed command has reported its error. */
    static boolean declare(SymbolTable symTable, C_declare_fun header) {
        TypeChecker checker = new TypeChecker(symTable);
        ISort[] args = new ISort[header.argSorts().size()];
        ISort result;
        try {
            for (int i = 0; i < args.length; i++) {
                args[i] = header.argSorts().get(i).accept(checker);
                if (args[i] == null) return false;
            }
            result = header.resultSort().accept(checker);
        } catch (IVisitor.VisitorException e) {
            return false;
        }
        if (result == null || !checker.result.isEmpty()) return false;
        ISort.IFcnSort sort = symTable.smtConfig.sortFactory.createFcnSort(args, result);
        return symTable.add(new SymbolTable.Entry(header.symbol(), sort, null, null), false, false);
    }
}
