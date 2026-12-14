package org.smtlib.test.example;

import java.io.IOException;
import java.util.ArrayList;
import java.util.List;

import org.smtlib.IExpr;
import org.smtlib.IParser.ParserException;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.IVisitor;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.Parser;
import org.smtlib.sexpr.Printer;

/** A user-supplied command, (assert-all e1 e2 ...): asserts each expression in turn,
 *  stopping at the first that is not accepted. It is the example of the User Guide's
 *  section on adding a command. */
public class C_assert_all extends Command {

    /** The command name */
    public static final String commandName = "assert-all";

    @Override
    public String commandName() { return commandName; }

    /** The expressions to assert */
    private final List<IExpr> exprs;

    /** Constructs the command for the given expressions */
    public C_assert_all(List<IExpr> exprs) { this.exprs = exprs; }

    /** Returns the expressions to assert */
    public List<IExpr> exprs() { return exprs; }

    /** Parses the arguments, after the command name: the parser checks the closing
     *  parenthesis. On an error, logs it and returns null. */
    public static C_assert_all parse(Parser p) throws IOException, ParserException {
        List<IExpr> exprs = new ArrayList<>();
        while (!p.isRP()) {
            IExpr e = p.parseExpr();
            if (e == null) return null; // parseExpr has logged the error
            exprs.add(e);
        }
        return new C_assert_all(exprs);
    }

    /** Asserts each expression; answers with the first response that is not success */
    @Override
    public IResponse execute(ISolver solver) {
        for (IExpr e : exprs) {
            IResponse r = solver.assertExpr(e);
            if (!r.isOK()) return r;
        }
        return solver.smt().responseFactory.success();
    }

    /** Prints the arguments; Command.write adds the name and the parentheses */
    @Override
    public void writeArgs(Printer p) throws IOException, IVisitor.VisitorException {
        for (IExpr e : exprs) {
            p.writer().append(" ");
            e.accept(p);
        }
    }

    /** A command that IVisitor does not know is visited as an ICommand */
    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
