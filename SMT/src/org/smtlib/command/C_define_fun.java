/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import org.smtlib.impl.Require;
import java.io.IOException;

import java.util.List;

import org.smtlib.ICommand.Idefine_fun;
import org.smtlib.*;
import org.smtlib.IExpr.IDeclaration;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.IParser.ParserException;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.Parser;

/** Implements the define-fun command */
public class C_define_fun extends Command implements Idefine_fun {
    /** The command name */
    public static final String commandName = "define-fun";
    /** The command name */
    @Override
    public String commandName() { return commandName; }

    /** The name of the function being defined */
    protected ISymbol fcnName;
    /** The sorts of the arguments of the function being defined */
    protected List<IDeclaration> args;
    /** The sort of the result */
    protected ISort resultSort;
    /** The defining expression for the function */
    protected IExpr expression;

    /** The name of the function being defined */
    @Override
    public ISymbol symbol() { return fcnName; }
    /** The sorts of the arguments of the function being defined */
    @Override
    public List<IDeclaration> parameters() { return args; };
    /** The result sort */
    @Override
    public ISort resultSort() { return resultSort; }
    /** The defining expression for the function */
    @Override
    public IExpr expression() { return expression; }

    // TypeChecker.checkFcn() already checks the body's sort against resultSort -- called
    // from Solver_test.define_fun()/Solver_simplify's override, not centralized in
    // TypeChecker.validate() (the pre-dispatch pass, run for the test solver and, with
    // --typecheck, real solvers). That's deliberate: real solver adapters intentionally don't duplicate a
    // semantic check the real solver already performs and reports itself (see #46/#53),
    // so this check staying test/simplify-only, rather than moving into validate(), matches
    // that pattern instead of being a gap. See issue #40.

    /** Constructs a command instance */
    public C_define_fun(ISymbol id, List<IDeclaration> declarations, ISort resultSort, IExpr expr) {
        this.fcnName = Require.nonNull(id, "the function");
        this.args = Require.elements(declarations, "the parameters");
        this.resultSort = Require.nonNull(resultSort, "the result sort");
        this.expression = Require.nonNull(expr, "the body");
    }

    /** Parses the command arguments and creates a command instance */
    static public C_define_fun parse(Parser p) throws IOException, ParserException {
        ISymbol name = p.parseSymbol();
        List<IDeclaration> list = p.parseList(p::parseDeclaration, "declaration", true);
        ISort resultSort = p.parseSort(null);
        IExpr expr = p.parseExpr();
        return new C_define_fun(name,list,resultSort,expr);
    }

    @Override
    public IResponse execute(ISolver solver) {
        return solver.define_fun(this);
    }

    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
