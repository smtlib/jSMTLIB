/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import org.smtlib.impl.Require;
import java.io.IOException;

import java.util.List;

import org.smtlib.ICommand.Iget_value;
import org.smtlib.IExpr;
import org.smtlib.IParser.ParserException;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.IVisitor;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.Parser;

/** Implements the get-value command */
public class C_get_value extends Command implements Iget_value {

    /** The command name */
    public static final String commandName = "get-value";
    /** The command name */
    @Override
    public String commandName() { return commandName; }

    /** The terms whose values are to be gotten */
    protected List<IExpr> terms;

    /** The terms whose values are to be gotten */
    @Override
    public List<IExpr> exprs() { return terms; }

    /** The error for a get-value with no terms, which the grammar forbids (#174) */
    public static final String NO_TERMS = "A get-value command must have at least one term";

    /** Constructs a command instance; throws IllegalArgumentException if terms is empty */
    public C_get_value(List<IExpr> terms) {
        if (Require.elements(terms, "the terms").isEmpty()) throw new IllegalArgumentException(NO_TERMS);
        this.terms = terms;
    }

    /** Parses the command, producing a new command instance */
    static public C_get_value parse(Parser p) throws IOException, ParserException {
        List<IExpr> list = p.parseListTerms(p);
        return new C_get_value(list);
    }


    @Override
    public IResponse execute(ISolver solver) {
        return solver.get_value(exprs().toArray(new IExpr[exprs().size()]));
    }

    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
