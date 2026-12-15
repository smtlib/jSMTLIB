/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import org.smtlib.impl.Require;
import java.io.IOException;

import java.util.List;

import org.smtlib.ICommand.Icheck_sat_assuming;
import org.smtlib.IParser.ParserException;
import org.smtlib.IExpr;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.IVisitor;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.Parser;

/** Implements the check-sat-assuming command */
public class C_check_sat_assuming extends Command implements Icheck_sat_assuming {
    /** Creates a check-sat-assuming command with the given assumption terms. */
    public C_check_sat_assuming(List<IExpr> terms) {
        this.terms = Require.elements(terms, "the assumptions");
    }

    /** Parses the arguments of the command, producing a new command instance */
    static public C_check_sat_assuming parse(Parser p) throws IOException, ParserException {
        // Not p.parseListTerms(p): that shared default hard-codes allowEmpty=false, which
        // is right for get-value's ( <term>+ ) grammar but wrong here -- check-sat-assuming's
        // own grammar is ( <prop_literal>* ), zero or more, equivalent to a plain check-sat
        // when empty.
        List<IExpr> list = p.parseList(p::parseExpr, "term", true);
        return new C_check_sat_assuming(list);
    }

    /** The boolean-sorted terms to assume. */
    protected List<IExpr> terms;

    /** The command name */
    public static final String commandName = "check-sat-assuming";

    /** The command name */
    @Override
    public String commandName() { return commandName; }

    /** Returns the boolean-sorted terms to assume. */
    @Override
    public List<IExpr> terms() { return terms; }

    @Override
    public IResponse execute(ISolver solver) {
        return solver.check_sat_assuming(terms().toArray(new IExpr[0]));
    }

    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
