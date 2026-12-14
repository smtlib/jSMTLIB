/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import org.smtlib.impl.Require;
import java.io.IOException;

import java.util.List;

import org.smtlib.ICommand.Idefine_funs_rec;
import org.smtlib.*;
import org.smtlib.IExpr.IFunctionDeclaration;
import org.smtlib.IParser.ParserException;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.Parser;

/** Implements the define-funs-rec command */
public class C_define_funs_rec extends Command implements Idefine_funs_rec {
    /** The command name */
    public static final String commandName = "define-funs-rec";
    /** The command name */
    @Override
    public String commandName() { return commandName; }

    /** The list of function declarations (name, parameters, result sort) */
    protected List<IFunctionDeclaration> declarations;
    /** The list of defining bodies, one per declaration */
    protected List<IExpr> bodies;

    @Override
    public List<IFunctionDeclaration> declarations() { return declarations; }
    @Override
    public List<IExpr> bodies() { return bodies; }

    /** Constructs a command instance */
    public C_define_funs_rec(List<IFunctionDeclaration> declarations, List<IExpr> bodies) {
        String msg = countError(Require.elements(declarations, "the declarations").size(),
                Require.elements(bodies, "the bodies").size());
        if (msg != null) throw new IllegalArgumentException(msg);
        this.declarations = declarations;
        this.bodies = bodies;
    }

    /** The error for nd declarations and nb bodies, or null if they are legal (#174) */
    public static /*@Nullable*/ String countError(int nd, int nb) {
        if (nd == 0) return "define-funs-rec must have at least one function declaration";
        if (nd != nb) return "The number of function declarations (" + nd + ") must equal the number of bodies (" + nb + ")";
        return null;
    }

    /** Parses the command arguments and creates a command instance */
    static public C_define_funs_rec parse(Parser p) throws IOException, ParserException {
        List<IFunctionDeclaration> decls = p.parseList(p::parseFunctionDeclaration, "function declaration", false);
        List<IExpr> bodies = p.parseList(p::parseExpr, "term", false);
        String msg = countError(decls.size(), bodies.size());
        if (msg != null) {
            // at the first declaration without a body, or the first body without a declaration
            IPos pos = decls.size() > bodies.size() ? decls.get(bodies.size()).pos() : bodies.get(decls.size()).pos();
            throw new ParserException(pos, msg);
        }
        return new C_define_funs_rec(decls, bodies);
    }

    @Override
    public IResponse execute(ISolver solver) {
        return solver.define_funs_rec(this);
    }

    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
