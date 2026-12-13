/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import java.io.IOException;

import java.util.LinkedList;
import java.util.List;

import org.smtlib.ICommand.Ideclare_datatypes;
import org.smtlib.IExpr.*;
import org.smtlib.ISort;
import org.smtlib.IParser.ParserException;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.*;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.ILexToken;
import org.smtlib.sexpr.Parser;

/** Implements the declare-datatypes command */
public class C_declare_datatypes extends Command implements Ideclare_datatypes {
    /** The command name */
    public static final String commandName = "declare-datatypes";

    @Override
    public String commandName() { return commandName; }

    /** The sort declarations: (symbol arity) pairs */
    protected List<ISortDeclaration> sortDeclarations;
    /** The datatype declarations, parallel to sortDeclarations */
    protected List<ISort.IDatatype> datatypes;

    @Override
    public List<ISortDeclaration> sortDeclarations() { return sortDeclarations; }
    @Override
    public List<ISort.IDatatype> datatypes() { return datatypes; }

    /** Constructs a new command object */
    public C_declare_datatypes(List<ISortDeclaration> sortDeclarations, List<ISort.IDatatype> datatypes) {
        this.sortDeclarations = sortDeclarations;
        this.datatypes = datatypes;
    }

    /** Parses the arguments: ( (symbol numeral)+ ) ( datatype_dec+ ) */
    static public C_declare_datatypes parse(Parser p) throws IOException, ParserException {
        List<ISortDeclaration> sortDecls = new LinkedList<>();
        p.parseLP();
        while (!p.isRP() && !p.isEOD()) {
            ILexToken lp = p.parseLP();
            ISymbol sym = p.parseSymbol();
            INumeral arity = p.parseNumeral();
            ILexToken rp = p.parseRP();
            sortDecls.add(p.setPos(p.smt().exprFactory.sortDeclaration(sym, arity), lp, rp));
        }
        p.parseRP();
        List<ISort.IDatatype> datatypes = p.parseList(p::parseDatatype, "datatype declaration", false);
        return new C_declare_datatypes(sortDecls, datatypes);
    }

    @Override
    public IResponse execute(ISolver solver) {
        return solver.declare_datatypes(this);
    }

    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
