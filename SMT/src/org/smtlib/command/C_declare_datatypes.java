/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import org.smtlib.impl.Require;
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
        String msg = countError(Require.elements(sortDeclarations, "the sort declarations").size(),
                Require.elements(datatypes, "the datatypes").size());
        for (int i = 0; msg == null && i < sortDeclarations.size(); i++) msg = arityError(sortDeclarations.get(i), datatypes.get(i));
        if (msg != null) throw new IllegalArgumentException(msg);
        this.sortDeclarations = sortDeclarations;
        this.datatypes = datatypes;
    }

    /** The error for ns sort declarations and nd datatypes, or null if they are legal (#174) */
    public static /*@Nullable*/ String countError(int ns, int nd) {
        if (ns == 0) return "declare-datatypes must have at least one sort declaration";
        if (ns != nd) return "The number of sort declarations (" + ns + ") must equal the number of datatype declarations (" + nd + ")";
        return null;
    }

    /** The error if sd's arity differs from the number of dt's sort parameters, or null (#174) */
    public static /*@Nullable*/ String arityError(ISortDeclaration sd, ISort.IDatatype dt) {
        int n = dt.symbols() == null ? 0 : dt.symbols().size();
        if (sd.arity().value().equals(java.math.BigInteger.valueOf(n))) return null;
        return "Arity " + sd.arity().value() + " of sort " + sd.symbol().value() + " does not match the number of sort parameters (" + n + ")";
    }

    /** Parses the arguments: ( (symbol numeral)+ ) ( datatype_dec+ ) */
    static public C_declare_datatypes parse(Parser p) throws IOException, ParserException {
        List<ISortDeclaration> sortDecls = new LinkedList<>();
        IPos lp = p.parseLP().pos();
        while (!p.isRP() && !p.isEOD()) {
            ILexToken dlp = p.parseLP();
            ISymbol sym = p.parseSymbol();
            INumeral arity = p.parseNumeral();
            ILexToken drp = p.parseRP();
            sortDecls.add(p.setPos(p.smt().exprFactory.sortDeclaration(sym, arity), dlp, drp));
        }
        IPos rp = p.parseRP().pos();
        List<ISort.IDatatype> datatypes = p.parseList(p::parseDatatype, "datatype declaration", false);
        String msg = countError(sortDecls.size(), datatypes.size());
        if (msg != null) {
            // at the empty list, the first sort declaration without a datatype, or the first datatype
            // without a sort declaration
            IPos pos = sortDecls.isEmpty() ? p.pos(lp, rp) : sortDecls.size() > datatypes.size() ? sortDecls.get(datatypes.size()).symbol().pos()
                    : datatypes.get(sortDecls.size()).pos();
            throw new ParserException(pos, msg);
        }
        for (int i = 0; i < sortDecls.size(); i++) {
            msg = arityError(sortDecls.get(i), datatypes.get(i));
            if (msg != null) throw new ParserException(sortDecls.get(i).symbol().pos(), msg);
        }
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
