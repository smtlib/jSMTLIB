/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.ext;

import java.io.IOException;
import java.util.LinkedList;
import java.util.List;

import org.smtlib.IExpr.IIdentifier;
import org.smtlib.IParser.ParserException;
import org.smtlib.*;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.Parser;
import org.smtlib.sexpr.Printer;
import org.smtlib.solvers.Solver_test;

/** Implements the non-standard what command, an example of a command supplied by a user of
 * the library (see the package documentation). It takes any number of identifiers; for each,
 * it reports the definition of the sort of that name, else the sort of each declaration of that
 * name, else that there is none; with no arguments it reports every entry of the symbol table.
 * The response is one string literal holding one line per entry, "name : sort" (#81).
 * Only the test solver has a symbol table of its own (real solvers' adapters keep none), so
 * any other solver answers with an error.
 * @author David R. Cok
 */
public class C_what extends Command implements Iwhat {

    /** The command name */
    public static final String commandName = "what";

    /** The command name */
    @Override
    public String commandName() { return commandName; }

    /** The ids that are the arguments of the command */
    protected List<IIdentifier> ids;

    /** The ids that are the arguments of the command */
    @Override
    public List<IIdentifier> ids() { return ids; }

    /** Constructs a command instance for the given identifiers. */
    public C_what(List<IIdentifier> ids) {
        this.ids = ids;
    }

    /** Parses the input concrete S-expression syntax to produce a command instance */
    static public C_what parse(Parser p) throws IOException, ParserException {
        if (!p.smt().relax) {
            throw error(p.smt(),p.commandName.pos(), "The " + commandName + " command is a jSMTLIB extension, allowed only with --relax");
        }
        List<IIdentifier> ids = new LinkedList<IIdentifier>();
        while (!p.isRP()) {
            if (p.isEOD()) {
                throw new ParserException(p.savedlp == null ? null : p.pos(p.savedlp.pos().charStart(),p.currentPos()),
                        "Unexpected end of data while parsing a what command");
            }
            ids.add(p.parseIdentifier());
        }
        return new C_what(ids);
    }

    @Override
    public void writeArgs(Printer p) throws IOException {
        try {
            for (IIdentifier id: ids()) {
                p.writer().append(" ");
                id.accept(p);
            }
        } catch (IVisitor.VisitorException e) {
            p.error(e.getMessage());
        }
    }

    @Override
    public IResponse execute(ISolver solver) {
        SMT.Configuration smtConfig = solver.smt();
        if (!(solver instanceof Solver_test)) {
            return smtConfig.responseFactory.error(null,"This kind of solver (" + solver.getClass() + ") is not able to execute a what command");
        }
        IPrinter printer = smtConfig.defaultPrinter;
        SymbolTable symTable = ((Solver_test)solver).symbolTable();
        List<String> lines = new LinkedList<String>();
        if (ids().isEmpty()) {
            // No arguments - report everything in the symbol table
            SymbolTable.Iterator symiter = symTable.iterator();
            while (symiter.hasNext()) {
                SymbolTable.Entry n = symiter.next();
                lines.add(printer.toString(n.name) + " : " + printer.toString(n.sort));
            }
        } else {
            for (IIdentifier s: ids()) {
                ISort.IDefinition sortDef = symTable.lookupSort(s);
                if (sortDef != null) lines.add(printer.toString(s) + " : " + printer.toString(sortDef));
                else {
                    List<SymbolTable.Entry> entrylist = symTable.lookup(s);
                    if (entrylist != null && entrylist.size() != 0) {
                        for (SymbolTable.Entry entry: entrylist) {
                            lines.add(printer.toString(s) + " : " + printer.toString(entry.sort));
                        }
                    } else {
                        lines.add(printer.toString(s) + " : -no entry-");
                    }
                }
            }
        }
        return smtConfig.exprFactory.unquotedString(String.join("\n", lines));
    }

    @Override
    public </*@Nullable*/T> /*@Nullable*/T accept(IVisitor</*@Nullable*/T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
