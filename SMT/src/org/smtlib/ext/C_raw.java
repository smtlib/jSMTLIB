/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.ext;

import java.io.IOException;

import org.smtlib.AbstractSolver;
import org.smtlib.IExpr.IStringLiteral;
import org.smtlib.IParser.ParserException;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.IVisitor;
import org.smtlib.impl.Command;
import org.smtlib.impl.SMTExpr;
import org.smtlib.sexpr.Parser;
import org.smtlib.sexpr.Printer;

/** The raw command, {@code (raw "text")}: sends the text to the solver unchanged and returns the solver's
 *  reply, for solver commands jSMTLIB does not model (#173). The text is not checked: it must be exactly
 *  one complete command, or the solver's replies get out of step (requiring that is #267). jSMTLIB does not see what the command
 *  does, so a declaration, push or pop sent this way is not reflected in its own state. A solver that does
 *  not read SMT-LIB text answers unsupported. Under --relax only, as an extension. */
public class C_raw extends Command implements Iraw {
    /** The command name */
    public static final String commandName = "raw";

    @Override
    public String commandName() { return commandName; }

    /** The text sent to the solver */
    protected final String text;

    @Override
    public String text() { return text; }

    /** Creates the command for the given text, which is not checked */
    public C_raw(String text) {
        if (text == null) throw new IllegalArgumentException("raw command text is null");
        this.text = text;
    }

    /** Parses the arguments of the command, producing a new command instance */
    static public C_raw parse(Parser p) throws IOException, ParserException {
        if (!p.smt().relax) {
            throw error(p.smt(), p.commandName.pos(), "Invalid SMT-LIB command: " + commandName);
        }
        IStringLiteral s = p.parseStringLiteral();
        if (s == null) return null;
        return new C_raw(s.value());
    }

    @Override
    public void writeArgs(Printer p) throws IOException, IVisitor.VisitorException {
        p.writer().append(" ");
        // quoted=false: the text is already unescaped, so no configuration is needed
        new SMTExpr.StringLiteral(null, text, false).accept(p);
    }

    /** Sends the text, if the solver reads SMT-LIB text */
    @Override
    public IResponse execute(ISolver solver) {
        if (solver instanceof AbstractSolver a) return a.raw(this);
        return solver.smt().responseFactory.unsupported();
    }

    @Override
    public </*@Nullable*/T> /*@Nullable*/T accept(IVisitor</*@Nullable*/T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
