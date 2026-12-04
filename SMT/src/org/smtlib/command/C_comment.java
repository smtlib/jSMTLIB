/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import org.smtlib.ICommand;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.IVisitor;
import org.smtlib.impl.Command;

/** A pseudo-command holding comments, for inserting comments into a script in code; the command-line
 *  tool also makes one from the comments before each parsed command (#42, #92). Not part of the
 *  SMT-LIB command grammar, but a typed {@link ICommand.Icomment} (see issue #115), so execution,
 *  typed-visitor traversal and printing dispatch to it as to every other command. Executing it
 *  forwards the text to the solver, which gives no response. */
public class C_comment extends Command implements ICommand.Icomment {

    /** The pseudo-command name used for comments. */
    public static final String commandName = "<comment>";

    /** The text of the comment: it begins with white space and a ';' and ends with a line break */
    protected final String text;

    /** Creates a comment command with the given text, adding a ';' before it if it does not begin
     *  with white space and a ';', and a line break after it if it does not end with one, so that
     *  sent to a solver it can neither be read as a command nor absorb the command after it */
    public C_comment(String text) {
        if (!text.stripLeading().startsWith(";")) text = ";" + text;
        if (!text.endsWith("\n")) text = text + "\n";
        this.text = text;
    }

    @Override
    public String commandName() { return commandName; }

    @Override
    public String text() { return text; }

    // Printing (write()) used to be overridden here, invoked only via the generic
    // visit(ICommand) fallback's reflection-based write() lookup -- moved into
    // sexpr/Printer.visit(ICommand.Icomment) instead, now that Comment is a real, typed
    // command (see issue #115), so printing logic for every command, including this one,
    // lives in exactly one place: Printer's own typed visit() methods.

    @Override
    public IResponse execute(ISolver solver) {
        solver.comment(text);
        return solver.smt().responseFactory.empty();
    }

    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
