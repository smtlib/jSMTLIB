/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.impl;


import java.io.IOException;

import org.smtlib.*;
import org.smtlib.IParser;
import org.smtlib.sexpr.Printer;

/** This abstract class is the base class for all commands within this implementation. */
public abstract class Command extends Pos.Printable implements ICommand {

    /** Constructor for subclasses */
    protected Command() {}

    /** Where the command's trailing trivia ends in its source, or -1 if it has none (see trailingTrivia) */
    private int trailingEnd = -1;

    /** Sets where the command's trailing trivia ends in its source (-1 for none) */
    public void setTrailingEnd(int end) { trailingEnd = end; }

    @Override
    public /*@Nullable*/ String trailingTrivia() {
        IPos p = pos();
        // none if the position (e.g. one set after parsing) ends after where the trailing trivia ended
        if (trailingEnd < 0 || p == null || p.source() == null || p.charEnd() > trailingEnd) return null;
        return p.source().chars().subSequence(p.charEnd(), trailingEnd).toString();
    }

    /** The command name */
    abstract public String commandName();

    /** Writes the command arguments (everything between the opening parenthesis +
     *  command name and the closing parenthesis); called by {@link #write}.
     *  Extension commands override this; standard commands are printed via the visitor. */
    public void writeArgs(Printer p) throws IOException, IVisitor.VisitorException {}

    /** Writes the full command: {@code (commandName() <writeArgs output>)} */
    public void write(Printer p) throws IOException, IVisitor.VisitorException {
        p.writer().append("(" + commandName());
        writeArgs(p);
        p.writer().append(")");
    }

    /** Creates a ParserException with the given position and message. */
    static public IParser.ParserException error(SMT.Configuration smt, IPos pos, String msg) {
        return new IParser.ParserException(pos, msg);
    }

}