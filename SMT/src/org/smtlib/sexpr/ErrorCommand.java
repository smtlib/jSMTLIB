/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.sexpr;

import java.io.IOException;

import org.smtlib.ICommand;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.IVisitor;
import org.smtlib.impl.Command;

/**
 * Input that Parser.parseCommand consumed but that is not part of a parsed command: a command that
 * failed to parse, or stray tokens (#92, #116). Its elements are the tokens and partly parsed nodes
 * in source order, so SourcePrinter reprints the input exactly.
 * It has no canonical form, so Printer (and the solver translators that extend it) refuse it, and
 * executing it is an error. Parser.parseCommand returns it.
 */
public class ErrorCommand extends Command implements ICommand.Ierror {

    /** The tokens and partly parsed nodes, in source order */
    private final java.util.List<Object> elements;

    /** Creates the error command holding the given tokens and partly parsed nodes, in source order */
    public ErrorCommand(java.util.List<Object> elements) {
        this.elements = java.util.List.copyOf(elements);
    }

    /** The tokens and partly parsed nodes, in source order */
    public java.util.List<Object> elements() {
        return elements;
    }

    /** Not an SMT-LIB command name: no input parses as this command */
    @Override
    public String commandName() {
        return "<error>";
    }

    @Override
    public IResponse execute(ISolver solver) {
        return solver.smt().responseFactory.error(pos(), "This input did not parse as a command");
    }

    @Override
    public void write(Printer p) throws IOException, IVisitor.VisitorException {
        throw new IVisitor.VisitorException(pos(), "Input that did not parse has no canonical form");
    }

    /** For debugging only: the source text */
    @Override
    public String toString() {
        return SourcePrinter.write(new org.smtlib.SMT.Configuration(), this);
    }

    @Override
    public </*@Nullable*/T> /*@Nullable*/T accept(IVisitor</*@Nullable*/T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
