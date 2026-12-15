/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import org.smtlib.impl.Require;
import java.io.IOException;


import org.smtlib.ICommand.Iecho;
import org.smtlib.IParser.ParserException;
import org.smtlib.IExpr.IStringLiteral;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.IVisitor;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.Parser;

/** Implements the echo command */
public class C_echo extends Command implements Iecho {
    /** The string to be echoed. */
    protected IStringLiteral arg;

    /** The string literal argument to be echoed. */
    @Override
    public IStringLiteral arg() {
        return arg;
    }

    /** Constructs an instance of the command */
    public C_echo(IStringLiteral arg) {
        this.arg = Require.nonNull(arg, "the string");
    }

    /** Parses the arguments of the command, producing a new command instance */
    static public C_echo parse(Parser p) throws IOException, ParserException {
        IStringLiteral expr = p.parseStringLiteral();
        return new C_echo(expr);
    }

    /** The command name. */
    public static final String commandName = "echo";
    /** The command name */
    @Override
    public String commandName() { return commandName; }

    @Override
    public IResponse execute(ISolver solver) {
        return solver.echo(arg);
    }

    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }

}
