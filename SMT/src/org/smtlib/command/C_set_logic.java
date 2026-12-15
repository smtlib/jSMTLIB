/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import org.smtlib.impl.Require;
import java.io.IOException;

import org.smtlib.ICommand.Iset_logic;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.IParser.ParserException;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.IVisitor;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.Parser;

/** Implements the set-logic command. */
public class C_set_logic extends Command implements Iset_logic {

    /** The command name */
    public final static String commandName = "set-logic";
    /** The command name */
    @Override
    public String commandName() { return commandName; }

    /** The name of the logic to set */
    protected ISymbol logicName;

    /** The name of the logic to set */
    @Override
    public ISymbol logic() { return logicName; }

    /** Constructs a command instance for the given logic name. */
    public C_set_logic(ISymbol logic) {
        super();
        this.logicName = Require.nonNull(logic, "the logic");
    }

    /** Creates a command instance by parsing the S-expression concrete syntax */
    static public C_set_logic parse(Parser p) throws IOException, ParserException {
        ISymbol logic = p.parseSymbol();
        return new C_set_logic(logic);
    }

    @Override
    public IResponse execute(ISolver solver) {
        return solver.set_logic(logicName.pos(),logicName.value());
    }

    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
