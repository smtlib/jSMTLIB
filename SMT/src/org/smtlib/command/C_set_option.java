/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import org.smtlib.impl.Require;
import java.io.IOException;


import org.smtlib.ICommand.Iset_option;
import org.smtlib.*;
import org.smtlib.IExpr.IKeyword;
import org.smtlib.IParser.ParserException;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.Parser;

/** Implements the set-option command */
public class C_set_option extends Command implements Iset_option {
    /** The command name */
    public static final String commandName = "set-option";
    /** The command name */
    @Override
    public String commandName() { return commandName; }

    /** The keyword for the option to set */
    protected IKeyword option;

    /** The value of the option */
    protected IAttributeValue value;

    /** The keyword for the option to set */
    @Override
    public IKeyword option() { return option; }

    /** The new value of the option being set */
    @Override
    public IAttributeValue value() { return value; }

    /** Constructs an instance of the command; throws IllegalArgumentException if value is null or not of
     *  the type a standard option requires (#174) */
    public C_set_option(IKeyword keyword, IAttributeValue value) {
        super();
        this.option = Require.nonNull(keyword, "the keyword");
        Utils.requireOptionValue(keyword, value);
        String msg = Utils.invalidOptionValue(keyword, value);
        if (msg != null) throw new IllegalArgumentException(msg);
        this.value = value;
    }

    /** Creates a command instance by parsing the concrete S-expression syntax */
    static public C_set_option parse(Parser p) throws IOException, ParserException {
        IKeyword key = p.keyword();
        IAttributeValue value = p.attributeValue();
        String msg = Utils.invalidOptionValue(key, value);
        if (msg != null) throw new ParserException(value.pos(), msg);
        return new C_set_option(key,value);
    }


    @Override
    public IResponse execute(ISolver solver) {
        return solver.set_option(option,value);
    }

    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
