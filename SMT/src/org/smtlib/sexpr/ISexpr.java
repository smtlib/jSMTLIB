/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.sexpr;

import java.util.List;

import org.smtlib.INode;
import org.smtlib.IAttributeValue;
import org.smtlib.IResponse;
import org.smtlib.IPos.IPosable;

/** An S-expression as used in SMT-LIB: a list or a token. The tokens are the typed leaf nodes
 * (symbols, keywords and literals), so a parsed and an API-built s-expression have the same leaves (#172).
 * A list may be an attribute value; a token is one through its own type, except a keyword, which is not.
 */
public interface ISexpr extends IPosable, IResponse, INode {

    /** A word characterizing the subclass */
    String kind();

    /** Represents a sequence of S-expressions */
    public static interface ISeq extends ISexpr, IAttributeValue {
        /** The elements of the sequence. */
        List<ISexpr> sexprs();
    }

    /** A single S-expression token: a symbol, keyword or literal */
    public static interface IToken<T> extends ISexpr  {
        /** The token's value. */
        T value();
    }

    // Deliberately no IFactory (#84): leaves come from IExpr.IFactory (symbol, keyword, numeral, ...),
    // and a list is built with Sexpr.Seq's constructors.

}
