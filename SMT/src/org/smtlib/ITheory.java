/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.util.Collections;
import java.util.List;
import java.util.Map;

import org.smtlib.IExpr.ISymbol;
import org.smtlib.IExpr.IKeyword;

/** This interface represents a definition of an SMT-LIB theory */
public interface ITheory extends INode {
    /** The name of the theory */
    ISymbol theoryName();

    /** The attributes of the theory, keyed by the value of the keyword (last occurrence wins). */
    //@ ensures \result.size() > 0;
    Map<String,IExpr.IAttribute<?>> attributes();

    /** The attributes in source order, including repeated keywords */
    List<IExpr.IAttribute<?>> attributeList();

    /** The value of an attribute; returns null if the attribute does not exist for this theory */
    /*@Nullable*/IAttributeValue value(IKeyword keyword);

    /** All values for a given attribute keyword (handles multiple occurrences of the same keyword).
     *  Returns an empty list if the keyword is not present. */
    default List<IAttributeValue> values(IKeyword keyword) {
        IAttributeValue v = value(keyword);
        return v == null ? Collections.emptyList() : Collections.singletonList(v);
    }
}
