/*
 * This file is part of the SMT project.
 */
package org.smtlib.impl;

import java.util.Collection;

/** Argument checks for the constructors of AST nodes: a null the API does not allow is rejected when
 *  the node is built, not left to fail later in printing, type checking or execution (#174). */
public final class Require {

    private Require() {}

    /** Returns x; throws NullPointerException, naming what, if x is null */
    public static <T> T nonNull(T x, String what) {
        if (x == null) throw new NullPointerException(what + " may not be null");
        return x;
    }

    /** Returns c; throws NullPointerException, naming what, if c is null or contains null */
    public static <C extends Collection<?>> C elements(C c, String what) {
        nonNull(c, what);
        for (Object e : c) if (e == null) throw new NullPointerException(what + " may not contain null");
        return c;
    }

    /** Returns a; throws NullPointerException, naming what, if a is null or contains null */
    public static <T> T[] elements(T[] a, String what) {
        nonNull(a, what);
        for (T e : a) if (e == null) throw new NullPointerException(what + " may not contain null");
        return a;
    }
}
