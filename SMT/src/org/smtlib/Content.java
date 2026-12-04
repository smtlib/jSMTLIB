/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;

import org.smtlib.IExpr.IBinaryLiteral;
import org.smtlib.IExpr.IDecimal;
import org.smtlib.IExpr.IHexLiteral;
import org.smtlib.IExpr.IIdentifier;
import org.smtlib.IExpr.IIndex;
import org.smtlib.IExpr.IKeyword;
import org.smtlib.IExpr.INumeral;
import org.smtlib.IExpr.IParameterizedIdentifier;
import org.smtlib.IExpr.IStringLiteral;
import org.smtlib.IExpr.ISymbol;

/** Content comparison of AST nodes (#187). A node's {@code equals} is identity; these methods compare what
 *  nodes denote, ignoring position, tokens and trivia. Sorts are compared with {@link ISort#sameSort}. */
public final class Content {
    private Content() {}

    /** A key for an indexed identifier: its head and the keys of its indices. */
    private record Indexed(String head, List<Object> indices) {}

    /** A key for a binary or hex literal: its kind ('b' or 'x'), digit count and value. */
    private record Digits(char kind, int length, BigInteger value) {}

    /** A key for the character {@code (_ char #xH)}, which denotes its code point whatever the digit count. */
    private record CharCode(BigInteger code) {}

    /** An identifier's content, for keying maps and sets by name: equal for identifiers that name the same
     *  thing, whatever their positions or spelling. */
    public static final class Name {
        private final Object value;
        private Name(Object value) { this.value = value; }
        @Override public boolean equals(Object o) { return o instanceof Name && ((Name)o).value.equals(value); }
        @Override public int hashCode() { return value.hashCode(); }
        @Override public String toString() { return value.toString(); }
    }

    /** The name of an identifier: symbols by {@link ISymbol#value()} (so {@code |a|} and {@code a} have the same
     *  name), indexed identifiers by head and indices. */
    public static Name name(IIdentifier id) {
        return new Name(key(id));
    }

    private static Object key(IIdentifier id) {
        if (id instanceof ISymbol) return ((ISymbol)id).value();
        IParameterizedIdentifier p = (IParameterizedIdentifier)id;
        String head = p.head().value();
        if (head.equals("char") && p.indices().size() == 1 && p.indices().get(0) instanceof IHexLiteral) {
            return new Indexed(head, List.of(new CharCode(((IHexLiteral)p.indices().get(0)).intValue())));
        }
        List<Object> indices = new ArrayList<>(p.indices().size());
        for (IIndex i : p.indices()) indices.add(key(i));
        return new Indexed(head, indices);
    }

    private static Object key(IIndex i) {
        if (i instanceof INumeral) return ((INumeral)i).value();
        if (i instanceof ISymbol) return ((ISymbol)i).value();
        if (i instanceof IBinaryLiteral) {
            IBinaryLiteral b = (IBinaryLiteral)i;
            return new Digits('b', b.length(), b.intValue());
        }
        if (i instanceof IHexLiteral) {
            IHexLiteral h = (IHexLiteral)i;
            return new Digits('x', h.length(), h.intValue());
        }
        return i; // no content key: compares by identity
    }

    /** Whether two identifiers name the same thing (see {@link #name(IIdentifier)}). */
    public static boolean same(IIdentifier a, IIdentifier b) {
        return a == b || key(a).equals(key(b));
    }

    /** Whether the collection holds an identifier that names the same thing as id. */
    public static boolean contains(java.util.Collection<? extends IIdentifier> c, IIdentifier id) {
        for (IIdentifier i : c) if (same(i, id)) return true;
        return false;
    }

    /** Whether two symbols have the same value ({@code |a|} and {@code a} do). */
    public static boolean same(ISymbol a, ISymbol b) {
        return a == b || a.value().equals(b.value());
    }

    /** Whether two keywords are the same keyword. */
    public static boolean same(IKeyword a, IKeyword b) {
        return a == b || a.value().equals(b.value());
    }

    /** Whether a node is a symbol with the same value as sym (as for a predefined name such as {@code +}). */
    public static boolean is(/*@Nullable*/ Object node, ISymbol sym) {
        return node instanceof ISymbol s && s.value().equals(sym.value());
    }

    /** Whether two indices are the same: numerals by value, symbols by value, binary and hex literals by
     *  digit count and value (so hex case is ignored, but {@code #x0A} and {@code #xA} differ, as do
     *  {@code #xA} and {@code #b1010}). */
    public static boolean same(IIndex a, IIndex b) {
        return a == b || key(a).equals(key(b));
    }

    /** Whether two numerals have the same value. */
    public static boolean same(INumeral a, INumeral b) {
        return a.value().equals(b.value());
    }

    /** Whether two decimals denote the same rational, whatever their scale ({@code 1.0} and {@code 1.00} are
     *  the same). */
    public static boolean same(IDecimal a, IDecimal b) {
        return a.value().compareTo(b.value()) == 0;
    }

    /** Whether two string literals denote the same string. */
    public static boolean same(IStringLiteral a, IStringLiteral b) {
        return a.value().equals(b.value());
    }
}
