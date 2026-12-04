/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

/** This is an interface that supplies information about a range in textual position within
 * a source of characters.
 * @author David R. Cok
 */
public interface IPos {

    /** This interface identifies classes that can have their position set */
    static public interface IPosable {
        /** Textual position of this object */
        /*@Nullable*//*@ReadOnly*/IPos pos();

        /** Setting the textual position*/
        void setPos(/*@Nullable*//*@ReadOnly*/IPos pos);

        /** For a node parsed with SMT.Configuration.sourceTokens set, its own lexical tokens (the
         *  parenthesis, keyword and other tokens of its syntax that no child node owns) and its child
         *  nodes that own tokens, in source order; null for a node not built that way (#92). A leaf
         *  atom is itself a token and has none. */
        default /*@Nullable*/ java.util.List<Object> sourceElements() { return null; }

        /** Sets the value of sourceElements(); ignored by a class that does not keep them */
        default void setSourceElements(/*@Nullable*/ java.util.List<Object> elements) {}
    }

    /** Returns the source object containing the characters */
    public abstract /*@Nullable*/ ISource source() /*@ReadOnly*/;

    /** The starting position within the character sequence (0-based) */
    public abstract int charStart() /*@ReadOnly*/;

    /** One beyond the last position of the character sequence range (0-based). */
    public abstract int charEnd() /*@ReadOnly*/;
}