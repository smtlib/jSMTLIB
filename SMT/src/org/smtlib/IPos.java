/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

/** This is an interface that supplies information about a range in textual position within
 * a source of characters. A node's position is where it came from: it stays the same when the tree is
 * edited or copied, so it is not the node's place in text printed from the edited tree (reparse that
 * text for positions in it). A node built in code has none.
 * @author David R. Cok
 */
public interface IPos {

    /** This interface identifies classes that can have their position set */
    static public interface IPosable {
        /** Textual position of this object: where it came from (see IPos), or null */
        /*@Nullable*//*@ReadOnly*/IPos pos();

        /** Setting the textual position*/
        void setPos(/*@Nullable*//*@ReadOnly*/IPos pos);

        /** For a node parsed with SMT.Configuration.sourceTokens set, the lexical tokens within it that
         *  no child node holds, in source order: its parentheses and keywords, with the leaf atoms that
         *  are its direct children; null for a node not built that way (#92). Its children are its
         *  fields, so an edit that replaces a child cannot leave these out of date. A leaf atom is
         *  itself a token and has none. */
        default /*@Nullable*/ java.util.List<org.smtlib.sexpr.ILexToken> sourceTokens() { return null; }

        /** Sets the value of sourceTokens(); ignored by a class that does not keep them */
        default void setSourceTokens(/*@Nullable*/ java.util.List<org.smtlib.sexpr.ILexToken> tokens) {}

        /** The leading white space and comments given to this node when it replaced a parsed one in an edited
         *  tree (see SourcePrinter.replacing), printed before it; else null */
        default /*@Nullable*/ String givenTrivia() { return null; }

        /** Sets the value of givenTrivia(); ignored by a class that does not keep it */
        default void setGivenTrivia(/*@Nullable*/ String trivia) {}
    }

    /** Returns the source object containing the characters */
    public abstract /*@Nullable*/ ISource source() /*@ReadOnly*/;

    /** The starting position within the character sequence (0-based) */
    public abstract int charStart() /*@ReadOnly*/;

    /** One beyond the last position of the character sequence range (0-based). */
    public abstract int charEnd() /*@ReadOnly*/;
}