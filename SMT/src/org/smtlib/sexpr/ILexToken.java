package org.smtlib.sexpr;

import org.smtlib.IPos;

/** An interface to indicate AST classes that are also lexical tokens in the 
 * concrete syntax. 
 * @author David R. Cok
 *
 */
public interface ILexToken {
    /** The lexical position of the token */
    /*@Nullable*//*@ReadOnly*/ IPos pos();

    /** A short word characterizing the class of token (e.g. {@code "numeral"}, {@code "symbol"}). */
    String kind();

    /** Returns true if this token represents a lexical error. */
    boolean isError();
    /** Returns true if this token is a left parenthesis. */
    default boolean isLP()  { return false; }
    /** Returns true if this token is a right parenthesis. */
    default boolean isRP()  { return false; }
    /** Returns true if this token signals the end of the input. */
    default boolean isEOD() { return false; }

    /** Where an error token's error is: the token itself, or a character within it */
    default /*@Nullable*/ IPos errorPos() { return pos(); }

    /** Where this token's leading white space and comments begin in its source: its own start if they
     *  were not kept (see SMT.Configuration.sourceTokens), or -1 if it has no position */
    default int triviaStart() {
        IPos p = pos();
        if (p == null) return -1;
        return p instanceof Lexer.TokenPos tp ? tp.triviaStart : p.charStart();
    }

    /** The token's leading white space and comments, or null if it has no source */
    default /*@Nullable*/ String leadingTrivia() {
        IPos p = pos();
        if (p == null || p.source() == null) return null;
        return p.source().chars().subSequence(triviaStart(), p.charStart()).toString();
    }

    /** The token's own text in its source, or null if it has no source */
    default /*@Nullable*/ String sourceText() {
        IPos p = pos();
        if (p == null || p.source() == null) return null;
        return p.source().chars().subSequence(p.charStart(), p.charEnd()).toString();
    }
}
