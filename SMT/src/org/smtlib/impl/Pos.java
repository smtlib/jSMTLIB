/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.impl;

import java.io.*;

import org.smtlib.*;

/** Represents a range of characters in a source - used to indicate the location of errors */
public class Pos implements IPos {

    /** The starting character, beginning from 0 */
    protected int charStart;
    /** One past the last character of the range, beginning from 0 */
    protected int charEnd;

    /** The source of text */
    protected /*@Nullable*/ISource source;

    /** Constructor for a Pos object
     * @param cs the start position of the character range, 0-based
     * @param ce one past the end position of the character range, 0- based
     * @param s the source of text to which the character positions refer
     */
    public Pos(int cs, int ce, /*@Nullable*/ISource s) {
        this.charStart = cs;
        this.charEnd = ce;
        this.source = s;
    }

    /** The range from the start of first through the end of last, in first's source (its charEnd, like every
     *  IPos's, is one past the last character); null if either is null */
    public static /*@Nullable*/ IPos span(/*@Nullable*/ IPos first, /*@Nullable*/ IPos last) {
        if (first == null || last == null) return null;
        return new Pos(first.charStart(), last.charEnd(), first.source());
    }

    /** The starting character, beginning from 0 */
    @Override
    public int charStart() { return charStart; }
    /** One past the last character of the range, beginning from 0 */
    @Override
    public int charEnd() { return charEnd; }
    /** The source of text */
    @Override
    public /*@Nullable*/ISource source() { return source; }

    /** An implementation of IPosable, holding an instance of Pos,
     *  that can be used as a base class if necessary */
    public static class Posable implements IPosable {
        /** Creates an object with no position */
        public Posable() {}
        /** The source position, or null if unknown. */
        protected /*@Nullable*/ IPos pos;
        @Override
        public IPos pos() { return pos; }
        @Override
        public void setPos(IPos pos) { this.pos = pos; }

        /** The node's own tokens, in source order (see IPosable.sourceTokens) */
        protected /*@Nullable*/ java.util.List<org.smtlib.sexpr.ILexToken> sourceTokens;
        @Override
        public /*@Nullable*/ java.util.List<org.smtlib.sexpr.ILexToken> sourceTokens() { return sourceTokens; }
        @Override
        public void setSourceTokens(/*@Nullable*/ java.util.List<org.smtlib.sexpr.ILexToken> tokens) { sourceTokens = tokens; }

        /** See IPosable.givenTrivia */
        protected /*@Nullable*/ String givenTrivia;
        @Override
        public /*@Nullable*/ String givenTrivia() { return givenTrivia; }
        @Override
        public void setGivenTrivia(/*@Nullable*/ String trivia) { givenTrivia = trivia; }

        /* Node equality is identity (#187), and these are final so that every node keeps it. Content equality
         * would need choices that differ by use: whether position, tokens and trivia count, whether |a| is a,
         * whether 1.0 is 1.00, whether a sort alias is its definition. So content comparisons are named methods
         * instead: org.smtlib.Content (Content.name(id) as a map or set key) and ISort.sameSort. A collection of
         * nodes therefore compares them by identity. These are here rather than on INode because an interface
         * default method cannot override an Object method. */
        @Override
        public final boolean equals(Object o) { return this == o; }
        @Override
        public final int hashCode() { return System.identityHashCode(this); }
    }

    /** A Posable that also implements INode, with toString() delegating to Printer.
     *  This toString() exists purely for debugger/IDE display convenience - it must
     *  never be relied on for program logic or real output. Production code that needs
     *  to render a node must go through IPrinter/Printer explicitly (e.g.
     *  smtConfig.defaultPrinter.toString(...)), not this method.
     *  <p>
     *  A bare AST node has no reachable Configuration of its own (see issue #22 --
     *  Printer's formatting rules, e.g. string-literal quoting, are per-Configuration,
     *  not global), so this constructs a fresh, throwaway default Configuration purely
     *  to drive formatting here. It's never shared or stored, so this can't reintroduce
     *  the static-state leak #22 fixed elsewhere -- it's simply "format using default
     *  rules," which is all a debugger/IDE display can reasonably do without knowing
     *  which real Configuration actually owns this node. */
    public static abstract class Printable extends Posable implements INode {
        /** Constructor for subclasses */
        protected Printable() {}
        @Override
        public String toString() {
            return org.smtlib.sexpr.Printer.write(new SMT.Configuration(), this);
        }
    }

    /** A Printable that also implements IExpr, additionally holding the sort computed for
     *  the expression by the type checker (null if not yet, or never, computed). */
    public static abstract class AbstractExpr extends Printable implements IExpr {
        /** Constructor for subclasses */
        protected AbstractExpr() {}
        /** The sort assigned by the type checker, or null if not yet checked. */
        protected /*@Nullable*/ ISort sort;
        @Override
        public /*@Nullable*/ ISort sort() { return sort; }
        @Override
        public void setSort(/*@Nullable*/ ISort sort) { this.sort = sort; }
    }


    /** An implementation of the ISource interface */
    public static class Source implements ISource {
        private Reader rdr = null;

        /** The sequence of characters */
        private CharSequence chars;
        /** The sequence of characters */
        @Override
        public CharSequence chars() { return chars; }

        /** The identifier for the location */
        private /*@Nullable*/ Object location;
        /** The identifier for the location */
        @Override
        public /*@Nullable*/ Object location() { return location; }

        /** Creates a Source from a character sequence
         * @param cs the sequence to use as a source of characters
         * @param location a designator of the location of the source, used for identification only
         */
        public Source(CharSequence cs, /*@Nullable*/ Object location) {
            this.chars = cs;
            this.location = location;
        }

        /** Creates a Source from a File; for these objects, the location is the file path (a String)
         * @param smtConfig the SMT Configuration object
         * @param f the File object from which to read characters
         * @throws java.io.FileNotFoundException if a problem occurred opening or reading the file
         */
        public Source(SMT.Configuration smtConfig, java.io.File f) throws java.io.FileNotFoundException {
            rdr = new FileReader(f);
            // The numbers in the next call are not magic - they just double the buffer by a factor of 2 if it is not large enough
            CharSequenceReader csr = new CharSequenceReader(rdr,smtConfig.initialInputBufferSize,0,2);
            csr.prompter = new SMT.Prompter(smtConfig);
            chars = csr;
            this.location = f.getPath();
        }

        /** Creates a Source from a File
         * @param smtConfig the SMT Configuration object
         * @param f the InputStream object from which to read characters
         * @param location object describing the location of the source
         */
        public Source(SMT.Configuration smtConfig, InputStream f, Object location) {
            rdr = new InputStreamReader(f);
            // The numbers in the next call are not magic - they just double the buffer by a factor of 2 if it is not large enough
            CharSequenceReader csr = new CharSequenceReader(rdr,smtConfig.initialInputBufferSize,0,2);
            csr.prompter = new SMT.Prompter(smtConfig);
            chars = csr;
            this.location = location;
        }

        @Override
        public void close() {
            if (rdr == null) return;
            try {
                rdr.close();
            } catch (IOException e) {}
        }

        @Override
        public char charAt(int pos) {
            return this.chars.charAt(pos);
        }

        /** A line terminator belongs to the line it ends (#192), so the beginning of an empty line is its
         *  terminator's position */
        @Override
        public int lineBeginning(int pos) {
            int p = pos;
            char c;
            if (atOrAfterEnd(p)) {
                // The end of input: its line begins after the last line terminator
                p = chars().length();
                while (p > 0 && (c=charAt(p-1)) != '\n' && c != '\r') --p;
                return p;
            }
            if (p > 0 && charAt(p) == '\n' && charAt(p-1) == '\r') --p;
            if (p >= 0 && (charAt(p) == '\n' || charAt(p) == '\r')) --p;
            while (p >= 0 && (c=charAt(p)) != '\n' && c != '\r') --p;
            return p+1;
        }

        /** Whether pos is at or after the end of the input (of an unbounded one, whose end may not have been read
         *  yet, too) */
        private boolean atOrAfterEnd(int pos) {
            if (pos >= chars().length()) return true;
            try {
                charAt(pos);
                return false;
            } catch (CharSequenceInfinite.EndOfInputException e) {
                return true;
            }
        }

        private final static String eol = System.getProperty("line.separator");

        @Override
        public String textLine(int pos) {
            int b = lineBeginning(pos);
            int e = nextLineTermination(pos);
            String s = chars.subSequence(b,e+1).toString();
            char c = s.length() == 0 ? ' ' : s.charAt(s.length()-1);
            if (c != '\n' && c != '\r') s = s + eol;
            return s;
        }

        /** The (last character of) the next line termination sequence after the given character position */
        //@ requires pos >= 0;
        //@ ensures \result >= pos;
        protected int nextLineTermination(int pos) {
            char c;
            int len = chars().length();
            if (pos >= len) return len-1; // If the length is indeterminate, length() should be INT_MAX
            // The sequence may end before any \n or \r is found; stop at its last index. An unbounded
            // one (CharSequenceInfinite) throws EndOfInputException at its end.
            try {
                while (pos < len-1 && (c=charAt(pos)) != '\n' && c != '\r') ++pos;
                c = charAt(pos);
            } catch (CharSequenceInfinite.EndOfInputException e) {
                return pos-1; // pos is the end of input
            }
            try {
                if (c == '\r' && pos+1 < chars().length() && charAt(pos+1) == '\n') ++pos;
            } catch (CharSequenceInfinite.EndOfInputException e) {
                // the \r ends the input
            }
            return pos;
        }

        /** A position, not just after a carriage return, and its line number: lineNumber resumes counting
         *  there for a later position, since it is called for each command of a script in turn */
        private int countedTo = 0;
        private int countedLine = 1;

        @Override
        public int lineNumber(int pos) {
            // a position past the end (as an end-of-input error's span ends) is on the last line
            if (atOrAfterEnd(pos)) pos = chars().length();
            int line = 1;
            int i = 0;
            if (pos >= countedTo) {
                i = countedTo;
                line = countedLine;
            }
            char c;
            for (; i<pos; i++) {
                c = charAt(i);
                if (c == '\n') line++;
                else if (c == '\r') {
                    line++;
                    if (i+1 < pos && charAt(i+1) == '\n') i++;
                }
            }
            if (pos > 0 && charAt(pos-1) != '\r') {
                countedTo = pos;
                countedLine = line;
            }
            // the \n of a \r\n belongs, with the \r, to the line they end (#192)
            if (pos > 0 && charAt(pos-1) == '\r' && !atOrAfterEnd(pos) && charAt(pos) == '\n') {
                line--;
            }
            return line;
        }
    }
}
