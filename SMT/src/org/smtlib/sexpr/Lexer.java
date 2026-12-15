/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.sexpr;

import java.io.IOException;
import java.math.BigDecimal;
import java.math.BigInteger;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import org.smtlib.IParser.AbortInputException;
import org.smtlib.IParser.ParserException;
import org.smtlib.IParser.SyntaxException;
import org.smtlib.*;
import org.smtlib.IPos.IPosable;
import org.smtlib.impl.*;
import org.smtlib.impl.SMTExpr.BinaryLiteral;
import org.smtlib.impl.SMTExpr.Decimal;
import org.smtlib.impl.SMTExpr.HexLiteral;
import org.smtlib.impl.SMTExpr.Keyword;
import org.smtlib.impl.SMTExpr.Numeral;
import org.smtlib.impl.SMTExpr.StringLiteral;
import org.smtlib.impl.SMTExpr.Symbol;

/** Converts character sequences (from ISource) into tokens, presuming the standard SMT-LIBv2 concrete syntax.
 * It is intended to be used as a base class for a parser, but could also be used by inclusion. */
public class Lexer implements ILexer {

    /** An interface used for punctuation tokens that can be retrieved from the parser input.*/
    public static interface IPLexToken extends ILexToken {
        /** The right-parenthesis token text. */
        public final static String RP = ")".intern();
        /** The left-parenthesis token text. */
        public final static String LP = "(".intern();
        /** The empty token text. */
        public final static String EMPTY = "".intern();
        @Override /*@ReadOnly*/ IPos pos();
        @Override String kind();
    }

    /** Skips the rest of the current line, including a token already looked ahead at, resetting the
     *  matcher to point to the line termination character */
    public void abortLine() throws IOException {
        // the trailing trivia of the command just parsed has already finished its line
        if (lineDone) return;
        try {
            nextToken = null;
            int i = matcher.regionStart();
            // Checking i < csr.length() on every iteration (rather than snapshotting the bound
            // once) matters for a growing/interactive source (CharSequenceInfinite): its
            // length() reports Integer.MAX_VALUE until charAt() itself lazily discovers true
            // end-of-input, so the fresh check picks up that update on the very call that
            // produces it, by throwing EndOfInputException.
            while (i < csr.length()) {
                char c;
                try {
                    c = csr.charAt(i);
                } catch (CharSequenceInfinite.EndOfInputException e) {
                    break;
                }
                if (c == '\r' || c == '\n') break;
                ++i;
            }
            matcher.region(i,csr.length());
        } catch (RuntimeException e) {
            throw readFailure(e);
        }
    }

    /** Creates a Lexer using an SMT configuration object and a source for
     * characters
     */
    public Lexer(SMT.Configuration smtConfig, ISource src) {
        this.smtConfig = smtConfig;
        this.source = src;
        if (src != null) {
            this.csr = src.chars();
            this.matcher = combined.matcher(this.csr);
        } else {
            this.csr = null;
            this.matcher = null;
        }
    }

    /** The tokens of the text, read under the given configuration, the last being the end of input. Each token
     *  has its source text and leading trivia; a lexical error is an error token. */
    public static java.util.List<ILexToken> tokens(SMT.Configuration smtConfig, String text) {
        Lexer lexer = new Lexer(smtConfig, smtConfig.smtFactory.createSource(text, null));
        java.util.List<ILexToken> list = new java.util.ArrayList<>();
        try {
            ILexToken t;
            do {
                try {
                    t = lexer.getToken();
                } catch (AbortInputException e) {
                    // nothing throws it at present (#268)
                    org.smtlib.Utils.jacocoNeverExecuted();
                    int end = lexer.matcher.regionStart();
                    t = lexer.setPos(lexer.new LexError("Input aborted"), lexer.tokenPos(end - 1, end));
                }
                list.add(t);
            } while (!t.isEOD());
        } catch (IOException | ParserException e) {
            throw new IllegalStateException("reading a string cannot fail", e);
        }
        return list;
    }

    /** A lexical token class for single punctuation characters. */
    protected class LexToken implements IPLexToken {
        private String chars;
        private IPos pos;
        @Override
        public IPos pos() { return pos; }
        /** Creates a one-character token with text {@code s} at code-point position {@code cp}. */
        public LexToken(String s, int cp) { // FIXME - factory? or Lexer.pos?
            chars = s.intern();
            pos = tokenPos(cp,cp+1);
        }
        @Override public boolean isError() { return false; }
        @Override public boolean isLP()  { return IPLexToken.LP.equals(chars); }
        @Override public boolean isRP()  { return IPLexToken.RP.equals(chars); }
        @Override
        public String toString() { return chars; }
        @Override
        public String kind() { return chars; }
    }

    /** Creates a lexical token for a left parenthesis at the given position */
    public LexToken LP(int cpos) { return new LexToken(IPLexToken.LP,cpos); }
    /** Creates a lexical token for a right parenthesis at the given position */
    public LexToken RP(int cpos) { return new LexToken(IPLexToken.RP,cpos); }
    /** Creates a lexical token for a end-of-data at the given position */
    public LexToken EOD(int cpos) { return new EOD(cpos); }

    private static final String EOD_KIND = "eod".intern();

    /** A class that represents a lexical token corresponding to the end of input */
    private class EOD extends LexToken implements IPLexToken {

        /** Creates an instance of an end-of-data token at the given character position */
        public EOD(int cpos) {
            super(EMPTY,cpos);
        }

        @Override public boolean isLP()  { return false; }
        @Override public boolean isRP()  { return false; }
        @Override public boolean isEOD() { return true; }
        @Override
        public String kind() {
            return EOD_KIND;
        }
        /** The end-of-input character (control-D) if the input has one here, else empty */
        @Override
        public String sourceText() {
            if (pos().source() == null) return null;
            return charIs(pos().charStart(), '\004') ? "\004" : EMPTY;
        }
    }

    /** A handle to the parent SMTConfig object, in order to see command-line options
     * etc. that are fields of smtConfig */
    final private SMT.Configuration smtConfig;

    /** The Matcher used to do lexical scanning */
    final protected Matcher matcher;

    /** The position of a vertical tab or form feed, outside a comment, in the white space before the
     *  token last scanned, or null: \p{Space} reads them as white space, which SMT-LIB's white space
     *  is not; the Parser reports them (the Lexer reports nothing itself, #148) */
    protected /*@Nullable*/ IPos badWhitespace;

    /** The source of input used in this lexer; typically a different
     * lexer object will be used for each source (e.g. different file, string,
     * etc.) of input data.
     */
    final private ISource source;

    /** The source of input used in this lexer; typically a different
     * lexer object will be used for each source (e.g. different file, string,
     * etc.) of input data.
     */
    final public ISource source() { return source; }

    /** The CharSequence corresponding to the source object */
    final protected CharSequence csr;

    // These are regular expressions (as used by Pattern) for 
    // scanning the input text into the SMT-LIB concrete syntax tokens.
    // Note that backslashes are doubled because Java uses them as escape
    // characters; they are also used by Pattern as escape characters.

    // The implementation uses Pattern and Matcher as an easily implemented syntax scanner.
    // However, it may not be very efficient - for example, the regex for 
    // a string does a stack overflow for long strings.  That is why the 
    // implementation below is special for that case.

    /** Pattern regular expression for SMT-LIB whitespace */
    private final static String rgxWhiteSpace = "[\\p{Space}]+"; // includes line termination
    /** Pattern regular expression for SMT-LIB comment */
    private final static String rgxComment = ";.*";              // be sure dot does not include line termination
    /** Pattern regular expression for SMT-LIB numeral */
    private final static String rgxNumeral = "0|[1-9][0-9]*";
    /** Pattern regular expression for an invalid SMT-LIB numeral or decimal (that has leading zeros) */
    private final static String rgxLeadingZero = "0+(?:0|[1-9][0-9]*)(?:\\.[0-9]+)?";
    /** Pattern regular expression for SMT-LIB binary literal */
    private final static String rgxBinary = "#b([01]+)";
    /** Pattern regular expression for SMT-LIB hex literal */
    private final static String rgxHex = "#x([0-9a-fA-F]+)";
    /** Pattern regular expression for SMT-LIB string (except for the enclosing quotes) */
    // Not actually used now - instead we match the first " with the Matcher and then match the rest by hand
    private final static String rgxStringLiteral = "\"(?:[!#-\\[\\]-~ \t\r\n]|\\\\\\\\|\\\\\")*\"";
    /** Pattern regular expression for an invalid SMT-LIB string (presuming the valid string does not match) */
    // Unterminated or otherwise invalid strings are now found by the hand-coded string matcher
    private final static String rgxInvalidString = "(?:[!#-~ \t\r\n])*";
    /** Pattern regular expression for SMT-LIB decimal literal */
    private final static String rgxDecimal = "(?:0|[1-9][0-9]*)(?:\\.[0-9]+)?"; // the use of ( is non-capturing
    /** Pattern regular expression for SMT-LIB symbol (without bars) */
    private final static String rgxSymbol = "[a-zA-Z_~!@$%^&*+=<>.?/\\-][0-9a-zA-Z_~!@$%^&*+=<>.?/\\-]*";
    /** Pattern regular expression for SMT-LIB symbol enclosed in bars; characters 128 and beyond are
     * rejected afterwards for SMT-LIB 2.0 (see quotedSymbolError) */
    private final static String rgxQuotedSymbol = "\\|[0-9a-zA-Z_~!@$%^&*+=<>.?/\"'(),:;{}#`\\[\\] \t\r\n\\-\\u0080-\\x{10FFFF}]*\\|";
    /** Pattern regular expression for invalid SMT-LIB unterminated bar-symbol */
    private final static String rgxNonTermQuotedSymbol = "\\|[0-9a-zA-Z_~!@$%^&*+=<>.?/\"'(),:;{}#`\\[\\] \t\r\n\\-\\u0080-\\x{10FFFF}]*";
    /** Pattern regular expression for SMT-LIB keyword (colon beginning) */
    private final static String rgxKeyword = ":[0-9a-zA-Z_~!@$%^&*+=<>.?/\\-]+";
    /** Pattern regular expression for SMT-LIB sequence of non-white space */
    private final static String rgxAnyNonWS = "[\\S&&[^;\\(\\)]][\\S&&[^;\\(\\)]]*"; // Any sequence of non-whitespace, not beginning with ( ) ;
    /** Pattern regular expression for detecting the end of input */
    private final static String rgxEndOfInput = "\\z|\\004";
    /** Pattern regular expression for checking that a sequence of digits is not followed by other non-white space, non-comment, non-parenthesis characters */
    private final static String trailer = "(?:[\\s\\(\\);]|$)";

    /** 
     * This composite regular expression matches tokens in the SMTLIB input.  It first gobbles up any
     * whitespace and comments, and then gets one instance of a token.  For the most part, the
     * fact the + and * are greedy ensures that tokens are not prematurely ended.
     * But, there are three items to note:
     * 1) when scanning for Numerals and Decimals, the scanner has to be sure that the token
     * is followed by whitespace, parentheses or a comment.  It is not allowed to have 
     * other characters immediately after a numeral.  But the characters that follow are not part
     * of the Numeral or Decimal and have to be rescanned.
     * 2) It appears that in interpreting the regular expression, if two alternatives
     * match, it is the textually earlier one in the regex that is reported as matching
     * via matcher.group(int).  Thus we include a catch-all error token as the last element of
     * the set of alternatives, so that there is always something that matches.
     * 3) The regex for a SMT-LIB string literal (rgxStringLiteral) is accurate, but causes stack overflow on 
     * long (>~1000 characters) strings.  One would not think that there was a recursive call
     * for each character, but it appears that there is.  It may be that a redesign of the regex 
     * would help, but instead, I just changed the regex to match the opening quote - then we
     * scan the string by hand and adjust the matcher position afterwards (see the matcher.group(k=7) case in getNextToken()).
     */
    public static final Pattern combined = Pattern.compile(
            "((?:" + rgxWhiteSpace + "|" + rgxComment + ")*)((" // group 1: first skip all whitespace and comments // group 2: the whole token
                + "\\(" + ")|("                                 // group 3: left parenthesis
                + "\\)" + ")|("                                 // group 4: right parenthesis
                + rgxNumeral + ")" + trailer + "|("             // group 5: numeral
                + rgxSymbol  + ")|("                            // group 6: symbol
                //+ rgxStringLiteral + ")|("                    // group 7: string literal -- see point (3) in the javadoc comment
                + "\""        + ")|("                           // group 7: string  - just matches the opening character - see code below and comment above
                + rgxQuotedSymbol + ")|("                       // group 8: quoted symbol
                + rgxKeyword + ")|("                            // group 9: keyword
                + rgxDecimal + ")" + trailer + "|("             // group 10: decimal
                + rgxBinary  + ")" + trailer + "|("             // group 11,12: binary literal
                + rgxHex  + ")" + trailer + "|("                // group 13,14: hex literal
                + rgxEndOfInput + ")|("                         // group 15: end of input
                + rgxNonTermQuotedSymbol + ")|("                // group 16: error - non terminated quoted symbol
                + rgxLeadingZero + ")" + trailer + "|"          // group 17: invalid leading zero
                + "\"(" + rgxInvalidString + ")\"" + "|("       // group 18: invalid string // NO LONGER MATCHES SINCE CHANGING THE STRING MATCHING
                + rgxAnyNonWS + ")"                             // group 19: error symbol
                + "|([ \t\r\n]+)"                               // group 20: whitespace, a guard (see getToken)
        +   ")"  );

    /** A pattern to skip up to the end of the line */
    final public static Pattern skipThroughEndOfLine = Pattern.compile(".*");

    // We need lexical tokens that inherit from ILexToken so they can be returned uniformly from
    // getToken(); they also need to actually be the tokens used in the Parser (i.e. from org.smtlib.impl.*);
    // and they are S-expression tokens in this concrete syntax.  So we do this inheritance structure.
    // It works fine with one drawback: within the lexer we are directly allocating (with 'new') instances
    // of these tokens (as well as the punctuation tokens), rather than using a factory; we cannot readily
    // substitute a different set of Parser token classes.
    // TODO: Devise a new lexer factory for this purpose.

    private static class LexSymbol extends Symbol implements ILexToken, ISexpr.IToken<String> {
        public LexSymbol(String n) { super(n); }
        @Override public String kind() { return "symbol"; }
    }

    private static class LexNumeral extends Numeral implements ILexToken, ISexpr.IToken<BigInteger> {
        public LexNumeral(BigInteger n) { super(n); }
        @Override public String kind() { return "numeral"; }
    }

    private static class LexDecimal extends Decimal implements ILexToken, ISexpr.IToken<BigDecimal> {
        public LexDecimal(BigDecimal n) { super(n); }
        @Override public String kind() { return "decimal"; }
    }

    private static class LexStringLiteral extends StringLiteral implements ILexToken, ISexpr.IToken<String> {
        public LexStringLiteral(SMT.Configuration smtConfig, String n, boolean quoted) { super(smtConfig,n,quoted); }
        @Override public String kind() { return "string-literal"; }
    }

    private static class LexBinaryLiteral extends BinaryLiteral implements ILexToken, ISexpr.IToken<String> {
        public LexBinaryLiteral(String n) { super(n); }
        @Override public String kind() { return "binary"; }
    }

    private static class LexHexLiteral extends HexLiteral implements ILexToken, ISexpr.IToken<String> {
        public LexHexLiteral(String n) { super(n); }
        @Override public String kind() { return "hex-literal"; }
    }

    private static class LexKeyword extends Keyword implements ILexToken, ISexpr.IToken<String> {
        public LexKeyword(String n) { super(n); }

        @Override
        public boolean isOK() { return false; }

        @Override
        public boolean isError() { return false; }
    }

    private class LexError extends org.smtlib.impl.SMTExpr.Error implements ILexToken, ISexpr.IToken<String> {
        /** Where the error is, if a character within the token; else null */
        private final /*@Nullable*/ IPos errorPos;

        public LexError(String n) { this(n, null); }

        /** An error token whose error is at errorPos, within the token */
        public LexError(String n, /*@Nullable*/ IPos errorPos) { super(n); this.errorPos = errorPos; }

        @Override public String kind() { return "error"; }

        @Override public IPos errorPos() { return errorPos != null ? errorPos : pos(); }

        @Override
        public boolean isOK() { return false; }

        @Override
        public boolean isError() { return true; }

        /** For debugging only - not general printing */
        @Override
        public String toString() { return "Error: " + smtConfig.utils.quote(value()); }
    }

    /** Sets the position of an AST node and returns it; while tokens are being recorded (see
     *  sourceEntries), a node that is not itself a token also takes as its sourceTokens the recorded
     *  tokens within pos that no child holds, since children are positioned before their parent (#92) */
    protected <T extends IPosable> T setPos(T t, IPos pos) {
        t.setPos(pos);
        if (claimNodes && sourceEntries != null && pos != null && !(t instanceof ILexToken)) claim(t, pos);
        return t;
    }

    /** While a command is parsed, the tokens consumed and (if claimNodes) the positioned nodes, in
     *  source order, that no positioned node has yet taken as its own; else null */
    protected /*@Nullable*/ java.util.List<Object> sourceEntries;

    /** Whether positioned nodes take their tokens as sourceTokens (SMT.Configuration.sourceTokens) */
    protected boolean claimNodes;

    /** The start of a recorded token or node */
    private static int entryStart(Object entry) {
        IPos p = entry instanceof ILexToken t ? t.pos() : ((IPosable)entry).pos();
        return p.charStart();
    }

    /** Where a child node begins among its parent's sourceTokens: an empty token at the child's first token,
     *  whose leading trivia is the child's (#92). It is not printed; if an edit replaces the child, its
     *  replacement takes that leading trivia. */
    public static final class ChildStart implements ILexToken {
        private final IPos pos;
        /** A marker at the given token, the first of a child node */
        ChildStart(ILexToken first) {
            IPos p = first.pos();
            pos = new TokenPos(first.triviaStart(), p.charStart(), p.charStart(), p.source());
        }
        @Override public IPos pos() { return pos; }
        @Override public String kind() { return "child"; }
        @Override public boolean isError() { return false; }
    }

    /** Gives node, positioned at pos, the recorded tokens within pos as its sourceTokens, with a ChildStart for
     *  each child node, replacing the entries within pos by node itself (so a child's tokens are not its
     *  parent's) */
    private void claim(IPosable node, IPos pos) {
        java.util.List<Object> entries = sourceEntries;
        int first = entries.size();
        while (first > 0 && entryStart(entries.get(first - 1)) >= pos.charStart()) first--;
        java.util.List<Object> taken = entries.subList(first, entries.size());
        java.util.List<ILexToken> own = new java.util.ArrayList<>(taken.size());
        java.util.List<Object> after = null;
        for (Object e : taken) {
            if (e == node) {
                // positioned again (with a wider range): keep what it already has
                java.util.List<ILexToken> had = node.sourceTokens();
                if (had != null) own.addAll(had);
            } else if (entryStart(e) < pos.charEnd()) {
                if (e instanceof ILexToken t) own.add(t);
                else if (e instanceof IPosable child) {
                    java.util.List<ILexToken> its = child.sourceTokens();
                    if (its != null && !its.isEmpty()) own.add(new ChildStart(its.get(0)));
                }
            } else {
                if (after == null) after = new java.util.ArrayList<>();
                after.add(e);
            }
        }
        taken.clear();
        entries.add(node);
        if (after != null) entries.addAll(after);
        node.setSourceTokens(java.util.List.copyOf(own));
    }

    /** Holds the lookahead token - should only be read and written by peekToken/getToken;
     * value is null if we have not gotten the next lexical token yet. */
    private /*@Nullable*/ ILexToken nextToken = null;

    /** Returns the next lexical token without consuming it;
     * a subsequent call to getToken will return the same token.
     * @throws ParserException if something bad or an intentional abort happens
     */
    public ILexToken peekToken() throws IOException, ParserException {
        if (nextToken == null) nextToken = scanToken();
        return nextToken;
    }

    /** Returns the next lexical token; if the token returned matches the given
     * class (or is a subclass), then the scanner is advanced; if the token does
     * not match, the scanner is not advanced.
     * @throws ParserException if something bad or an intentional abort happens
     */
    public ILexToken getToken(Class<?> clazz) throws IOException, ParserException {
        ILexToken token = peekToken();
        if (clazz.isAssignableFrom(token.getClass())) {
            return getToken();
        }
        return token;
    }

    /** Returns the position of the next character to be read; at the end of a CharSequenceInfinite input, one
     *  past it, since the end of input counts as one position there (as did the end character it once held) */
    public int currentPos() {
        int p = matcher.regionStart();
        return csr instanceof CharSequenceInfinite && p == csr.length() ? p + 1 : p;
    }

    /** Returns true if the next token is the end-of-data */
    public boolean isEOD() throws IOException, ParserException {
        return peekToken().isEOD();
    }


    /** Reads and discards tokens until an unmatched right parenthesis or end-of-data is read
     * @return the position of the right parenthesis or end-of-data
     */
    public IPos skipThruRP() throws IOException, ParserException {
        int n = 1;
        ILexToken t;
        while (!isEOD()) {
            t = getToken();
            if (t.isLP()) ++n;
            else if (t.isRP()) { --n; if (n == 0) return t.pos(); }
        }
        return getToken().pos(); 
    }

    /** Returns true if the next token is a left parenthesis (without consuming it) */
    public boolean isLP() throws IOException, ParserException {
        return peekToken().isLP();
    }

    /** Returns true if the next token is a right parenthesis (without consuming it) */
    public boolean isRP() throws IOException, ParserException {
        return peekToken().isRP();
    }

    /** Creates an IPos object with the given start and end and the source for this Lexer */
    public IPos pos(int start, int end) {
        return new Pos(start,end,source);
    }

    /** The position of a token, holding where its leading white space and comments begin (#92) */
    public static class TokenPos extends Pos {
        /** Where the token's leading white space and comments begin; moved forward if the thing parsed before
         *  the token takes the rest of its line as trailing trivia after the token is looked ahead at */
        public int triviaStart;

        /** Creates a token position for [start,end) in source, with leading trivia from triviaStart */
        public TokenPos(int triviaStart, int start, int end, /*@Nullable*/ ISource source) {
            super(start, end, source);
            this.triviaStart = triviaStart;
        }
    }

    /** Where the token being scanned, with its leading white space and comments, begins */
    private int scanStart;

    /** The position of the token being scanned, with where its leading white space and comments begin */
    private IPos tokenPos(int start, int end) {
        return new TokenPos(scanStart, start, end, source);
    }

    /** For SMT-LIB 2.0, which allows only ASCII in quoted symbols, returns an error token at the first
     * character 128 or beyond in the given bar-quoted text (starting at offset start); otherwise null. */
    private /*@ nullable */ ILexToken quotedSymbolError(String text, int start) {
        if (smtConfig.atLeastVersion(SMT.Configuration.SMTLIB.V25)) return null;
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            if (c >= 128) {
                return setPos(new LexError("Invalid character: ASCII(decimal) = " + (int)c, pos(start + i, start + i + 1)),
                        tokenPos(start, start + text.length()));
            }
        }
        return null;
    }

    /** Reads the rest of the line after the token last consumed: spaces and tabs, then a comment, then a
     *  line break; returns where that ends, the start of the next token's leading trivia (#92). If the
     *  next token has already been looked ahead at, that text is taken from its leading trivia. Reads
     *  no further than the end of the line, so it does not wait for more interactive input. */
    public int scanTrailing() throws IOException {
        try {
            if (nextToken != null) {
                if (!(nextToken.pos() instanceof TokenPos tp)) return -1;
                tp.triviaStart = lineEnd(tp.triviaStart, tp.charStart());
                lineDone = endsLine(tp.triviaStart);
                return tp.triviaStart;
            }
            int i = lineEnd(matcher.regionStart(), csr.length());
            matcher.region(i, csr.length());
            lineDone = endsLine(i);
            return i;
        } catch (RuntimeException e) {
            throw readFailure(e);
        }
    }

    /** If the next input, after white space, is a comment, reads it through its line break and returns
     *  {where the white space begins, where the comment begins, where it ends, where its line break ends};
     *  else returns null, having consumed nothing. Reads no further than the comment's line, so it does
     *  not wait for more interactive input (#92). */
    public /*@Nullable*/ int[] scanCommentLine() throws IOException {
        try {
            int start, stop;
            TokenPos tp = null;
            if (nextToken != null) {
                if (!(nextToken.pos() instanceof TokenPos p)) return null;
                tp = p;
                start = tp.triviaStart;
                stop = tp.charStart();
            } else {
                start = matcher.regionStart();
                stop = csr.length();
            }
            int i = start;
            while (i < stop && hasChar(i) && Character.isWhitespace(csr.charAt(i))) i++;
            if (!(i < stop && charIs(i, ';'))) return null;
            int e = i;
            while (e < stop && hasChar(e) && !charIs(e, '\n') && !charIs(e, '\r')) e++;
            int after = e;
            if (after < stop && charIs(after, '\r')) {
                after++;
                if (after < stop && charIs(after, '\n')) after++;
            } else if (after < stop && charIs(after, '\n')) {
                after++;
            }
            if (tp != null) tp.triviaStart = after;
            else matcher.region(after, csr.length());
            lineDone = endsLine(after);
            return new int[]{start, i, e, after};
        } catch (RuntimeException ex) {
            throw readFailure(ex);
        }
    }

    /** Whether there is a character at the given index */
    private boolean hasChar(int index) {
        try {
            if (index >= csr.length()) return false;
            csr.charAt(index);
            return true;
        } catch (CharSequenceInfinite.EndOfInputException e) {
            return false;
        }
    }

    /** Whether the character at the given index is c; false at or beyond the end of input */
    private boolean charIs(int index, char c) {
        try {
            return index < csr.length() && csr.charAt(index) == c;
        } catch (CharSequenceInfinite.EndOfInputException e) {
            return false;
        }
    }

    /** Whether scanTrailing last read through a line break, with no token scanned since: abortLine then has
     *  nothing to skip (a token looked ahead at before scanTrailing is on a later line) */
    private boolean lineDone = false;

    /** Whether the text before position i is a line break */
    private boolean endsLine(int i) {
        return i > 0 && (charIs(i - 1, '\n') || charIs(i - 1, '\r'));
    }

    /** Where the rest of the line from i ends (spaces and tabs, a comment, a line break), at most at stop */
    private int lineEnd(int i, int stop) {
        while (i < stop && (charIs(i, ' ') || charIs(i, '\t'))) i++;
        if (i < stop && charIs(i, ';')) {
            while (i < stop && !charIs(i, '\n') && !charIs(i, '\r') && hasChar(i)) i++;
        }
        if (i < stop && charIs(i, '\r')) {
            i++;
            if (i < stop && charIs(i, '\n')) i++;
        } else if (i < stop && charIs(i, '\n')) {
            i++;
        }
        return i;
    }

    /** Returns the next lexical token, advancing the scanner.
     * @throws ParserException if something bad or an intentional abort happens
     */
    public ILexToken getToken() throws IOException, ParserException {
        ILexToken token = nextToken != null ? nextToken : scanToken();
        nextToken = null;
        // The end of input is not recorded: it is not part of any command, and it holds the trailing trivia
        if (sourceEntries != null && !token.isEOD()) sourceEntries.add(token);
        if (token.isLP()) ++depth;
        else if (token.isRP()) --depth;
        return token;
    }

    /** Scans the next token, without consuming it */
    private ILexToken scanToken() throws ParserException, IOException {
        try {
            lineDone = false;
            scanStart = matcher.regionStart();
            return getNextToken();
        } catch (RuntimeException e) {
            throw readFailure(e);
        }
    }

    /** The number of left parentheses consumed less the number of right parentheses */
    protected int depth = 0;

    /** Reads and discards tokens until depth is at most the given value (the right parenthesis that brings it
     *  there is consumed) or the next token is the end of input */
    public void skipToDepth(int d) throws IOException, ParserException {
        while (depth > d && !isEOD()) getToken();
    }

    /** The IOException a CharSequenceInfinite wraps (CharSequence.charAt cannot throw a checked
     *  exception) when reading input fails; any other RuntimeException is rethrown */
    private static IOException readFailure(RuntimeException e) {
        if (e.getCause() instanceof IOException) return (IOException)e.getCause();
        throw e;
    }

    /** Scans the next token from this Lexer's source, advancing its matcher; getToken() and
     *  peekToken() add the lookahead */
    protected ILexToken getNextToken() throws ParserException {
        ILexToken token = null;
        boolean found;
        try {
            found = matcher.lookingAt();
        } catch (CharSequenceInfinite.EndOfInputException e) {
            // The match ran into the end of input, whose position is now known: match again, up to it
            matcher.region(matcher.regionStart(), csr.length());
            found = matcher.lookingAt();
        }
        if (found) {
            if (matcher.groupCount() >= 1 && matcher.end(1) != matcher.start(1)) {
                String full = matcher.group(1);
                int fullStart = matcher.start(1);
                for (int i = 0; i < full.length(); i++) {
                    char c = full.charAt(i);
                    if (c == ';') { // a comment may contain anything up to the line end
                        while (i + 1 < full.length() && full.charAt(i + 1) != '\n' && full.charAt(i + 1) != '\r') i++;
                    } else if (c == '\u000B' || c == '\f') {
                        badWhitespace = pos(fullStart + i, fullStart + i + 1);
                        break;
                    }
                }
            }
            int end = matcher.end(2);
            //            System.out.println("MATCHED RANGE " + matcher.start() + " " + matcher.end() + " !" + matcher.group() + "!");
            //            for (int i=3; i<=matcher.groupCount(); i++) {
            //                if (matcher.group(i) != null) { 
            //                    System.out.println("MATCHED " + i + " RANGE " + matcher.start(i) + " " + matcher.end(i) + " !" + matcher.group(i) + "!" + (int)matcher.group(i).charAt(0));
            //                }
            //            }
            int k;
            IPos pos;
            String matched = null;
            if ((matched = matcher.group(k=3)) != null) {
                token = this.LP(matcher.start(k));
            } else if ((matched = matcher.group(k=4)) != null) {
                token = this.RP(matcher.start(k));
            } else if ((matched = matcher.group(k=5)) != null) { // numeral
                pos = tokenPos(matcher.start(k),matcher.end(k));
                token = setPos(new LexNumeral(new BigInteger(matched)),pos);
                end = matcher.end(k);
            } else if ((matched = matcher.group(k=6)) != null) { // simple symbol
                pos = tokenPos(matcher.start(k),matcher.end(k));
                token = setPos(new LexSymbol(matched),pos);
            } else if ((matched = matcher.group(k=8)) != null) { // bar-quoted symbol
                pos = tokenPos(matcher.start(k),matcher.end(k));
                token = quotedSymbolError(matched, matcher.start(k));
                if (token == null) token = setPos(new LexSymbol(matched),pos);
            } else if ((matched = matcher.group(k=7)) != null) { // string 
                // The match is just to the initial quote
                int begin = matcher.start(k); // position of the initial quote
                int p = begin;
                // The first invalid character, if any: the string is then a LexError at it
                String invalid = null;
                IPos invalidPos = null;
                try {
                    if (smtConfig.atLeastVersion(SMT.Configuration.SMTLIB.V25)) { // Version 2.5ff
                        while (true) {
                            p++;
                            char c = csr.charAt(p);
                            if (c == '"') {
                                if (charIs(p+1, '"')) {
                                    p++;
                                } else {
                                    end = p+1;
                                    matched = csr.subSequence(begin,end).toString();
                                    pos = tokenPos(begin,end);
                                    token = invalid == null ? setPos(new LexStringLiteral(smtConfig,matched,true),pos)
                                            : setPos(new LexError(invalid,invalidPos),pos);
                                    break;
                                }
                            } else {
                                if (c >= ' ' && c <= '~') continue;
                                if (c == '\t' || c == '\r' || c == '\n') continue;
                                if (c >= 128) continue; // Version 2.5, but only within comments, string literals, quoted symbols
                                if (invalid == null) {
                                    invalid = "Invalid character: ASCII(decimal) = " + (int)c;
                                    invalidPos = pos(p,p+1);
                                }
                                continue;
                            }
                        }
                    } else if (SMT.Configuration.SMTLIB.V20 == smtConfig.smtlib) { // Version 2.0
                        while (true) {
                            p++;
                            char c = csr.charAt(p);
                            if (c == '\\') {
                                // This snippet only identifies the string literal's lexical
                                // boundary -- skip past the escaped character (whatever it is)
                                // so an escaped \" can't prematurely end the token. Unescaping
                                // and validation are done elsewhere, in Utils.unescape(), once
                                // the full raw token text is available; V2.0's escaping is
                                // genuinely permissive (\x for any x is valid, not an error per
                                // spec), so there is nothing to flag here.
                                c = csr.charAt(++p);
                            } else if (c == '"') {
                                end = p+1;
                                matched = csr.subSequence(begin,end).toString();
                                pos = tokenPos(begin,end);
                                token = invalid == null ? setPos(new LexStringLiteral(smtConfig,matched,true),pos)
                                        : setPos(new LexError(invalid,invalidPos),pos);
                                break;
                            } else {
                                if (c >= ' ' && c <= '~') continue;
                                if (c == '\t' || c == '\r' || c == '\n') continue;
                                if (invalid == null) {
                                    invalid = "Invalid character: ASCII(decimal) = " + (int)c;
                                    invalidPos = pos(p,p+1);
                                }
                                continue;
                            }
                        }
                    }
                } catch (IndexOutOfBoundsException e) {
                    // The input ends (charAt throws at its end) before the closing quote
                    end = p;
                    matched = csr.subSequence(begin,end).toString();
                    pos = tokenPos(begin,end);
                    token = setPos(new LexError("String literal is not terminated: " + matched),pos);
                }
            } else if ((matched = matcher.group(k=9)) != null) { // colon-initiated keyword
                pos = tokenPos(matcher.start(k),matcher.end(k));
                token = setPos(new LexKeyword(matched),pos);
            } else if ((matched = matcher.group(k=10)) != null) { // decimal
                pos = tokenPos(matcher.start(k),matcher.end(k));
                // FIXME - use a factory everywhere?
                token = setPos(new LexDecimal(new BigDecimal(matched)),pos);
                end = matcher.end(k);
            } else if ((matched = matcher.group(k=11)) != null) {
                pos = tokenPos(matcher.start(k),matcher.end(k));
                token = setPos(new LexBinaryLiteral(matcher.group(k+1)),pos);
                end = matcher.end(k);
            } else if ((matched = matcher.group(k=13)) != null) {
                pos = tokenPos(matcher.start(k),matcher.end(k));
                token = setPos(new LexHexLiteral(matcher.group(k+1)),pos);
                end = matcher.end(k);
            } else if ((matched = matcher.group(k=15)) != null) {
                pos = tokenPos(matcher.start(k),matcher.end(k));
                token = this.EOD(matcher.start(k));
            } else if ((matched = matcher.group(k=16)) != null) {
                pos = tokenPos(matcher.start(k),matcher.end(k));
                token = quotedSymbolError(matched, matcher.start(k));
                if (token == null) token = setPos(new LexError("Bar(|)-enclosed symbol is not terminated: " + matched),pos);
            } else if ((matched = matcher.group(k=17)) != null) {
                pos = tokenPos(matcher.start(k),matcher.end(k));
                String msg = "Incorrect format for a number - no leading zeros allowed: ";
                token = setPos(new LexError(msg + matched),pos);
                end = matcher.end(k);
            } else if ((matched = matcher.group(k=18)) != null) {
                // This case no longer matches since we made a special case of string matching.
                pos = tokenPos(matcher.start(k),matcher.end(k));
                token = setPos(new LexError(matched),pos);
                matcher.region(end,csr.length());
                // FIXME - decide whether to throw exceptions or emit error messages and error tokens
                throw new SyntaxException(token.pos(),("Invalid string: " + matched));
            } else if ((matched = matcher.group(k=19)) != null) {
                pos = tokenPos(matcher.start(k),matcher.end(k));
                if (matched.charAt(0) < ' ') matched = "(ASCII char " + (int)matched.charAt(0) + " (decimal))";
                token = setPos(new LexError("Invalid token: " + matched),pos);
            } else if ((matched = matcher.group(k=20)) != null) {
                // A guard, not known to be reached (no test reaches it): group 1 takes all
                // whitespace and comments, after which some token group always matches
                matcher.region(end,csr.length());
                return getNextToken();
            } else {
                // Nothing matched - this should not have happened.
                // lookingAt should not have returned true if no group matched
                // Check that all alternatives are represented in the cases above
                int b = matcher.regionStart();
                int e = matcher.regionEnd();
                String s = csr.subSequence(b,e > b+100? b+100: e).toString();
                if (matcher.group(1) != null) end = matcher.end(1);
                else end = matcher.end();
                matcher.region(end > b? end: b+1,csr.length());
                throw new SMT.InternalException("Failed to report which regular expression matched: "
                        + " " + b + " " + e + " " + s);
            }
            matcher.region(end,csr.length());
        } else {
            // The matcher did not find a match starting at matcher.regionStart(). A guard, not
            // known to be reached (no test reaches it): the catch-all error group 19 matches any
            // character that no other group does. Skip one character and try again.
            int b = matcher.regionStart();
            int e = matcher.regionEnd();
            matcher.region(b+1,e);
            return getNextToken();
        }
        return token;
    }


}
