/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.sexpr;

import java.io.StringWriter;
import java.io.Writer;
import java.util.List;

import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.ILogic;
import org.smtlib.INode;
import org.smtlib.IPos;
import org.smtlib.IResponse;
import org.smtlib.ISort;
import org.smtlib.ITheory;
import org.smtlib.IVisitor;
import org.smtlib.SMT;

/**
 * Prints a parsed tree as its source text (#92). Every node is printed as Printer prints it, from its
 * fields; where Printer writes a parenthesis or keyword of a node with sourceTokens (see
 * SMT.Configuration.sourceTokens), the node's next such token is printed instead, with its leading
 * white space and comments. A leaf token prints its source text. So an edited tree prints its new
 * children, and a node built in code is laid out as Printer lays it out. A token's leading white space and
 * comments are printed when the output before it is source text, or when it is in place in a node already
 * printing from source; so a parsed node inside a node built in code is printed without them. Positions are
 * used only to read source text: they refer to where each token came from, not to where it is printed.
 * The Trivia option selects which of a token's leading white space and comments are printed. With COMMENTS
 * or NOTRIVIA, what {@link #print} prints is laid out (see {@link Layout}) in the given width and indentation.
 * Printer itself never prints source text, so the solver translators that extend it cannot.
 */
public class SourcePrinter extends Printer {

    /** Which of a token's leading white space and comments are printed */
    public enum Trivia {
        /** All of them, as in the source */
        ALL,
        /** The comments; tokens are otherwise single-spaced and, by print, laid out (see Layout) */
        COMMENTS,
        /** None; tokens are single-spaced (no space after a left parenthesis or before a right one) and,
         *  by print, laid out */
        NOTRIVIA
    }

    /** Which of a token's leading white space and comments are printed */
    private final Trivia trivia;

    /** Whether the output so far ends with source text */
    private boolean afterSource;

    /** The last character this printer printed, or 0 if none */
    private char last;

    /** Whether print adds a command's trailing trivia */
    private final boolean outerTrivia;

    /** The default line width */
    public static final int DEFAULT_WIDTH = 120;

    /** The default indentation step */
    public static final int DEFAULT_INDENT = 2;

    /** The line width for layout; 0 means unlimited */
    private final int width;

    /** The indentation step for layout */
    private final int indent;

    /** While print lays out a node (Trivia COMMENTS or NOTRIVIA), what is printed; else null */
    private /*@Nullable*/ Layout layout;

    /** Whether the last command printed with outerTrivia had no trailing trivia, so that the next token's
     *  leading trivia begins on its line */
    private boolean midLine = false;

    /** Whether the leading trivia of the next token laid out begins on a line already printed */
    private boolean continueLine = false;

    /** Creates a printer writing to w that prints the given trivia; if outerTrivia, the first token
     *  printed has its leading trivia, and print adds a command's trailing trivia (so commands printed
     *  one after another reproduce their input). With COMMENTS or NOTRIVIA, print lays out what it prints
     *  in the given width (0 for unlimited) with the given indentation step. */
    public SourcePrinter(SMT.Configuration smtConfig, Writer w, boolean outerTrivia, Trivia trivia, int width, int indent) {
        super(smtConfig, w);
        afterSource = outerTrivia;
        this.outerTrivia = outerTrivia;
        this.trivia = trivia;
        this.width = width;
        this.indent = indent;
    }

    /** Creates a printer as above, with the default width and indentation */
    public SourcePrinter(SMT.Configuration smtConfig, Writer w, boolean outerTrivia, Trivia trivia) {
        this(smtConfig, w, outerTrivia, trivia, DEFAULT_WIDTH, DEFAULT_INDENT);
    }

    /** Creates a printer writing to w that prints all trivia; if outerTrivia, the first token printed
     *  has its leading white space and comments, and print adds a command's trailing ones */
    public SourcePrinter(SMT.Configuration smtConfig, Writer w, boolean outerTrivia) {
        this(smtConfig, w, outerTrivia, Trivia.ALL);
    }

    /** Creates a printer writing to w that prints no white space or comments before or after the node */
    public SourcePrinter(SMT.Configuration smtConfig, Writer w) {
        this(smtConfig, w, false);
    }

    /** Prints the node; if outerTrivia, followed by its trailing trivia if it is a parsed command. With
     *  COMMENTS or NOTRIVIA, the node is laid out; if outerTrivia, its text then begins with a line break if
     *  the source had a blank line before it, and ends with a line break. */
    @Override
    public <T extends INode> void print(T expr) throws IVisitor.VisitorException {
        String text = outerTrivia && expr instanceof ICommand c ? c.trailingTrivia() : null;
        if (outerTrivia && trivia != Trivia.ALL && expr instanceof ICommand.Icomment c && parsedText(c) != null) {
            // a comment on its own line, laid out as trivia (dropped with NOTRIVIA)
            if (trivia == Trivia.COMMENTS) printEnd(leadingTrivia(c) + parsedText(c) + (text == null ? "" : text));
            midLine = false;
            afterSource = true;
            return;
        }
        if (trivia != Trivia.ALL && layout == null) {
            layout = new Layout(width, indent, trivia == Trivia.COMMENTS);
            continueLine = midLine;
            try {
                super.print(expr);
                String out = layout.render(outerTrivia, text);
                // a blank line before the first command is not kept
                emit(last == 0 && out.startsWith("\n") ? out.substring(1) : out);
            } finally {
                layout = null;
            }
            midLine = outerTrivia && expr instanceof ICommand && text == null;
            afterSource = true;
            return;
        }
        super.print(expr);
        if (text == null) return;
        emit(text);
        afterSource = true;
    }

    /** Records that a command of the script was not printed (e.g. it is reported as an error instead), so that
     *  laying out what follows takes account of where in its line the command ended */
    public void skip(ICommand command) {
        midLine = outerTrivia && command.trailingTrivia() == null;
        afterSource = outerTrivia;
    }

    /** Prints the end of a script: the trivia after its last command (the end-of-input token's leading trivia,
     *  plus that token's own text), exactly with ALL, else laid out */
    public void printEnd(String text) throws IVisitor.VisitorException {
        if (trivia == Trivia.ALL) {
            emit(text);
            return;
        }
        Layout end = new Layout(width, indent, trivia == Trivia.COMMENTS);
        end.trivia(midLine ? Layout.afterLineEnd(text) : text);
        String out = end.render(true, null);
        emit(last == 0 && out.startsWith("\n") ? out.substring(1) : out);
    }

    /**
     * The script text laid out with Trivia COMMENTS or NOTRIVIA in the given width (0 for unlimited) and indentation
     * step: each command starts a line; with COMMENTS, the comments are kept, and one blank line is kept where the
     * source had any before a command or a comment. Text with a lexical error is returned unchanged. It is parsed
     * with a copy of the configuration that reports nothing.
     */
    public static String format(SMT.Configuration smtConfig, String text, Trivia trivia, int width, int indent) {
        SMT.Configuration c;
        try {
            c = smtConfig.clone();
        } catch (CloneNotSupportedException e) {
            throw new IllegalStateException(e);
        }
        c.log.clearListeners();
        c.sourceTokens = true;
        if (hasLexicalError(c, text)) return text;
        Parser p = new Parser(c, c.smtFactory.createSource(text, null));
        StringWriter w = new StringWriter();
        SourcePrinter sp = new SourcePrinter(c, w, true, trivia, width, indent);
        try {
            while (!p.isEOD()) {
                ICommand cmd = p.parseCommand();
                if (cmd != null) sp.print(cmd);
            }
            sp.printEnd(p.peekToken().leadingTrivia());
        } catch (java.io.IOException | org.smtlib.IParser.ParserException | IVisitor.VisitorException e) {
            return text;
        } catch (org.smtlib.IParser.AbortInputException e) {
            // nothing throws it at present (#268)
            org.smtlib.Utils.jacocoNeverExecuted();
            return text;
        }
        return w.toString();
    }

    /** Whether the text has an error token, white space other than space, tab, CR and LF between tokens, or text
     *  after an end-of-input character: laying it out could change how it is read */
    private static boolean hasLexicalError(SMT.Configuration c, String text) {
        Lexer lexer = new Lexer(c, c.smtFactory.createSource(text, null));
        try {
            while (true) {
                ILexToken t = lexer.getToken();
                String lead = t.leadingTrivia();
                if (t.isError() || lead == null || !isTrivia(lead)) return true;
                if (t.isEOD()) return t.triviaStart() + lead.length() + t.sourceText().length() < text.length();
            }
        } catch (java.io.IOException | org.smtlib.IParser.ParserException e) {
            return true;
        } catch (org.smtlib.IParser.AbortInputException e) {
            // nothing throws it at present (#268)
            org.smtlib.Utils.jacocoNeverExecuted();
            return true;
        }
    }

    /** Whether the text is SMT-LIB white space (space, tab, CR, LF) and comments only */
    private static boolean isTrivia(String s) {
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c == ';') {
                while (i + 1 < s.length() && s.charAt(i + 1) != '\n' && s.charAt(i + 1) != '\r') i++;
            } else if (c != ' ' && c != '\t' && c != '\r' && c != '\n') {
                return false;
            }
        }
        return true;
    }

    @Override
    public SourcePrinter newPrinter(Writer w) {
        return new SourcePrinter(smtConfig, w, false, trivia, width, indent);
    }

    @Override
    public <T extends INode> String toString(T expr) {
        return write(smtConfig, expr);
    }

    /** The source text of the node, without its leading white space and comments */
    static public <T extends INode> String write(SMT.Configuration smtConfig, T e) {
        return write(smtConfig, e, Trivia.ALL);
    }

    /** The source text of the node with the given trivia, without its own leading trivia */
    static public <T extends INode> String write(SMT.Configuration smtConfig, T e, Trivia trivia) {
        return write(smtConfig, e, trivia, DEFAULT_WIDTH);
    }

    /** The source text of the node with the given trivia, without its own leading trivia, laid out (unless
     *  trivia is ALL) in the given width (0 for unlimited) */
    static public <T extends INode> String write(SMT.Configuration smtConfig, T e, Trivia trivia, int width) {
        try {
            StringWriter w = new StringWriter();
            new SourcePrinter(smtConfig, w, false, trivia, width, DEFAULT_INDENT).print(e);
            return w.toString();
        } catch (IVisitor.VisitorException ex) {
            return "<<ERROR: " + ex.getMessage() + ">>";
        }
    }

    @Override
    protected void append(String s) throws IVisitor.VisitorException {
        if (probe != null) return;
        if (layout != null) {
            layout.atom(s, lead(""));
        } else {
            if (pendingSpace) emit(" ");
            emit(s);
        }
        pendingSpace = false;
        afterSource = false;
    }

    @Override
    protected void open() throws IVisitor.VisitorException {
        if (probe != null) return;
        ILexToken t = take("(");
        if (t != null) {
            printOwn(t);
        } else if (layout == null) {
            super.open();
        } else {
            layout.open(lead(""));
            afterSource = false;
        }
    }

    @Override
    protected void close() throws IVisitor.VisitorException {
        if (probe != null) return;
        ILexToken t = take(")");
        if (t != null) {
            printOwn(t);
        } else if (layout == null) {
            super.close();
        } else {
            layout.close(lead(""));
            afterSource = false;
        }
    }

    @Override
    protected void atom(String s) throws IVisitor.VisitorException {
        if (probe != null) {
            probe.keywords.add(s);
            return;
        }
        ILexToken t = take(s);
        if (t != null) printOwn(t);
        else super.atom(s);
    }

    /** Within a node with source tokens, the next token's leading trivia separates it, if it has them;
     *  elsewhere a space separates elements, and the next token is printed without its leading trivia */
    @Override
    protected void space() throws IVisitor.VisitorException {
        if (probe != null) return;
        if (cursor() != null) {
            if (layout == null) pendingSpace = true;
        } else if (layout == null) {
            super.space();
        } else {
            afterSource = false;
        }
    }

    /** Prints s */
    private void emit(String s) throws IVisitor.VisitorException {
        if (s.isEmpty()) return;
        super.append(s);
        last = s.charAt(s.length() - 1);
    }

    /** Prints a token's source text, preceded by its leading trivia if the output ends with source text */
    public void printToken(ILexToken t) throws IVisitor.VisitorException {
        String text = t.sourceText();
        if (text == null) throw new IVisitor.VisitorException(t.pos(), "A token without source: " + t);
        if (layout != null) {
            String lead = afterSource ? t.leadingTrivia() : "";
            if (continueLine) lead = Layout.afterLineEnd(lead);
            continueLine = false;
            lead = lead(lead);
            if (t.isLP()) layout.open(lead);
            else if (t.isRP()) layout.close(lead);
            else layout.atom(text, lead);
            afterSource = true;
            return;
        }
        if (afterSource) printTrivia(t.leadingTrivia(), t.isRP());
        else if (pendingSpace) emit(" ");
        pendingSpace = false;
        emit(text);
        afterSource = true;
    }

    /** Prints the leading trivia text of what is printed next (a right parenthesis if rp), as selected
     *  by the Trivia option */
    private void printTrivia(String text, boolean rp) throws IVisitor.VisitorException {
        if (trivia == Trivia.ALL) {
            emit(text);
            return;
        }
        if (trivia == Trivia.COMMENTS) {
            for (int i = 0; i < text.length(); i++) {
                if (text.charAt(i) != ';') continue;
                int end = i;
                while (end < text.length() && text.charAt(end) != '\n' && text.charAt(end) != '\r') end++;
                if (needsSpace()) emit(" ");
                emit(text.substring(i, end));
                emit("\n");
                i = end;
            }
        }
        if (needsSpace() && !rp) emit(" ");
    }

    /** Whether a token or comment printed next must be separated from what precedes it */
    private boolean needsSpace() {
        return last != 0 && last != '\n' && last != '(';
    }

    /** Prints a visit of a node */
    @FunctionalInterface
    protected interface Visit {
        /** Prints the node */
        Void run() throws IVisitor.VisitorException;
    }

    /** The own tokens of a node being printed, and how many of them are printed or passed */
    private static final class Cursor {
        final List<ILexToken> tokens;
        int next = 0;
        /** Whether a token of the node has been printed from source: its later tokens and children from
         *  the same source are then in place, so their leading trivia is printed */
        boolean started = false;
        /** The children Printer visits and the keywords it asks for, in a probe before the node is printed */
        final java.util.Set<Object> children = java.util.Collections.newSetFromMap(new java.util.IdentityHashMap<>());
        final java.util.Set<String> keywords = new java.util.HashSet<>();
        Cursor(List<ILexToken> tokens) {
            this.tokens = tokens;
        }
    }

    /** While a node's visit is probed (see Cursor.children), its cursor; else null. Nothing is printed then. */
    private /*@Nullable*/ Cursor probe;

    /** Leading trivia that the next token or text laid out takes, inherited from a token it replaced */
    private /*@Nullable*/ String inheritedLead;

    /** Where child e is among the not yet passed tokens of the node being printed (c): e itself if it is a leaf,
     *  or the Lexer.ChildStart at its start if it is a node; -1 if it is not there (it is new) */
    private static int anchor(Cursor c, INode e) {
        List<ILexToken> rest = c.tokens.subList(c.next, c.tokens.size());
        if (e instanceof ILexToken) return rest.indexOf(e);
        if (!(e instanceof IPos.IPosable n) || n.pos() == null) return -1;
        for (int i = 0; i < rest.size(); i++) {
            if (rest.get(i) instanceof Lexer.ChildStart m && startsAt(n, m)) return i;
        }
        return -1;
    }

    /** Whether node n begins where marker m does */
    private static boolean startsAt(IPos.IPosable n, Lexer.ChildStart m) {
        return n.pos() != null && n.pos().source() == m.pos().source() && n.pos().charStart() == m.pos().charStart();
    }

    /** If e is a new child of the node being printed that replaces one of its leaf tokens or child nodes, that
     *  token or the node's Lexer.ChildStart, which is then passed: the node's next token, when it is a leaf that
     *  is no longer a child and not a keyword, or marks a node that is no longer a child */
    private /*@Nullable*/ ILexToken replaced(INode e) {
        Cursor c = cursor();
        if (c == null || !c.started || c.next >= c.tokens.size() || anchor(c, e) >= 0) return null;
        ILexToken t = c.tokens.get(c.next);
        if (t instanceof Lexer.ChildStart m) {
            for (Object child : c.children) {
                if (child instanceof IPos.IPosable n && startsAt(n, m)) return null;
            }
        } else if (t.isLP() || t.isRP() || c.children.contains(t) || c.keywords.contains(t.sourceText())) {
            return null;
        }
        c.next++;
        return t;
    }

    /** Prints the leading trivia of t, a token that the next thing printed replaces, in its stead */
    private void inherit(ILexToken t) throws IVisitor.VisitorException {
        String lead = t.leadingTrivia();
        if (lead == null) return;
        if (layout != null) {
            inheritedLead = continueLine ? Layout.afterLineEnd(lead) : lead;
            continueLine = false;
        } else {
            printTrivia(lead, false);
            pendingSpace = false;
        }
        afterSource = false;
    }

    /** The leading trivia for the next thing laid out: inherited, else lead */
    private String lead(String lead) {
        String l = inheritedLead != null ? inheritedLead : lead;
        inheritedLead = null;
        return l;
    }

    /** For each node being printed, innermost last, its cursor, or null if it has no sourceTokens */
    private final java.util.ArrayList<Cursor> cursors = new java.util.ArrayList<>();

    /** Whether Printer asked for a space that is printed only if the next token is not printed with its
     *  leading trivia */
    private boolean pendingSpace = false;

    /** The cursor of the node being printed, or null */
    private /*@Nullable*/ Cursor cursor() {
        return cursors.isEmpty() ? null : cursors.get(cursors.size() - 1);
    }

    /** The next own token of the node being printed that is the given text (a parenthesis or keyword), which
     *  is then passed, with any before it (left over from children replaced by an edit); null if there is none */
    private /*@Nullable*/ ILexToken take(String text) {
        Cursor c = cursor();
        if (c == null) return null;
        for (int i = c.next; i < c.tokens.size(); i++) {
            ILexToken t = c.tokens.get(i);
            if (t instanceof Lexer.ChildStart) continue;
            if (text.equals("(") ? t.isLP() : text.equals(")") ? t.isRP() : text.equals(t.sourceText())) {
                c.next = i + 1;
                return t;
            }
        }
        return null;
    }

    /** Prints t, an own token of the node being printed */
    private void printOwn(ILexToken t) throws IVisitor.VisitorException {
        Cursor c = cursor();
        if (c.started) afterSource = true;
        c.started = true;
        printToken(t);
    }

    /** Whether node e is in place in the node being printed: that node has printed a token from source, and
     *  e is from the same source (so e's leading trivia is that of its place) */
    private boolean inPlace(INode e) {
        Cursor c = cursor();
        if (c == null || !c.started || !(e instanceof IPos.IPosable n) || n.pos() == null) return false;
        IPos p = c.tokens.get(0).pos();
        return p != null && n.pos().source() == p.source();
    }

    /** Prints node e by printer, as Printer prints it but with its own tokens from its source; a leaf token
     *  with a source prints as that source. Every node printed goes through here. */
    protected Void visitNode(INode e, Visit printer) throws IVisitor.VisitorException {
        if (probe != null) {
            probe.children.add(e);
            return null;
        }
        ILexToken replaced = replaced(e);
        if (replaced != null) inherit(replaced);
        else if (inPlace(e)) afterSource = true;
        if (e instanceof ILexToken t && t.pos() != null && t.pos().source() != null) {
            if (replaced != null) {
                // printed in place of the replaced token, without its own leading trivia
                printToken(t);
                return null;
            }
            // a leaf child: passes the parent's tokens before it
            Cursor c = cursor();
            if (c != null) {
                int i = c.tokens.subList(c.next, c.tokens.size()).indexOf(t);
                if (i >= 0) c.next += i + 1;
                c.started = true;
            }
            printToken(t);
            return null;
        }
        if (replaced == null) {
            // a child node in place: passes the parent's tokens before it
            Cursor c = cursor();
            int i = c == null ? -1 : anchor(c, e);
            if (i >= 0) {
                c.next += i + 1;
                c.started = true;
            }
        }
        if (e instanceof ErrorCommand ec) {
            cursors.add(null);
            try {
                for (Object o : ec.elements()) {
                    if (o instanceof ILexToken t) printToken(t);
                    else ((INode) o).accept(this);
                }
            } finally {
                cursors.remove(cursors.size() - 1);
            }
            return null;
        }
        List<ILexToken> own = e instanceof IPos.IPosable n ? n.sourceTokens() : null;
        Cursor c = own == null || own.isEmpty() ? null : new Cursor(own);
        if (c != null) {
            probe = c;
            try {
                printer.run();
            } finally {
                probe = null;
            }
        }
        cursors.add(c);
        try {
            return printer.run();
        } finally {
            cursors.remove(cursors.size() - 1);
        }
    }

    // Every visit method of Printer is overridden (checked by a test), so that every node, at any
    // depth, is printed from its source when it can be

    @Override
    public Void visit(ICommand e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iassert e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Icheck_sat e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Icheck_sat_assuming e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    /** The source text of a parsed comment command, without its line break; else null */
    private static /*@Nullable*/ String parsedText(ICommand.Icomment e) {
        return e instanceof IPos.IPosable n && n.pos() instanceof Lexer.TokenPos p && p.source() != null
                ? p.source().chars().subSequence(p.charStart(), p.charEnd()).toString() : null;
    }

    /** The leading trivia of a comment command with a source position; else empty */
    private static String leadingTrivia(ICommand.Icomment e) {
        return e instanceof IPos.IPosable n && n.pos() instanceof Lexer.TokenPos p && p.source() != null
                ? p.source().chars().subSequence(p.triviaStart, p.charStart()).toString() : "";
    }

    @Override
    public Void visit(ICommand.Icomment e) throws IVisitor.VisitorException {
        String source = parsedText(e);
        if (source != null && layout == null) {
            // a parsed comment prints as its source; its line break is its trailing trivia
            if (afterSource) printTrivia(leadingTrivia(e), false);
            emit(source);
            return null;
        }
        if (layout != null) {
            // laid out as trivia before the next token
            String lead = afterSource && e instanceof IPos.IPosable n && n.pos() instanceof Lexer.TokenPos p && p.source() != null
                    ? p.source().chars().subSequence(p.triviaStart, p.charStart()).toString() : "";
            StringWriter w = new StringWriter();
            new Printer(smtConfig, w).print(e);
            layout.trivia(lead + w);
            return null;
        }
        // A comment command's own leading trivia (e.g. one the command-line tool makes, see SMT.ParsedCommands)
        if (afterSource && e instanceof IPos.IPosable n && n.pos() instanceof Lexer.TokenPos p && p.source() != null) {
            printTrivia(p.source().chars().subSequence(p.triviaStart, p.charStart()).toString(), false);
        }
        return super.visit(e);
    }

    @Override
    public Void visit(ICommand.Ideclare_const e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Ideclare_datatype e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Ideclare_datatypes e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Ideclare_fun e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Ideclare_sort e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Ideclare_sort_parameter e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Idefine_const e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Idefine_fun e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Idefine_fun_rec e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Idefine_funs_rec e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Idefine_sort e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iecho e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iexit e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iget_assertions e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iget_assignment e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iget_info e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iget_model e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iget_option e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iget_proof e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iget_unsat_assumptions e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iget_unsat_core e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iget_value e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Ipop e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Ipush e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Ireset e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Ireset_assertions e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.IScript e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iset_info e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iset_logic e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ICommand.Iset_option e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IAsIdentifier e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IAttribute<? extends org.smtlib.IAttributeValue> e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IAttributedExpr e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IBinaryLiteral e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IBinding e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IConstructor e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IDecimal e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IDeclaration e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IError e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IExists e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IFcnExpr e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IForall e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IFunctionDeclaration e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IHexLiteral e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IKeyword e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.ILambda e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.ILet e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IMatch e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IMatchCase e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.INumeral e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IParameterizedIdentifier e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IPattern e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IPatternTerms e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.ISelector e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.ISortDeclaration e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.IStringLiteral e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IExpr.ISymbol e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ILogic e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IResponse e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IResponse.IAssertionsResponse e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IResponse.IAssignmentResponse e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IResponse.IAttributeList e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IResponse.IError e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IResponse.IProofResponse e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IResponse.IUnsatAssumptionsResponse e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IResponse.IUnsatCoreResponse e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(IResponse.IValueResponse e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ISort.IAbbreviation e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ISort.IApplication e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ISort.IDatatype e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ISort.IFamily e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ISort.IFcnSort e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ISort.IParameter e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ITheory e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }

    @Override
    public Void visit(ISexpr.ISeq e) throws IVisitor.VisitorException {
        return visitNode(e, () -> {
            // Printer prints nested lists in a loop (a solver's response can nest deeper than the stack allows);
            // a parsed list visits each nested list, which holds its own tokens
            if (!(e instanceof IPos.IPosable n) || n.sourceTokens() == null) return super.visit(e);
            open();
            boolean first = true;
            for (ISexpr x : e.sexprs()) {
                if (!first) space();
                first = false;
                x.accept(this);
            }
            close();
            return null;
        });
    }

    @Override
    public Void visit(ISexpr.IToken<?> e) throws IVisitor.VisitorException {
        return visitNode(e, () -> super.visit(e));
    }
}
