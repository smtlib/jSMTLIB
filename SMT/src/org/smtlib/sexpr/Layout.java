package org.smtlib.sexpr;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;
import java.util.Map;

/**
 * Lays out the lists and atoms that a {@link SourcePrinter} prints with Trivia COMMENTS or NOTRIVIA (#92). Only
 * white space changes: the tokens, with their text, stay in order.
 * <ul>
 * <li>A list that fits in the width, and holds no comment, is printed on one line.</li>
 * <li>Otherwise its head and, depending on the head, some arguments stay on the first line (e.g. the name,
 *     parameters and sort of define-fun; a first argument that is a list starts there even when it must itself
 *     be broken), and each other element starts a line, indented one step more than the list's parenthesis; a
 *     keyword stays on the line of its value. A list whose first element is itself a list (bindings, sorted
 *     variables) aligns its elements one column in. Closing parentheses are stacked at the end of the last
 *     element.</li>
 * <li>With comments: a comment on its own line in the source is printed on its own line before the token it
 *     preceded; a comment that followed a token on the same line stays at the end of that line. At top level, one
 *     blank line is kept where the source had any before a comment or a command.</li>
 * </ul>
 */
final class Layout {

    /** How many arguments stay on the head's line when a list is broken; others default to one */
    private static final Map<String, Integer> KEEP = Map.ofEntries(
            Map.entry("assert", 0), Map.entry("check-sat-assuming", 0), Map.entry("get-value", 0),
            Map.entry("define-fun", 3), Map.entry("define-fun-rec", 3), Map.entry("declare-fun", 3),
            Map.entry("define-sort", 2), Map.entry("declare-const", 2), Map.entry("declare-sort", 2),
            Map.entry("define-const", 2),
            Map.entry("set-option", 2), Map.entry("set-info", 2), Map.entry("set-logic", 1),
            Map.entry("echo", 1), Map.entry("push", 1), Map.entry("pop", 1));

    /** An atom, or a list from its '(' to its ')'; each with the trivia before its first token */
    private static final class Node {
        final String text;
        final String lead;
        final boolean list;
        final List<Node> children = new ArrayList<>();
        /** The trivia before the list's ')', or null if it is not closed */
        /*@Nullable*/ String rpLead;
        /** The length of the node printed on one line, or -1 if not yet known */
        int flat = -1;
        /** Whether a token of the node other than its first is preceded by a comment, or null if not yet known */
        /*@Nullable*/ Boolean innerComment;

        Node(String text, String lead, boolean list) {
            this.text = text;
            this.lead = lead;
            this.list = list;
        }
    }

    private final int width;
    private final int indent;
    private final boolean withComments;

    private final List<Node> top = new ArrayList<>();
    private final Deque<Node> lists = new ArrayDeque<>();
    /** Trivia given for the next token */
    private String pending = "";

    private final StringBuilder out = new StringBuilder();
    private int column = 0;
    /** Whether the current line ends with a comment, so that nothing more may go on it */
    private boolean lineHasComment = false;
    /** Whether a blank line was asked for before anything was printed */
    private boolean blankFirst = false;

    /** A layout in the given width (0 for unlimited), with the given indentation step, keeping comments or not */
    Layout(int width, int indent, boolean withComments) {
        this.width = width == 0 ? Integer.MAX_VALUE / 2 : width;
        this.indent = indent;
        this.withComments = withComments;
    }

    // -----------------------------------------------------------------------
    // Building the tree
    // -----------------------------------------------------------------------

    /** Adds trivia (white space and comments) before the next token */
    void trivia(String text) {
        pending += text;
    }

    /** Adds an atom with the given leading trivia */
    void atom(String text, String lead) {
        add(new Node(text, take(lead), false));
    }

    /** Begins a list whose '(' has the given leading trivia */
    void open(String lead) {
        Node n = new Node("(", take(lead), true);
        add(n);
        lists.push(n);
    }

    /** Ends the innermost list, whose ')' has the given leading trivia; a ')' with no list open is an atom */
    void close(String lead) {
        if (lists.isEmpty()) {
            atom(")", lead);
            return;
        }
        lists.pop().rpLead = take(lead);
    }

    private String take(String lead) {
        String s = pending + lead;
        pending = "";
        return s;
    }

    private void add(Node n) {
        if (lists.isEmpty()) top.add(n);
        else lists.peek().children.add(n);
    }

    // -----------------------------------------------------------------------
    // Printing
    // -----------------------------------------------------------------------

    /**
     * The laid-out text. If outer, the trivia before the first token is printed (beginning with a line break if
     * the source had a blank line before it), and then the trailing trivia (comments after the last token on its
     * line, or null), and the text ends with a line break; otherwise it ends with one only after a comment.
     */
    String render(boolean outer, /*@Nullable*/ String trailing) {
        for (Node n : top) {
            trailingComments(n.lead);
            boolean blank = leadingComments(n.lead, 0, true);
            startLine(0, blank);
            printNode(n, 0);
        }
        String end = pending + (trailing == null ? "" : trailing);
        trailingComments(end);
        leadingComments(end, 0, true);
        if (outer ? column > 0 : lineHasComment) out.append('\n');
        return outer && blankFirst ? "\n" + out : out.toString();
    }

    /** Prints the node where the output stands, breaking lines at the given indent. The comments before its
     *  first token have been printed by the caller. */
    private void printNode(Node n, int ind) {
        if (!n.list) {
            token(n.text, ind);
            return;
        }
        if (fits(n)) {
            printFlat(n);
            return;
        }
        int lp = column;
        token("(", ind);
        int inner = lp + indent;
        List<Node> cs = n.children;
        int k = 0;
        if (!cs.isEmpty() && !cs.get(0).list) {
            // the head, then the arguments kept on its line
            child(cs.get(0), inner, false);
            k = 1;
            int keep = KEEP.getOrDefault(cs.get(0).text, 1);
            // a first argument that is a list starts on the head's line even when it must be broken
            if (keep >= 1 && k < cs.size() && cs.get(k).list && !hasComment(cs.get(k))) {
                child(cs.get(k), inner, false);
                k++;
            }
            while (k < cs.size() && k <= keep && fitsOnLine(cs.get(k))) {
                child(cs.get(k), inner, false);
                k++;
            }
        } else if (!cs.isEmpty()) {
            inner = lp + 1;
            child(cs.get(0), inner, false);
            k = 1;
        }
        for (; k < cs.size(); k++) {
            Node c = cs.get(k);
            child(c, inner, true);
            if (isKeyword(c) && k + 1 < cs.size() && fitsOnLine(cs.get(k + 1))) {
                child(cs.get(++k), inner, false);
            }
        }
        if (n.rpLead != null) {
            trailingComments(n.rpLead);
            if (withComments && !comments(ownLines(n.rpLead)).isEmpty()) {
                leadingComments(n.rpLead, inner, false);
                startLine(lp, false);
            }
            token(")", lp);
        }
    }

    /** Prints a list element: its same-line comments at the end of the current line; then a line break (if asked,
     *  or if a comment was printed) and its own-line comments; then the element, after a space if it continues the
     *  line (except straight after the opening parenthesis) */
    private void child(Node c, int ind, boolean newLine) {
        trailingComments(c.lead);
        boolean own = withComments && !comments(ownLines(c.lead)).isEmpty();
        if (newLine || own || lineHasComment) {
            leadingComments(c.lead, ind, false);
            startLine(ind, false);
        } else if (out.length() > 0 && out.charAt(out.length() - 1) != '(') {
            emit(" ");
        }
        printNode(c, ind);
    }

    /** Prints the node on one line (it fits and holds no comment) */
    private void printFlat(Node n) {
        if (!n.list) {
            emit(n.text);
            return;
        }
        emit("(");
        for (int k = 0; k < n.children.size(); k++) {
            if (k > 0) emit(" ");
            printFlat(n.children.get(k));
        }
        if (n.rpLead != null) emit(")");
    }

    /** Whether the node, printed flat from the current column, fits and holds no comment */
    private boolean fits(Node n) {
        return column + flatLength(n) <= width && !hasInnerComment(n);
    }

    /** Whether the node, after a separating space, fits on the current line and holds no comment */
    private boolean fitsOnLine(Node n) {
        return column + 1 + flatLength(n) <= width && !hasComment(n);
    }

    private int flatLength(Node n) {
        if (n.flat >= 0) return n.flat;
        int len;
        if (!n.list) {
            len = n.text.length();
        } else {
            len = n.rpLead != null ? 2 : 1;
            for (int k = 0; k < n.children.size(); k++) len += (k > 0 ? 1 : 0) + flatLength(n.children.get(k));
        }
        n.flat = len;
        return len;
    }

    /** Whether a token of the node other than its first is preceded by a comment */
    private boolean hasInnerComment(Node n) {
        if (!withComments || !n.list) return false;
        if (n.innerComment == null) {
            boolean found = n.rpLead != null && !comments(n.rpLead).isEmpty();
            for (Node c : n.children) {
                if (found) break;
                found = hasComment(c);
            }
            n.innerComment = found;
        }
        return n.innerComment;
    }

    /** Whether any token of the node is preceded by a comment */
    private boolean hasComment(Node n) {
        return withComments && (!comments(n.lead).isEmpty() || hasInnerComment(n));
    }

    private static boolean isKeyword(Node n) {
        return !n.list && n.text.startsWith(":");
    }

    /** The comments in trivia, each without its line break */
    private static List<String> comments(String trivia) {
        List<String> list = new ArrayList<>();
        int i = 0;
        while ((i = trivia.indexOf(';', i)) >= 0) {
            int e = i;
            while (e < trivia.length() && trivia.charAt(e) != '\n' && trivia.charAt(e) != '\r') e++;
            list.add(trivia.substring(i, e));
            i = e;
        }
        return list;
    }

    /** Leading trivia that begins on a line already printed, rewritten to begin on a new line: the comments
     *  before its first line break each take a line of their own */
    static String afterLineEnd(String lead) {
        int nl = firstLineBreak(lead);
        String first = nl < 0 ? lead : lead.substring(0, nl);
        String rest = nl < 0 ? "" : lead.substring(lead.startsWith("\r\n", nl) ? nl + 2 : nl + 1);
        StringBuilder b = new StringBuilder();
        for (String c : comments(first)) b.append(c).append('\n');
        return b + rest;
    }

    /** The part of a token's leading trivia from its first line break on */
    private static String ownLines(String lead) {
        int nl = firstLineBreak(lead);
        return nl < 0 ? "" : lead.substring(nl);
    }

    private static int firstLineBreak(String s) {
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c == '\n' || c == '\r') return i;
        }
        return -1;
    }

    /** Prints the comments that followed the previous token on its line, at the end of the current line */
    private void trailingComments(String lead) {
        if (!withComments || out.length() == 0) return;
        int nl = firstLineBreak(lead);
        for (String c : comments(nl < 0 ? lead : lead.substring(0, nl))) {
            emit(" ");
            emit(c);
            lineHasComment = true;
        }
    }

    /**
     * Prints the comments on lines of their own in the trivia, each on its own line at the given indent; at top
     * level one blank line is kept before a comment where the source had blank lines. Returns whether, at top
     * level and with comments, blank lines followed the last comment.
     */
    private boolean leadingComments(String lead, int ind, boolean topLevel) {
        String rest = out.length() == 0 ? "\n" + lead : ownLines(lead);
        if (rest.isEmpty()) return false;
        // lines[0] ends the previous token's line; the last line starts the token's own line
        String[] lines = rest.split("\\r\\n|\\r|\\n", -1);
        boolean blank = false;
        for (int i = 1; i < lines.length; i++) {
            List<String> cs = comments(lines[i]);
            if (cs.isEmpty()) {
                if (i < lines.length - 1) blank = true;   // a line of white space only
                continue;
            }
            if (!withComments) continue;
            startLine(ind, topLevel && blank);
            blank = false;
            emit(cs.get(0));
            lineHasComment = true;
        }
        return withComments && topLevel && blank;
    }

    /** Starts a new line at the given indent (reusing the current line if it holds only spaces), after a blank
     *  line if asked */
    private void startLine(int ind, boolean blankLine) {
        if (out.length() == 0) {
            if (blankLine) blankFirst = true;
        } else {
            int ls = out.lastIndexOf("\n") + 1;
            if (out.substring(ls).isBlank()) out.setLength(ls);
            else out.append('\n');
            if (blankLine) out.append('\n');
        }
        column = 0;
        lineHasComment = false;
        indent(ind);
    }

    /** Prints a token's text, on a new line if the current one ends with a comment */
    private void token(String text, int ind) {
        if (lineHasComment) {
            out.append('\n');
            column = 0;
            lineHasComment = false;
            indent(ind);
        }
        emit(text);
    }

    private void indent(int n) {
        for (int i = 0; i < n; i++) out.append(' ');
        column = n;
    }

    private void emit(String s) {
        out.append(s);
        int nl = s.lastIndexOf('\n');
        column = nl < 0 ? column + s.length() : s.length() - nl - 1;
    }
}
