/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.command;

import org.smtlib.ICommand;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.IVisitor;
import org.smtlib.impl.Command;

/** A pseudo-command holding comments, for inserting comments into a script in code; the command-line
 *  tool also makes one from the comments before each parsed command (#42, #92). Not part of the
 *  SMT-LIB command grammar, but a typed {@link ICommand.Icomment} (see issue #115), so execution,
 *  typed-visitor traversal and printing dispatch to it as to every other command. Executing it
 *  forwards the text to the solver, which gives no response. */
public class C_comment extends Command implements ICommand.Icomment {

    /** The pseudo-command name used for comments. */
    public static final String commandName = "<comment>";

    /** The text of the comment: each line that is not blank begins with white space and a ';', and the
     *  text ends with a line break */
    protected final String text;

    /** Creates a comment command with the given text, so normalized that sent to a solver it can neither
     *  be read as a command nor absorb the command after it: a line that is not blank and does not begin
     *  with white space and a ';' gets the white space and ';' that begin the line before it (the last
     *  that is not blank), or ';' if there is none; and a line break is added at the end if there is none */
    public C_comment(String text) {
        if (text.isBlank()) text = ";" + text;
        StringBuilder sb = new StringBuilder(text.length() + 2);
        java.util.regex.Matcher lines = LINE.matcher(text);
        String prefix = ";";
        while (lines.find()) {
            String line = lines.group(1);
            if (lines.group(0).isEmpty()) break; // the end of the text
            if (!line.isBlank()) {
                java.util.regex.Matcher m = PREFIX.matcher(line);
                if (m.lookingAt()) prefix = m.group();
                else line = prefix + line;
            }
            sb.append(line).append(lines.group(2));
        }
        if (!(sb.length() > 0 && sb.charAt(sb.length() - 1) == '\n')) sb.append('\n');
        this.text = sb.toString();
    }

    /** A line, without and with its line break */
    private static final java.util.regex.Pattern LINE = java.util.regex.Pattern.compile("([^\\r\\n]*)(\\r\\n|\\n|\\r|)");

    /** The white space and ';' that begin a comment line */
    private static final java.util.regex.Pattern PREFIX = java.util.regex.Pattern.compile("[ \\t]*;");

    @Override
    public String commandName() { return commandName; }

    @Override
    public String text() { return text; }

    // Printing (write()) used to be overridden here, invoked only via the generic
    // visit(ICommand) fallback's reflection-based write() lookup -- moved into
    // sexpr/Printer.visit(ICommand.Icomment) instead, now that Comment is a real, typed
    // command (see issue #115), so printing logic for every command, including this one,
    // lives in exactly one place: Printer's own typed visit() methods.

    @Override
    public IResponse execute(ISolver solver) {
        solver.comment(text);
        return solver.smt().responseFactory.empty();
    }

    @Override
    public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
        return v.visit(this);
    }
}
