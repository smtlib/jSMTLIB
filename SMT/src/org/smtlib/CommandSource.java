/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.io.IOException;
import java.util.List;

import org.smtlib.IParser.AbortInputException;
import org.smtlib.IParser.ParserException;

/** The commands {@link SolverHandle#run} executes, with what it needs to know of how they were read (#255) */
interface CommandSource {
    /** The next command, or null after a parse error */
    /*@Nullable*/ ICommand next() throws IOException, ParserException;
    boolean atEnd() throws IOException, ParserException;
    /** Whether the command just returned had a syntax error; whether one was an invalid character */
    boolean hasError();
    boolean hasLexicalError();
    /** The error for a command not run */
    /*@Nullable*/ IResponse.IError lastError();
    /** Skips the rest of the current input line (interactive, stopping at errors) */
    void abortLine() throws IOException;

    /** The commands a parser reads; a command with comments before it is preceded by a C_comment holding them,
     *  which is forwarded to the solver and echoed (#42) */
    final class Parsed implements CommandSource {
        private final SMT.Configuration config;
        private final IParser p;
        /** The token whose comments were last looked for */
        private /*@Nullable*/ org.smtlib.sexpr.ILexToken commented;
        /** Whether the command last returned is such a C_comment, which has no errors of its own */
        private boolean comment;

        Parsed(SMT.Configuration config, IParser p) {
            this.config = config;
            this.p = p;
        }

        @Override public ICommand next() throws IOException, ParserException {
            org.smtlib.sexpr.ILexToken t = p.peekToken();
            if (t != commented) {
                commented = t;
                String text = org.smtlib.sexpr.Lexer.commentsBefore(t);
                if (text != null) {
                    org.smtlib.command.C_comment c = new org.smtlib.command.C_comment(text);
                    // Its leading trivia is what precedes the comments (see Lexer.commentsBefore)
                    int end = t.pos().charStart();
                    c.setPos(new org.smtlib.sexpr.Lexer.TokenPos(t.triviaStart(), end - text.length(), end, t.pos().source()));
                    comment = true;
                    return c;
                }
            }
            comment = false;
            return p.parseCommand();
        }

        /** Whether the input is exhausted; Ctrl-X met while looking ahead discards the partial input, as it does
         *  inside parseCommand */
        @Override public boolean atEnd() throws IOException, ParserException {
            while (true) {
                try {
                    return p.isEOD();
                } catch (AbortInputException e) {
                    config.log.logOut("Input aborted");
                    config.topLevel = true;
                }
            }
        }

        @Override public boolean hasError() {
            return !comment && p.commandHasError();
        }

        @Override public boolean hasLexicalError() {
            return !comment && p.commandHasLexicalError();
        }

        @Override public IResponse.IError lastError() {
            return p.lastError();
        }

        @Override public void abortLine() throws IOException {
            p.abortLine();
        }
    }

    /** Commands already built, none null: none has a syntax error */
    final class Given implements CommandSource {
        private final List<ICommand> commands;
        private int next = 0;

        Given(List<ICommand> commands) {
            this.commands = commands;
        }

        @Override public ICommand next() {
            return commands.get(next++);
        }

        @Override public boolean atEnd() {
            return next >= commands.size();
        }

        @Override public boolean hasError() {
            return false;
        }

        @Override public boolean hasLexicalError() {
            return false;
        }

        @Override public IResponse.IError lastError() {
            return null;
        }

        @Override public void abortLine() {
        }
    }
}
