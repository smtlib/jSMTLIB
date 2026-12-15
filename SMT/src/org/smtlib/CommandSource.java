/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.io.IOException;
import java.util.List;

import org.smtlib.IParser.ParserException;

/** The commands {@link SolverHandle#run} executes, with what it needs to know of how they were read (#255) */
interface CommandSource {
    /** The next command (an ICommand.Ierror for input that did not parse), or null at the end of input; it is
     *  read without looking ahead past it */
    /*@Nullable*/ ICommand next() throws IOException, ParserException;
    /** Whether the input is exhausted; this may wait for more input */
    boolean atEnd() throws IOException, ParserException;
    /** Whether the command just returned had a syntax error */
    boolean hasError();
    /** The error for a command not run */
    /*@Nullable*/ IResponse.IError lastError();
    /** Skips the rest of the current input line (interactive, stopping at errors) */
    void abortLine() throws IOException;
    /** At the end of input, the white space after the last command or comment; else empty */
    String endText() throws IOException, ParserException;

    /** The commands a parser reads; a comment on its own line is a C_comment, which is forwarded to the solver
     *  and echoed (#42) */
    final class Parsed implements CommandSource {
        private final IParser p;

        Parsed(IParser p) {
            this.p = p;
        }

        @Override public ICommand next() throws IOException, ParserException {
            return p.parseCommand();
        }

        @Override public boolean atEnd() throws IOException, ParserException {
            return p.isEOD();
        }

        @Override public boolean hasError() {
            return p.commandHasError();
        }

        @Override public IResponse.IError lastError() {
            return p.lastError();
        }

        @Override public void abortLine() throws IOException {
            p.abortLine();
        }

        @Override public String endText() throws IOException, ParserException {
            if (!p.isEOD()) return "";
            org.smtlib.sexpr.ILexToken t = p.peekToken();
            return t.leadingTrivia() + t.sourceText();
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
            return next < commands.size() ? commands.get(next++) : null;
        }

        @Override public boolean atEnd() {
            return next >= commands.size();
        }

        @Override public boolean hasError() {
            return false;
        }

        @Override public IResponse.IError lastError() {
            return null;
        }

        @Override public void abortLine() {
        }

        @Override public String endText() {
            return "";
        }
    }
}
