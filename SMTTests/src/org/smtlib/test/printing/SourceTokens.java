package org.smtlib.test.printing;

import java.io.IOException;
import java.io.StringWriter;
import java.util.ArrayList;
import java.util.List;

import org.smtlib.ICommand;
import org.smtlib.IResponse;
import org.smtlib.IVisitor;
import org.smtlib.Log;
import org.smtlib.SMT;
import org.smtlib.sexpr.ILexToken;
import org.smtlib.sexpr.Parser;
import org.smtlib.sexpr.SourcePrinter;

/** Helpers for the source-token tests (#92): parsing a script into commands, and reprinting them */
final class SourceTokens {

    private SourceTokens() {}

    /** The commands of a parsed script, including the ErrorCommands for input that did not parse, in
     *  source order; whether any error was reported; and the parser at its end */
    record Parsed(List<ICommand> commands, boolean hasError, Parser parser) {}

    /** Parses text command by command with the given configuration, reporting errors to nobody */
    static Parsed parse(SMT.Configuration config, String text) throws IOException, org.smtlib.IParser.ParserException {
        return parse(config, new Parser(config, config.smtFactory.createSource(text, null)));
    }

    /** Parses the parser's input command by command, reporting errors to nobody */
    static Parsed parse(SMT.Configuration config, Parser parser) throws IOException, org.smtlib.IParser.ParserException {
        int[] errors = { 0 };
        config.log.clearListeners();
        config.log.addListener(new ErrorCounter(errors));
        List<ICommand> commands = new ArrayList<>();
        boolean hasError = false;
        ICommand c;
        while (true) {
            c = parser.parseCommand();
            if (parser.errorCommand() != null) commands.add(parser.errorCommand());
            if (parser.commandHasError()) hasError = true;
            if (c == null) {
                if (parser.isEOD()) break;
                hasError = true;
                continue;
            }
            commands.add(c);
        }
        return new Parsed(commands, hasError || errors[0] > 0, parser);
    }

    /** Reprints parsed commands from their source, followed by the end of input and the white space and comments before it */
    static String reprint(SMT.Configuration config, Parsed parsed) throws IOException, IVisitor.VisitorException, org.smtlib.IParser.ParserException {
        StringWriter w = new StringWriter();
        for (ICommand c : parsed.commands()) new SourcePrinter(config, w, true).print(c);
        ILexToken end = parsed.parser().peekToken();
        w.append(end.leadingTrivia()).append(end.sourceText());
        return w.toString();
    }

    /** Counts logged errors and prints nothing */
    static final class ErrorCounter implements Log.IListener {
        private final int[] count;

        ErrorCounter(int[] count) {
            this.count = count;
        }

        /** An aborted input (control-X) discards tokens, as an error does */
        @Override public void logOut(String msg) { if ("Input aborted".equals(msg)) count[0]++; }
        @Override public void logOutNoln(String msg) {}
        @Override public void logOut(IResponse result) {}
        @Override public void logError(String msg) { count[0]++; }
        @Override public void logError(IResponse.IError result) { count[0]++; }
        @Override public void logDiag(String msg) {}
        @Override public void indent(String chars) {}
    }
}
