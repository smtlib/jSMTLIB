package org.smtlib.lsp;

import org.smtlib.Utils;
import org.smtlib.*;

import java.io.StringReader;
import java.util.ArrayList;
import java.util.List;

/**
 * Parses a document into its commands, for the features that need the AST (symbols, hover). Diagnostics
 * come from {@link Checker}, which runs jSMTLIB's whole command pipeline.
 */
public class DocumentParser {

    private DocumentParser() {}

    /** The parsed document, with the given diagnostics, parsed under the given jSMTLIB arguments */
    public static ParsedDocument parse(String uri, String text, List<String> args,
            List<org.eclipse.lsp4j.Diagnostic> diagnostics) throws ServerConfiguration.ConfigurationException {
        return parse(uri, text, args, diagnostics, SymbolIndex.empty());
    }

    /** The parsed document, with the given diagnostics and symbol index, parsed under the given arguments */
    public static ParsedDocument parse(String uri, String text, List<String> args,
            List<org.eclipse.lsp4j.Diagnostic> diagnostics, SymbolIndex index)
            throws ServerConfiguration.ConfigurationException {
        SMT smt = new SMT();
        ServerConfiguration.configure(smt, args, null);
        SMT.Configuration smtConfig = smt.smtConfig;

        ISource source;
        try {
            source = smtConfig.smtFactory.createSource(
                    new CharSequenceReader(new StringReader(text)), null);
        } catch (Exception e) {
            Utils.jacocoNeverExecuted();   // a source over a string is always created
            ServerLog.serverLog("Failed to create source for " + uri + ": " + e);
            return new ParsedDocument(uri, text, null, List.of(), diagnostics, index);
        }

        var commands = new ArrayList<ICommand>();
        try {
            IParser parser = smtConfig.smtFactory.createParser(smtConfig, source);
            while (!parser.isEOD()) {
                ICommand cmd = parser.parseCommand();
                if (cmd != null && !(cmd instanceof ICommand.Ierror)) commands.add(cmd);
            }
        } catch (IParser.ParserException e) {
            Utils.jacocoNeverExecuted();   // the parser recovers from errors in commands
            // were it not to: the commands so far are kept; Checker reports the error
        } catch (Exception e) {
            Utils.jacocoNeverExecuted();   // parsing throws nothing else
            ServerLog.serverLog("Unexpected parse error for " + uri + ": " + e);
        }

        return new ParsedDocument(uri, text, source, List.copyOf(commands), List.copyOf(diagnostics), index);
    }
}
