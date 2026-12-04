package org.smtlib.test.printing;

import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.Collection;
import java.util.List;

import org.junit.Assert;
import org.junit.Assume;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized.Parameters;
import org.junit.runners.ParameterizedWithNames;
import org.smtlib.ICommand;
import org.smtlib.INode;
import org.smtlib.IPos;
import org.smtlib.SMT;
import org.smtlib.sexpr.ILexToken;
import org.smtlib.sexpr.Printer;
import org.smtlib.sexpr.SourcePrinter;

/**
 * Every script of the printing corpus (see ScriptTextPropertyTests) that parses without error reprints
 * exactly from its parse tree (#92); and every node that owns tokens prints as the source text of its
 * position, as does every token in it printed alone. Scripts with errors are skipped (as assumption failures)
 * until error nodes keep skipped tokens. Without source tokens, every parsed command prints as Printer prints it.
 */
@RunWith(ParameterizedWithNames.class)
public class SourceRoundTripTests {

    private final File file;

    public SourceRoundTripTests(String name, File file) {
        this.file = file;
    }

    @Parameters
    public static Collection<Object[]> data() {
        return ScriptTextPropertyTests.data();
    }

    @Test
    public void reprintsExactly() throws Exception {
        String text = new String(Files.readAllBytes(file.toPath()), StandardCharsets.UTF_8);
        SMT.Configuration config = new SMT().smtConfig;
        SourceTokens.Parsed parsed = SourceTokens.parse(config, text);
        Assume.assumeFalse("parse error", parsed.hasError());
        // Input ends at an end-of-input character (control-D), if any
        IPos end = parsed.parser().peekToken().pos();
        String input = text.substring(0, Math.min(text.length(), end.charStart() + parsed.parser().peekToken().sourceText().length()));
        Assert.assertEquals(input, SourceTokens.reprint(config, parsed));
        for (ICommand c : parsed.commands()) checkNodes(config, text, c);
    }

    /** Without source tokens, SourcePrinter prints each parsed command as Printer does */
    @Test
    public void printsAsPrinterWithoutSourceTokens() throws Exception {
        String text = new String(Files.readAllBytes(file.toPath()), StandardCharsets.UTF_8);
        SMT.Configuration config = new SMT().smtConfig;
        config.sourceTokens = false;
        for (ICommand c : SourceTokens.parse(config, text).commands()) {
            Assert.assertEquals(Printer.write(config, c), SourcePrinter.write(config, c));
        }
    }

    /** A node that owns tokens prints as the text of its position, as does each of its tokens that
     *  is a node (a leaf atom); then its child nodes, recursively */
    private void checkNodes(SMT.Configuration config, String text, Object node) {
        if (!(node instanceof IPos.IPosable n) || node instanceof ILexToken) return;
        List<Object> elements = n.sourceElements();
        Assert.assertNotNull("no source elements: " + node, elements);
        if (elements.isEmpty()) return; // a comment command: its text is the next token's trivia
        IPos p = n.pos();
        Assert.assertEquals(text.substring(p.charStart(), p.charEnd()), SourcePrinter.write(config, (INode) node));
        for (Object o : elements) {
            if (o instanceof ILexToken t) {
                if (o instanceof INode leaf) {
                    IPos q = t.pos();
                    Assert.assertEquals(text.substring(q.charStart(), q.charEnd()), SourcePrinter.write(config, leaf));
                }
            } else {
                checkNodes(config, text, o);
            }
        }
    }
}
