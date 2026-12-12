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
import org.smtlib.IParser;
import org.smtlib.IPos;
import org.smtlib.SMT;
import org.smtlib.sexpr.ILexToken;
import org.smtlib.sexpr.Parser;
import org.smtlib.sexpr.Printer;
import org.smtlib.sexpr.SourcePrinter;

/**
 * Every script of the printing corpus (see PrintPropertyTests) reprints
 * exactly from its parse tree (#92); and every node that owns tokens prints as the source text of its
 * position, as does every token in it printed alone; input that did not parse is in ErrorCommands. Without
 * source tokens, every parsed command prints as Printer prints it. In a script without errors, every position
 * the parser makes starts and ends on token boundaries.
 */
@RunWith(ParameterizedWithNames.class)
public class SourceRoundTripTests {

    private final File file;

    public SourceRoundTripTests(String name, File file) {
        this.file = file;
    }

    @Parameters
    public static Collection<Object[]> data() {
        return PrintPropertyTests.data();
    }

    @Test
    public void reprintsExactly() throws Exception {
        String text = new String(Files.readAllBytes(file.toPath()), StandardCharsets.UTF_8);
        SMT.Configuration config = new SMT().smtConfig;
        config.sourceTokens = true;
        SourceTokens.Parsed parsed = SourceTokens.parse(config, text);
        // Input ends at an end-of-input character (control-D), if any
        IPos end = parsed.parser().peekToken().pos();
        String input = text.substring(0, Math.min(text.length(), end.charStart() + parsed.parser().peekToken().sourceText().length()));
        Assert.assertEquals(input, SourceTokens.reprint(config, parsed));
        for (ICommand c : parsed.commands()) checkNodes(config, text, c);
    }

    /** Without source tokens, SourcePrinter prints each parsed command as Printer does (input that
     *  did not parse has no canonical form) */
    @Test
    public void printsAsPrinterWithoutSourceTokens() throws Exception {
        String text = new String(Files.readAllBytes(file.toPath()), StandardCharsets.UTF_8);
        SMT.Configuration config = new SMT().smtConfig;
        config.sourceTokens = false;
        for (ICommand c : SourceTokens.parse(config, text).commands()) {
            // input that did not parse has no canonical form; a parsed comment prints its source
            if (c instanceof ICommand.Ierror || c instanceof ICommand.Icomment) continue;
            Assert.assertEquals(Printer.write(config, c), SourcePrinter.write(config, c));
        }
    }

    /** In a script without errors, every position the parser makes starts and ends on token boundaries */
    @Test
    public void parserPositionsLieOnTokenBoundaries() throws Exception {
        String text = new String(Files.readAllBytes(file.toPath()), StandardCharsets.UTF_8);
        SMT.Configuration config = new SMT().smtConfig;
        config.sourceTokens = true;
        java.util.Set<Integer> starts = new java.util.HashSet<>(), ends = new java.util.HashSet<>();
        List<int[]> ranges = new java.util.ArrayList<>();
        Parser parser = new Parser(config, config.smtFactory.createSource(text, null)) {
            @Override
            public ILexToken getToken() throws java.io.IOException, IParser.ParserException {
                ILexToken t = super.getToken();
                starts.add(t.pos().charStart());
                ends.add(t.pos().charEnd());
                return t;
            }
            @Override
            public IPos pos(int start, int end) {
                ranges.add(new int[] { start, end });
                return super.pos(start, end);
            }
        };
        SourceTokens.Parsed parsed = SourceTokens.parse(config, parser);
        Assume.assumeFalse("parse error", parsed.hasError());
        for (int[] r : ranges) {
            Assert.assertTrue("position " + r[0] + "-" + r[1] + " starts a token", starts.contains(r[0]));
            Assert.assertTrue("position " + r[0] + "-" + r[1] + " ends a token", ends.contains(r[1]));
        }
    }

    /** A node that owns tokens prints as the text of its position, as does each of its tokens that
     *  is a node (a leaf atom); then its child nodes, recursively */
    private void checkNodes(SMT.Configuration config, String text, Object node) {
        if (!(node instanceof IPos.IPosable n) || node instanceof ILexToken) return;
        // a parsed comment owns no tokens: it prints as the text of its position
        if (node instanceof ICommand.Icomment) {
            Assert.assertEquals(text.substring(n.pos().charStart(), n.pos().charEnd()), SourcePrinter.write(config, (INode) node));
            return;
        }
        List<Object> elements = n.sourceElements();
        Assert.assertNotNull("no source elements: " + node, elements);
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
