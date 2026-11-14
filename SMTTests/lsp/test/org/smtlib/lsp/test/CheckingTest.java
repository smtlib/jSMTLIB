package org.smtlib.lsp.test;

import org.junit.Ignore;
import org.junit.Test;

import java.io.File;
import java.util.List;

import static org.junit.Assert.*;

/**
 * Checking as you type reports what {@code jsmtlib --solver test} reports: syntax, validation and sort
 * errors, and warnings.
 */
public class CheckingTest extends ProtocolTestBase {

    private static final String URI = "file:///test/check.smt2";

    /** A QF_RDL decimal (an error, or with --relax a warning) and a nonstandard set-info (a warning) */
    static final String RDL = "(set-logic QF_RDL)\n"
            + "(declare-fun x () Real)\n"
            + "(assert (< (- x x) 1.5))\n"
            + "(set-info :foo 1)\n"
            + "(check-sat)\n";

    static final String RDL_ERROR = "2:1:The rhs must be a numeral, a negated numeral, or (/ c n)"
            + " with n a nonzero numeral: (< (- x x) 1.5)";
    static final String FOO_WARNING = "3:2::foo is not a standard set-info attribute";
    static final String RDL_WARNING = "2:2:A QF_RDL constant should be a numeral or a negated numeral,"
            + " not a decimal: (< (- x x) 1.5)";

    @Test
    public void sortError() throws Exception {
        var diags = openAndCheck(URI, "(set-logic QF_LIA)\n(declare-fun x () Int)\n(assert (and x true))\n");
        assertEquals(List.of("2:1:Argument 1 of and has sort Int, expected Bool"), summary(diags));
        var range = diags.get(0).getAsJsonObject().getAsJsonObject("range");
        assertEquals(8, range.getAsJsonObject("start").get("character").getAsInt());
        assertEquals(20, range.getAsJsonObject("end").get("character").getAsInt());
    }

    @Test
    public void undeclaredSymbol() throws Exception {
        var diags = openAndCheck(URI, "(set-logic QF_UF)\n(assert p)\n");
        assertEquals(1, diags.size());
        assertEquals(1, firstDiagLine(diags));
    }

    @Test
    public void logicNotSet() throws Exception {
        var diags = openAndCheck(URI, "(check-sat)\n");
        assertEquals(List.of("0:1:The logic must be set before a check-sat command is issued"), summary(diags));
    }

    @Test
    public void errorsAndWarningsInOneDocument() throws Exception {
        assertEquals(List.of(RDL_ERROR, FOO_WARNING), summary(openAndCheck(URI, RDL)));
    }

    @Ignore("core defect: a logic's warnings go through a cloned Configuration's Log, bypassing the listeners")
    @Test
    public void relaxedDecimalWarning() throws Exception {
        stopServer();
        startServer("--relax");
        assertEquals(List.of(RDL_WARNING, FOO_WARNING), summary(openAndCheck(URI, RDL)));
    }

    @Test
    public void laterCommandsAreCheckedAfterAnError() throws Exception {
        var diags = openAndCheck(URI, "(set-logic QF_UF)\n(assert q)\n(assert (not 1))\n");
        assertEquals(2, diags.size());
    }

    @Test
    public void outputChannelOptionWritesNoFile() throws Exception {
        File f = File.createTempFile("lsp-channel", ".txt");
        assertTrue(f.delete());
        String text = "(set-option :regular-output-channel \"" + f.getAbsolutePath() + "\")\n"
                + "(set-logic QF_UF)\n(check-sat)\n";
        assertEquals(List.of(), summary(openAndCheck(URI, text)));
        assertFalse("checking must not create " + f, f.exists());
    }
}
