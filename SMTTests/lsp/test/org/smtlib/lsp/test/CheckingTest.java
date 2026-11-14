package org.smtlib.lsp.test;

import org.junit.Ignore;
import org.junit.Test;

import java.io.File;
import java.util.List;

import static org.junit.Assert.*;

/**
 * Checking as you type: the cases the golden scripts (tests/checking) cannot express.
 */
public class CheckingTest extends ProtocolTestBase {

    private static final String URI = "file:///test/check.smt2";

    /** A QF_RDL decimal (an error, or with --relax a warning) and a nonstandard set-info (a warning) */
    static final String RDL = "(set-logic QF_RDL)\n"
            + "(declare-fun x () Real)\n"
            + "(assert (< (- x x) 1.5))\n"
            + "(set-info :foo 1)\n"
            + "(check-sat)\n";

    static final String FOO_WARNING = "3:2::foo is not a standard set-info attribute";
    static final String RDL_WARNING = "2:2:A QF_RDL constant should be a numeral or a negated numeral,"
            + " not a decimal: (< (- x x) 1.5)";

    @Ignore("core defect: a logic's warnings go through a cloned Configuration's Log, bypassing the listeners")
    @Test
    public void relaxedDecimalWarning() throws Exception {
        stopServer();
        startServer("--relax");
        assertEquals(List.of(RDL_WARNING, FOO_WARNING), summary(openAndCheck(URI, RDL)));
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
