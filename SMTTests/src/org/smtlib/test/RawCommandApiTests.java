package org.smtlib.test;

import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.ICommand;
import org.smtlib.SMT;
import org.smtlib.ext.C_raw;
import org.smtlib.sexpr.Parser;

/** The raw extension command's API: construction, printing and parsing (#173). Sending is tested by
 *  ok_raw.tst and ok_rawStub.tst. */
public class RawCommandApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private SMT.Configuration config;

    @Before
    public void setUp() {
        config = new SMT.Configuration();
        config.relax = true;
    }

    /** The text is not checked, but there must be one */
    @Test(expected = IllegalArgumentException.class)
    public void nullText() {
        new C_raw(null);
    }

    /** Any text is accepted, even text that is not SMT-LIB */
    @Test
    public void textIsUnchecked() {
        Assert.assertEquals("(((", new C_raw("(((").text());
    }

    /** It prints as (raw "text"), the text a string literal, and parses back to the same text */
    @Test
    public void printsAndReparses() throws Exception {
        String text = "(echo \"a b\")";
        String printed = config.defaultPrinter.toString(new C_raw(text));
        Assert.assertEquals("(raw \"(echo \"\"a b\"\")\")", printed);
        ICommand c = new Parser(config, config.smtFactory.createSource(printed, "RawCommandApiTests")).parseCommand();
        Assert.assertTrue(c instanceof C_raw);
        Assert.assertEquals(text, ((C_raw)c).text());
    }
}
