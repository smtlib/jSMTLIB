package org.smtlib.test;

import java.io.ByteArrayOutputStream;
import java.io.PrintStream;

import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;
import org.smtlib.IParser;
import org.smtlib.IResponse;
import org.smtlib.ISource;
import org.smtlib.SMT;
import org.smtlib.solvers.Solver_smt;
import org.smtlib.solvers.Solver_z3_4_3;

/** The solver adapters read a solver's replies with the parser of the configured factory
 *  (smtConfig.smtFactory), through IParser.parseResponse, not with a hard-wired sexpr.Parser (#207). */
public class ResponseParserFactoryTests {

    /** The reply that the marked parser gives to any text */
    private static final String MARK = "from the configured factory";

    /** A factory whose parsers mark every response they parse */
    static class MarkingFactory extends org.smtlib.sexpr.Factory {
        @Override
        public org.smtlib.sexpr.Parser createParser(SMT.Configuration smtConfig, ISource source) {
            return new org.smtlib.sexpr.Parser(smtConfig, source) {
                @Override
                public IResponse parseResponse(String response) {
                    return smtConfig.responseFactory.error(MARK);
                }
            };
        }
    }

    /** Solver_smt with its response parsing made callable; no process is started */
    static class SmtAdapter extends Solver_smt {
        SmtAdapter(SMT.Configuration c) { super(c, "no-such-solver"); }
        IResponse parse(String text) { return parseResponse(text); }
    }

    /** Solver_z3_4_3 with its response parsing made callable; no process is started */
    static class Z3Adapter extends Solver_z3_4_3 {
        Z3Adapter(SMT.Configuration c) { super(c, "no-such-solver"); }
        IResponse parse(String text) { return parseResponse(text); }
    }

    private SMT.Configuration config;

    @Before
    public void setUp() {
        SMT smt = new SMT();
        config = smt.smtConfig;
        config.log.setChannels(new PrintStream(new ByteArrayOutputStream()), new PrintStream(new ByteArrayOutputStream()));
        config.smtFactory = new MarkingFactory();
    }

    private static void assertMarked(IResponse r) {
        Assert.assertTrue(String.valueOf(r), r instanceof IResponse.IError && MARK.equals(((IResponse.IError)r).errorMsg()));
    }

    @Test
    public void parseResponseIsInIParser() throws Exception {
        IParser p = config.smtFactory.createParser(config, config.smtFactory.createSource("sat", null));
        assertMarked(p.parseResponse("sat"));
    }

    @Test
    public void abstractSolverUsesTheConfiguredFactory() {
        assertMarked(new SmtAdapter(config).parse("sat"));
    }

    @Test
    public void z3_4_3UsesTheConfiguredFactory() {
        assertMarked(new Z3Adapter(config).parse("sat"));
    }
}
