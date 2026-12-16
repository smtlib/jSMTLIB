/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.test;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.PrintStream;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.IParser;
import org.smtlib.IResponse;
import org.smtlib.ISort;
import org.smtlib.Log;
import org.smtlib.SMT;
import org.smtlib.sexpr.Printer;
import org.smtlib.solvers.Solver_test;

/** Code that only code outside jSMTLIB reaches (#177): an adapter that does not support an operation, the
 *  printers' writes to a stream, and the log's report of held output. */
public class UserReachableApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private static final String JAVA = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";

    /** An adapter, as a third party might write, that signals an operation it does not support in the standard
     *  Java way */
    public static class UnsupportingSolver extends Solver_test {
        public UnsupportingSolver(SMT.Configuration config, String exec) { super(config, exec); }
        @Override public IResponse check_sat() { throw new UnsupportedOperationException("no check-sat here"); }
    }

    /** An operation the adapter does not support is the command's error, and the run goes on */
    @Test
    public void anAdaptersUnsupportedOperationIsTheCommandsError() {
        SMT smt = new SMT();
        smt.smtConfig.props = smt.smtConfig.readProperties();
        smt.smtConfig.props.setProperty("org.smtlib.solver_uoe.adapter", UnsupportingSolver.class.getName());
        smt.smtConfig.props.setProperty("org.smtlib.solver_uoe.exec", JAVA);
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        PrintStream out = new PrintStream(buf);
        smt.smtConfig.log.setChannels(out, out);
        smt.smtConfig.stdout = out;
        smt.smtConfig.stderr = out;
        smt.exec(new String[] { "--solver", "uoe", "--text", "(set-logic QF_UF)\n(check-sat)\n(echo \"after\")\n" });
        smt.cleanup();
        out.flush();
        Assert.assertEquals("success\n(check-sat)\n^^^^^^^^^^^\n(error \"The uoe solver does not support this operation: no check-sat here\")\n\"after\"\n",
                buf.toString().replace("\r\n", "\n"));
    }

    private static ICommand.IScript script(SMT.Configuration config, String text) throws Exception {
        IParser p = config.smtFactory.createParser(config, config.smtFactory.createSource(text, null));
        java.util.List<ICommand> commands = new java.util.ArrayList<>();
        while (!p.isEOD()) commands.add(p.parseCommand());
        return config.commandFactory.script(null, commands);
    }

    /** A sort written in parentheses with no parameters, (U), which API code can build (the parser reports
     *  the text first), is the type checker's error */
    @Test
    public void aParenthesizedSortWithoutParametersIsAnError() throws Exception {
        SMT.Configuration config = new SMT.Configuration();
        IExpr.IFactory f = config.exprFactory;
        Solver_test solver = new Solver_test(config, "test");
        solver.start();
        Assert.assertTrue(script(config, "(set-logic ALL)(declare-sort U 0)").execute(solver).isOK());
        ISort u = new org.smtlib.impl.Sort.Application(f.symbol("U"), java.util.List.of(), true);
        Assert.assertEquals("(U)", config.defaultPrinter.toString(u));
        IResponse r = config.commandFactory.declare_fun(f.symbol("c"), java.util.List.of(), u).execute(solver);
        Assert.assertEquals("(error \"The sort symbol U takes no parameters, so it is written without parentheses\")",
                config.defaultPrinter.toString(r));
        // without the parentheses, the same declaration is fine
        ISort plain = new org.smtlib.impl.Sort.Application(f.symbol("U"), java.util.List.of(), false);
        Assert.assertTrue(config.commandFactory.declare_fun(f.symbol("c"), java.util.List.of(), plain).execute(solver).isOK());
    }

    /** The printers write to a PrintStream as they do to a Writer */
    @Test
    public void printersWriteToAStream() throws Exception {
        SMT.Configuration config = new SMT.Configuration();
        IExpr.IFactory f = config.exprFactory;
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        PrintStream out = new PrintStream(buf);
        Printer.write(config, out, f.fcn(f.symbol("+"), f.symbol("x"), f.numeral(1)));
        Assert.assertEquals("(+ x 1)", buf.toString());

        buf.reset();
        Printer.WithLines.write(config, out, script(config, "(set-logic QF_UF)(check-sat)"));
        Assert.assertEquals("(\n1: (set-logic QF_UF)\n2: (check-sat)\n)", buf.toString().replace("\r\n", "\n"));
    }

    /** Output held behind a response not yet known is reported as held until it is flushed */
    @Test
    public void theLogReportsHeldOutput() {
        SMT.Configuration config = new SMT.Configuration();
        Log log = config.log;
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        PrintStream out = new PrintStream(buf);
        log.setChannels(out, out);
        Assert.assertFalse(log.isHolding());
        boolean[] ready = { false };
        log.hold(new Log.IPendingOutput() {
            @Override public boolean isReady() { return ready[0]; }
            @Override public void print() { log.logOut("first"); }
        });
        Assert.assertTrue(log.isHolding());
        log.logOut("second");
        log.flush();
        out.flush();
        Assert.assertTrue("not ready: still held", log.isHolding());
        Assert.assertEquals("", buf.toString());
        ready[0] = true;
        log.flush();
        out.flush();
        Assert.assertFalse(log.isHolding());
        Assert.assertEquals("first\nsecond\n", buf.toString().replace("\r\n", "\n"));
    }
}
