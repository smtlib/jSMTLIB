/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.test;

import java.io.IOException;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.ICommand;
import org.smtlib.IParser;
import org.smtlib.IParser.ParserException;
import org.smtlib.IResponse;
import org.smtlib.ISolver;
import org.smtlib.IVisitor;
import org.smtlib.SMT;
import org.smtlib.impl.Command;
import org.smtlib.sexpr.Parser;

/** Commands that API users add (#177): a command with no arguments prints with Command's own writeArgs, and
 *  Command.error, which a command's parse method uses, reports a parse error; the --relax extension commands
 *  use it when they were found with --relax and are parsed again without it. */
public class UserCommandApiTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    /** A command with no arguments, as an API user might add: (ping); with --relax only, through Command.error */
    public static class C_ping extends Command {
        @Override public String commandName() { return "ping"; }
        public static C_ping parse(Parser p) throws IOException, ParserException {
            if (!p.smt().relax) throw error(p.smt(), p.commandName.pos(), "ping needs --relax");
            return new C_ping();
        }
        @Override public IResponse execute(ISolver solver) { return solver.smt().responseFactory.success(); }
        @Override public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
    }

    /** The command and the error the configuration's parser gives for the text */
    private static String parse(SMT.Configuration config, String text) throws Exception {
        IParser p = config.smtFactory.createParser(config, config.smtFactory.createSource(text, null));
        ICommand c = p.parseCommand();
        IResponse.IError e = p.lastError();
        return (c == null || c instanceof ICommand.Ierror ? "no command" : config.defaultPrinter.toString(c))
                .replace("\r\n", "\n") + " / " + (e == null ? "no error" : e.errorMsg());
    }

    @Test
    public void aCommandWithNoArgumentsPrintsByDefault() throws Exception {
        SMT.Configuration config = new SMT.Configuration();
        config.log.clearListeners();
        config.relax = true;
        config.commands.put("ping", C_ping.class);
        Assert.assertEquals("(ping) / no error", parse(config, "(ping)"));
        Assert.assertEquals("(ping)", config.defaultPrinter.toString(new C_ping()));
        // Command.error, from the command's own parse method
        config.relax = false;
        Assert.assertEquals("no command / ping needs --relax", parse(config, "(ping)"));
    }

    /** The --relax extension commands, found with --relax, are refused when parsed again without it */
    @Test
    public void extensionCommandsNeedRelax() throws Exception {
        SMT.Configuration config = new SMT.Configuration();
        config.log.clearListeners();
        // name, text, printed form
        String[][] cases = {
            { "what", "(what x)", "(what x)" },
            { "exec", "(exec ((check-sat)))", "(exec (\n(check-sat)\n))" },
            { "raw", "(raw \"(check-sat)\")", "(raw \"(check-sat)\")" } };
        for (String[] c : cases) {
            config.relax = true;
            Assert.assertEquals(c[2] + " / no error", parse(config, c[1]));
            config.relax = false;
            Assert.assertEquals("no command / The " + c[0] + " command is a jSMTLIB extension, allowed only with --relax", parse(config, c[1]));
        }
    }
}
