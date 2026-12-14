package org.smtlib.test.example;

import org.smtlib.SMT;

/** The command-line tool with the user-supplied command assert-all added: the User
 *  Guide's example of registering a command. */
public class SMTWithAssertAll {

    /** Creates the tool, as SMT.main does, with assert-all registered */
    public static SMT create() {
        SMT smt = new SMT();
        smt.smtConfig.commands.put(C_assert_all.commandName, C_assert_all.class);
        return smt;
    }

    /** Runs the tool on the command-line arguments, as SMT.main does */
    public static void main(String[] args) {
        SMT smt = create();
        int exitValue = smt.exec(args);
        smt.cleanup();
        System.exit(exitValue);
    }
}
