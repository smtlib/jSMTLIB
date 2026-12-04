package org.smtlib.solvers;

import org.smtlib.SMT;

/** yices2 2.6.5: by default it answers get-model in yices's own model format, not SMT-LIB's; with
 *  --smt2-model-format it answers {@code (model (define-fun ...) ...)}, whose wrapper
 *  AbstractSolver#modelResponse removes. yices2 2.7.0 answers in SMT-LIB format and rejects the flag. */
public class Solver_yices2_2_6 extends Solver_yices2 {

    /** Creates an adapter that launches the solver with the given command line. */
    public Solver_yices2_2_6(SMT.Configuration smtConfig, /*@NonNull*/ String[] command) {
        super(smtConfig, command);
    }

    /** Creates an adapter that launches the given executable. */
    public Solver_yices2_2_6(SMT.Configuration smtConfig, /*@NonNull*/ String executable) {
        super(smtConfig, withModelFormat(command(smtConfig, executable)));
    }

    private static String[] withModelFormat(String[] args) {
        String[] result = java.util.Arrays.copyOf(args, args.length + 1);
        result[args.length] = "--smt2-model-format";
        return result;
    }
}
