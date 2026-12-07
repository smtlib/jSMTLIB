package org.smtlib.test;

import java.io.File;

import org.smtlib.SolverProcess;

/** Standalone helper process for SolverProcessShutdownTest: starts a SolverProcess from a JVM shutdown
 *  hook, as a solver thread does that is still running when the JVM exits, and prints the outcome:
 *  STARTED pid, REFUSED, or ORPHAN pid (start() failed but left the process running). */
public class StartDuringShutdownDriver {

    /** Exposes the started process, which SolverProcess keeps in a protected field. */
    static class Probe extends SolverProcess {
        Probe(String[] cmd) { super(cmd, "\n", null); }
        Process started() { return process; }
    }

    public static void main(String[] args) {
        String javaBin = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";
        String[] cmd = {javaBin, "-cp", System.getProperty("java.class.path"), SleepProcess.class.getName()};
        Runtime.getRuntime().addShutdownHook(new Thread(() -> {
            Probe p = new Probe(cmd);
            try {
                p.start(false);
                System.out.println("STARTED " + p.started().pid());
            } catch (SolverProcess.ProverException e) {
                Process orphan = p.started();
                System.out.println(orphan != null ? "ORPHAN " + orphan.pid() : "REFUSED");
            }
            System.out.flush();
        }));
    }
}
