package org.smtlib.test;

/** Standalone helper process for SolverProcessShutdownTest: stands in for a solver busy on a long
 *  query, so it neither reads its input nor ends when its parent does. Sleeps for the number of
 *  seconds given as its argument (default 60). */
public class SleepProcess {
    public static void main(String[] args) throws InterruptedException {
        Thread.sleep(1000L * (args.length > 0 ? Integer.parseInt(args[0]) : 60));
    }
}
