package org.smtlib.test;

import java.io.File;

/** Standalone helper process for SolverProcessShutdownTest: stands in for a solver busy on a long
 *  query, so it neither reads its input nor ends when its parent does. Sleeps for the number of
 *  seconds given as its argument (default 60). A second argument "child" first starts another
 *  SleepProcess, as a wrapper script starts its solver (LeakCheckListenerTest). */
public class SleepProcess {
    public static void main(String[] args) throws Exception {
        String seconds = args.length > 0 ? args[0] : "60";
        if (args.length > 1 && args[1].equals("child")) {
            String java = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";
            new ProcessBuilder(java, "-cp", System.getProperty("java.class.path"),
                    SleepProcess.class.getName(), seconds).start();
        }
        Thread.sleep(1000L * Integer.parseInt(seconds));
    }
}
