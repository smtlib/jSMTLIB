package org.smtlib.test;

import java.io.File;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Test;
import org.junit.runner.Description;
import org.junit.runner.Result;

/** LeakCheckListener reports, then ends, the processes and solver reader threads a test class leaves behind (#257). */
public class LeakCheckListenerTest {

    private final StringWriter log = new StringWriter();
    private final StringWriter summary = new StringWriter();
    private final LeakCheckListener listener =
            new LeakCheckListener(new PrintWriter(log, true), new PrintWriter(summary, true), 200);

    private static Description test(String className) {
        return Description.createTestDescription(className, "t");
    }

    private static Process sleeper() throws Exception {
        String java = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";
        return new ProcessBuilder(java, "-cp", System.getProperty("java.class.path"),
                SleepProcess.class.getName(), "60").start();
    }

    @Test
    public void leftoverProcessIsReportedAgainstItsClassAndEnded() throws Exception {
        listener.testStarted(test("p.Leaky"));
        Process p = sleeper();
        listener.testFinished(test("p.Leaky"));
        listener.testStarted(test("p.Next"));
        try {
            Assert.assertTrue("process ended", p.waitFor(10, TimeUnit.SECONDS));
            String text = log.toString();
            Assert.assertTrue(text, text.startsWith("LEAK p.Leaky: process " + p.pid() + " "));
            Assert.assertTrue(text, text.contains("java")); // Windows gives the command, not its arguments
            listener.testRunFinished(new Result());
            Assert.assertTrue(summary.toString(), summary.toString().contains("1 process"));
        } finally {
            p.destroyForcibly();
        }
    }

    @Test
    public void leftoverReaderThreadIsReported() throws Exception {
        Thread t = new Thread(() -> {
            try {
                Thread.sleep(60_000);
            } catch (InterruptedException e) {
                // ends the thread
            }
        }, "stdout-gobbler");
        t.setDaemon(true);
        listener.testStarted(test("p.Threads"));
        t.start();
        try {
            listener.testRunFinished(new Result());
            Assert.assertTrue(log.toString(), log.toString().startsWith("LEAK p.Threads: thread stdout-gobbler"));
            Assert.assertTrue(summary.toString(), summary.toString().contains("1 reader thread"));
        } finally {
            t.interrupt();
            t.join(5000);
        }
    }

    @Test
    public void cleanClassesReportNothing() {
        listener.testStarted(test("p.A"));
        listener.testStarted(test("p.B"));
        listener.testRunFinished(new Result());
        Assert.assertEquals("", log.toString());
        Assert.assertTrue(summary.toString(), summary.toString().startsWith("Leak check: nothing left over"));
    }
}
