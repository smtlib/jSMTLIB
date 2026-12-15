package org.smtlib.test;

import java.io.File;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;
import java.util.stream.Collectors;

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

    private static Process sleeper(String... more) throws Exception {
        String java = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";
        List<String> cmd = new ArrayList<>(List.of(java, "-cp", System.getProperty("java.class.path"),
                SleepProcess.class.getName(), "60"));
        cmd.addAll(List.of(more));
        return new ProcessBuilder(cmd).start();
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
            Assert.assertTrue(summary + text, summary.toString().contains("1 process"));
        } finally {
            p.destroyForcibly();
        }
    }

    /** A leftover process and the process it started (a wrapper script and its solver) are one leak, and both end */
    @Test
    public void leftoverProcessTreeIsOneLeakAndAllOfItEnds() throws Exception {
        listener.testStarted(test("p.Leaky"));
        Process p = sleeper("child");
        long deadline = System.currentTimeMillis() + 10_000;
        while (p.descendants().findAny().isEmpty() && System.currentTimeMillis() < deadline) Thread.sleep(50);
        List<ProcessHandle> child = p.descendants().collect(Collectors.toList());
        Assert.assertFalse("the child process started", child.isEmpty());
        listener.testFinished(test("p.Leaky"));
        listener.testStarted(test("p.Next"));
        try {
            Assert.assertTrue("process ended", p.waitFor(10, TimeUnit.SECONDS));
            for (ProcessHandle c : child) {
                Assert.assertTrue("child " + c.pid() + " ended", c.onExit().get(10, TimeUnit.SECONDS) != null);
            }
            String text = log.toString();
            Assert.assertTrue(text, text.startsWith("LEAK p.Leaky: process " + p.pid() + " "));
            Assert.assertEquals(text, 1, text.lines().count());
            listener.testRunFinished(new Result());
            Assert.assertTrue(summary + text, summary.toString().contains("1 process"));
        } finally {
            child.forEach(ProcessHandle::destroyForcibly);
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
