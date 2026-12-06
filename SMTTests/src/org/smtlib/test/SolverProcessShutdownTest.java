package org.smtlib.test;

import java.io.File;
import java.nio.charset.StandardCharsets;
import java.util.concurrent.TimeUnit;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.SolverProcess;

/**
 * A SolverProcess never outlives the JVM: one asked to start while the JVM is exiting is not
 * launched, and one whose launch fails leaves no shutdown hook behind.
 */
public class SolverProcessShutdownTest {

    @Rule public Timeout timeout = new Timeout(2, TimeUnit.MINUTES);

    @Test
    public void startDuringJvmShutdownLaunchesNothing() throws Exception {
        String javaBin = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";
        Process driver = new ProcessBuilder(javaBin, "-cp", System.getProperty("java.class.path"),
                StartDuringShutdownDriver.class.getName()).redirectErrorStream(true).start();
        String out = new String(driver.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
        Assert.assertTrue("driver did not finish", driver.waitFor(1, TimeUnit.MINUTES));
        // Kill any process the driver launched, whatever the verdict
        Matcher m = Pattern.compile("(?:STARTED|ORPHAN) (\\d+)").matcher(out);
        if (m.find()) ProcessHandle.of(Long.parseLong(m.group(1))).ifPresent(ProcessHandle::destroyForcibly);
        Assert.assertEquals("REFUSED", out.trim());
    }

    /** Exposes the shutdown hook, which SolverProcess keeps in a protected field. */
    static class Probe extends SolverProcess {
        Probe(String[] cmd) { super(cmd, "\n", null); }
        Thread hook() { return shutdownThread; }
    }

    @Test
    public void failedLaunchLeavesNoHook() {
        Probe p = new Probe(new String[]{"no-such-solver-executable"});
        try {
            p.start(false);
            Assert.fail("start() did not throw");
        } catch (SolverProcess.ProverException e) {
            Assert.assertNull("shutdown hook left registered", p.hook());
        }
    }
}
