package org.smtlib.test;

import java.io.File;
import java.nio.file.Files;
import java.util.List;
import java.util.Set;
import java.util.concurrent.TimeUnit;
import java.util.stream.Collectors;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.SMT;

/** SMT.startSolver ends a solver whose start fails after its process was launched (#257): here StubSolver
 *  rejects the --seed sent at start. */
public class StartSolverFailureCleanupTest {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private static Set<Long> children() {
        return ProcessHandle.current().descendants().filter(ProcessHandle::isAlive)
                .map(ProcessHandle::pid).collect(Collectors.toSet());
    }

    @Test
    public void failedStartLeavesNoProcess() throws Exception {
        File stub = File.createTempFile("startFailure", ".stub");
        stub.deleteOnExit();
        Files.write(stub.toPath(), List.of("success", "unsupported", "success"));
        String java = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";
        SMT smt = new SMT();
        smt.smtConfig.props = smt.smtConfig.readProperties();
        smt.smtConfig.props.setProperty("org.smtlib.solver_generic.exec", java);
        smt.smtConfig.props.setProperty("org.smtlib.solver_generic.command", String.join(",", java, "-cp",
                System.getProperty("java.class.path"), StubSolver.class.getName(), stub.getAbsolutePath()));
        smt.smtConfig.log.clearListeners();
        smt.smtConfig.log.addListener(new JUnitListener());
        smt.smtConfig.seed = 5;

        Set<Long> before = children();
        Assert.assertNull("the start fails", smt.startSolver(smt.smtConfig, "generic", null));
        long deadline = System.currentTimeMillis() + 5000;
        Set<Long> left;
        do {
            left = children();
            left.removeAll(before);
        } while (!left.isEmpty() && System.currentTimeMillis() < deadline);
        for (long pid : left) ProcessHandle.of(pid).ifPresent(ProcessHandle::destroyForcibly);
        Assert.assertTrue("processes left running: " + left, left.isEmpty());
    }
}
