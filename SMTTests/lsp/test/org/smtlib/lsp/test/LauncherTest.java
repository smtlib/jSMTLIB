package org.smtlib.lsp.test;

import org.junit.Assume;
import org.junit.Test;

import java.io.File;
import java.nio.file.Files;

import java.nio.charset.StandardCharsets;
import java.util.concurrent.TimeUnit;

import static org.junit.Assert.*;

/**
 * Tests the server's own command line: its options, and jSMTLIB options given at launch.
 */
public class LauncherTest extends ProtocolTestBase {

    @Override
    protected boolean autoStart() {
        return false;
    }

    /** Runs the launcher to completion with the given arguments; returns {exit status, stdout, stderr} */
    private static String[] run(String... args) throws Exception {
        Process p = new ProcessBuilder(serverCommand(args)).start();
        p.getOutputStream().close();
        if (!p.waitFor(SHORT_TIMEOUT, TimeUnit.SECONDS)) {
            p.destroyForcibly();
            fail("launcher did not exit");
        }
        String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
        String err = new String(p.getErrorStream().readAllBytes(), StandardCharsets.UTF_8);
        return new String[] { Integer.toString(p.exitValue()), out, err };
    }

    @Test
    public void versionPrintsBothVersions() throws Exception {
        String[] r = run("--version");
        assertEquals("0", r[0]);
        assertTrue(r[1], r[1].startsWith("smtlib-lsp "));
        assertTrue(r[1], r[1].contains("jSMTLIB "));
    }

    @Test
    public void helpPrintsUsage() throws Exception {
        String[] r = run("--help");
        assertEquals("0", r[0]);
        assertTrue(r[1], r[1].contains("Usage: smtlib-lsp"));
    }

    @Test
    public void unknownOptionIsAnError() throws Exception {
        String[] r = run("--no-such-option");
        assertEquals("1", r[0]);
        assertTrue(r[2], r[2].contains("Unknown option: --no-such-option"));
        assertEquals("", r[1]);
    }

    @Test
    public void badOptionArgumentIsAnError() throws Exception {
        String[] r = run("--timeout", "abc");
        assertEquals("1", r[0]);
        assertTrue(r[2], r[2].contains("--timeout"));
        assertEquals("", r[1]);
    }

    @Test
    public void fileArgumentIsRejected() throws Exception {
        String[] r = run("foo.smt2");
        assertEquals("1", r[0]);
        assertTrue(r[2], r[2].contains("foo.smt2"));
    }

    @Test
    public void outOptionIsRejected() throws Exception {
        String[] r = run("--out", "x.txt");
        assertEquals("1", r[0]);
        assertTrue(r[2], r[2].contains("--out"));
    }

    /** Launches a server with the given SMTLIB_LSP_LOG (unset if null), initializes it, shuts it down */
    private static Process serverWithLog(String logEnv) throws Exception {
        ProcessBuilder pb = new ProcessBuilder(serverCommand());
        if (logEnv == null) pb.environment().remove("SMTLIB_LSP_LOG");
        else pb.environment().put("SMTLIB_LSP_LOG", logEnv);
        Process p = pb.start();
        RawLspClient c = new RawLspClient(p.getOutputStream(), p.getInputStream());
        int id = c.sendRequest("initialize", "{\"processId\":null,\"rootUri\":null,\"capabilities\":{}}");
        assertNotNull(c.responseTo(id, LAUNCH_TIMEOUT, TimeUnit.SECONDS));
        id = c.sendRequest("shutdown", null);
        assertNotNull(c.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS));
        c.sendNotification("exit", null);
        assertTrue(p.waitFor(SHORT_TIMEOUT, TimeUnit.SECONDS));
        c.stop();
        return p;
    }

    @Test
    public void logFileIsNamedByProcessId() throws Exception {
        Assume.assumeFalse(System.getProperty("os.name").startsWith("Windows"));
        Process p = serverWithLog(null);
        File log = new File("/tmp", "smtlib-lsp-" + p.pid() + ".log");
        try {
            String err = new String(p.getErrorStream().readAllBytes(), StandardCharsets.UTF_8);
            assertEquals("smtlib-lsp: logging to " + log + "\n", err.replace("\r\n", "\n"));
            assertTrue(log + " must exist", log.exists());
            assertTrue(Files.readString(log.toPath()).contains("[initialize]"));
        } finally {
            Files.deleteIfExists(log.toPath());
        }
    }

    @Test
    public void logFileFromEnvironment() throws Exception {
        File log = File.createTempFile("smtlib-lsp-test", ".log");
        try {
            serverWithLog(log.getPath());
            assertTrue(Files.readString(log.toPath()).contains("[initialize]"));
        } finally {
            Files.deleteIfExists(log.toPath());
        }
    }

    @Test
    public void stdioAndJsmtlibOptionsAreAccepted() throws Exception {
        startServer("--stdio", "--solver", "test", "--relax", "-t", "5");
        assertTrue(server.isAlive());
    }
}
