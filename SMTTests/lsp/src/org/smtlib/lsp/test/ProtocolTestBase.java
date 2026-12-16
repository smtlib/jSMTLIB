package org.smtlib.lsp.test;

import com.google.gson.JsonArray;
import com.google.gson.JsonObject;
import org.junit.After;
import org.junit.Before;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;

/**
 * Base class for over-the-wire LSP tests.
 *
 * Each test launches the server as a separate process, with the command the smtlib-lsp script runs, and
 * talks to it through the process's stdin and stdout with {@link RawLspClient}. The class path comes from
 * the system property lsp.server.classpath (set by the Makefile). After each test the server must not have
 * written anything but protocol messages to stdout.
 *
 * By default {@code setUp} launches the server with no arguments and completes the initialize handshake;
 * a test class that needs to control either overrides {@link #autoStart}.
 */
public abstract class ProtocolTestBase {

    /** Timeout for operations that complete quickly (initialize, symbol lookup, etc.). */
    protected static final long SHORT_TIMEOUT = 5;

    /** Timeout for the server's start and initialize response: a JVM start, slow on a loaded machine */
    protected static final long LAUNCH_TIMEOUT = 30;

    /** Timeout for operations that involve a parse+debounce cycle. */
    protected static final long PARSE_TIMEOUT = 5;

    protected Process      server;
    protected RawLspClient client;
    private final ByteArrayOutputStream stderr = new ByteArrayOutputStream();

    /** Whether setUp launches and initializes the server */
    protected boolean autoStart() {
        return true;
    }

    @Before
    public void setUp() throws Exception {
        if (autoStart()) startServer();
    }

    @After
    public void tearDown() throws Exception {
        stopServer();
    }

    /** Shuts the server down, checking that it wrote nothing but protocol messages to stdout */
    protected void stopServer() throws Exception {
        if (server == null) return;
        try {
            if (server.isAlive()) {
                try {
                    client.sendRequest("shutdown", null);
                    client.sendNotification("exit", null);
                } catch (IOException e) {
                    // already gone
                }
                if (!server.waitFor(SHORT_TIMEOUT, TimeUnit.SECONDS)) server.destroyForcibly();
            }
            assertEquals("protocol violations on the server's stdout; server stderr:\n" + stderr(),
                    List.of(), client.violations());
            // code marked with Utils.jacocoNeverExecuted() ran in the server: a mark (or the code) is wrong
            assertFalse("code marked as never executed ran; server stderr:\n" + stderr(),
                    stderr().contains("Utils.jacocoNeverExecuted is unexpectedly called"));
        } finally {
            client.stop();
            server.destroyForcibly();
            server = null;
        }
    }

    // -----------------------------------------------------------------------
    // Server lifecycle
    // -----------------------------------------------------------------------

    /** The command that launches the server with the given arguments */
    protected static List<String> serverCommand(String... args) {
        String cp = System.getProperty("lsp.server.classpath");
        assertNotNull("system property lsp.server.classpath must be set", cp);
        List<String> cmd = new ArrayList<>();
        cmd.add(System.getProperty("java.home") + File.separator + "bin" + File.separator + "java");
        String agent = coverageAgent();
        if (agent != null) cmd.add(agent);
        cmd.add("-cp");
        cmd.add(cp);
        cmd.add("org.smtlib.lsp.ServerLauncher");
        cmd.addAll(List.of(args));
        return cmd;
    }

    /** With coverage on (the Makefile sets lsp.server.javaagent from SMTTests/setup-coverage), the JaCoCo agent
     *  option for the server's JVM, else null. Per test (COV_BY_TEST_DIR set), its @COV_TEST@ becomes the current
     *  test's file stem, which PerTestCoverageListener writes to .current-test, so the server's coverage goes to
     *  that test's .exec file, as runscript does for the main suite's child JVMs. */
    static /*@Nullable*/ String coverageAgent() {
        String agent = System.getProperty("lsp.server.javaagent");
        if (agent == null || agent.isBlank()) return null;
        String byTestDir = System.getenv("COV_BY_TEST_DIR");
        if (byTestDir != null && agent.contains("@COV_TEST@")) {
            try {
                String stem = java.nio.file.Files.readString(new File(byTestDir, ".current-test").toPath()).trim();
                agent = agent.replace("@COV_TEST@", stem);
            } catch (IOException e) {
                throw new IllegalStateException("per-test coverage: cannot read " + byTestDir + "/.current-test", e);
            }
        }
        return agent;
    }

    /** Launches the server process with the given arguments, without initializing it */
    protected void launch(String... args) throws IOException {
        ProcessBuilder pb = new ProcessBuilder(serverCommand(args));
        pb.environment().put("SMTLIB_LSP_LOG", "stderr");
        server = pb.start();
        drain(server.getErrorStream(), stderr);
        client = new RawLspClient(server.getOutputStream(), server.getInputStream());
    }

    /** Sends initialize (with the given initializationOptions JSON, or none if null) and returns the response */
    protected JsonObject initialize(String initializationOptions) throws Exception {
        return initialize(initializationOptions, "{}");
    }

    /** Sends initialize with the given initializationOptions (none if null) and client capabilities */
    protected JsonObject initialize(String initializationOptions, String capabilities) throws Exception {
        int id = client.sendRequest("initialize",
                "{\"processId\":null,\"rootUri\":null,\"capabilities\":" + capabilities
                + (initializationOptions == null ? "" : ",\"initializationOptions\":" + initializationOptions)
                + "}");
        JsonObject resp = client.responseTo(id, LAUNCH_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull("Server must respond to initialize; stderr:\n" + stderr(), resp);
        client.sendNotification("initialized", "{}");
        return resp;
    }

    /** Launches the server with the given arguments and completes the initialize handshake */
    protected void startServer(String... args) throws Exception {
        launch(args);
        initialize(null);
    }

    /** What the server has written to stderr so far */
    protected String stderr() {
        synchronized (stderr) {
            return stderr.toString();
        }
    }

    private static void drain(InputStream in, ByteArrayOutputStream sink) {
        Thread t = new Thread(() -> {
            byte[] buf = new byte[4096];
            try {
                int n;
                while ((n = in.read(buf)) > 0) {
                    synchronized (sink) {
                        sink.write(buf, 0, n);
                    }
                }
            } catch (IOException e) {
                // process ended
            }
        }, "server-stderr");
        t.setDaemon(true);
        t.start();
    }

    // -----------------------------------------------------------------------
    // JSON helpers
    // -----------------------------------------------------------------------

    /** Escape a Java string for embedding as a JSON string value. */
    protected static String jsonEscape(String s) {
        return s.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n");
    }

    /** Build a didOpen params JSON string for a .smt2 document. */
    protected static String didOpenParams(String uri, String text) {
        return "{\"textDocument\":{\"uri\":\"" + uri
                + "\",\"languageId\":\"smt2\",\"version\":1,"
                + "\"text\":\"" + jsonEscape(text) + "\"}}";
    }

    // -----------------------------------------------------------------------
    // Document lifecycle notifications
    // -----------------------------------------------------------------------

    protected void didOpen(String uri, String text) throws Exception {
        client.sendNotification("textDocument/didOpen", didOpenParams(uri, text));
    }

    protected void didChange(String uri, int version, String text) throws Exception {
        client.sendNotification("textDocument/didChange",
                "{\"textDocument\":{\"uri\":\"" + uri + "\",\"version\":" + version + "},"
                + "\"contentChanges\":[{\"text\":\"" + jsonEscape(text) + "\"}]}");
    }

    protected void didSave(String uri) throws Exception {
        client.sendNotification("textDocument/didSave",
                "{\"textDocument\":{\"uri\":\"" + uri + "\"}}");
    }

    protected void didClose(String uri) throws Exception {
        client.sendNotification("textDocument/didClose",
                "{\"textDocument\":{\"uri\":\"" + uri + "\"}}");
    }

    // -----------------------------------------------------------------------
    // publishDiagnostics helpers
    // -----------------------------------------------------------------------

    /**
     * Wait for the next {@code textDocument/publishDiagnostics} notification for
     * any URI that contains {@code uriFragment}.
     */
    protected JsonObject nextDiagsFor(String uriFragment, long timeoutSec)
            throws InterruptedException {
        long deadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(timeoutSec);
        while (true) {
            long remaining = deadline - System.nanoTime();
            if (remaining <= 0) return null;
            JsonObject msg = client.nextNotification(
                    "textDocument/publishDiagnostics", remaining, TimeUnit.NANOSECONDS);
            if (msg == null) return null;
            if (msg.getAsJsonObject("params").get("uri").getAsString().contains(uriFragment))
                return msg;
        }
    }

    /**
     * Wait for the next {@code textDocument/publishDiagnostics} for an exact URI.
     */
    protected JsonObject nextDiagsForUri(String uri, long timeoutSec)
            throws InterruptedException {
        long deadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(timeoutSec);
        while (true) {
            long remaining = deadline - System.nanoTime();
            if (remaining <= 0) return null;
            JsonObject msg = client.nextNotification(
                    "textDocument/publishDiagnostics", remaining, TimeUnit.NANOSECONDS);
            if (msg == null) return null;
            if (uri.equals(msg.getAsJsonObject("params").get("uri").getAsString()))
                return msg;
        }
    }

    /**
     * Poll until a {@code publishDiagnostics} arrives for the given URI that
     * has at least one diagnostic.  Skips empty notifications.
     */
    protected JsonObject nextNonEmptyDiagsForUri(String uri, long timeoutSec)
            throws InterruptedException {
        long deadline = System.nanoTime() + TimeUnit.SECONDS.toNanos(timeoutSec);
        while (true) {
            long remaining = deadline - System.nanoTime();
            if (remaining <= 0) return null;
            JsonObject msg = client.nextNotification(
                    "textDocument/publishDiagnostics", remaining, TimeUnit.NANOSECONDS);
            if (msg == null) return null;
            JsonObject params = msg.getAsJsonObject("params");
            if (!uri.equals(params.get("uri").getAsString())) continue;
            if (!params.getAsJsonArray("diagnostics").isEmpty()) return msg;
        }
    }

    // -----------------------------------------------------------------------
    // Diagnostic inspection
    // -----------------------------------------------------------------------

    /** True if any diagnostic in {@code diags} has an error message containing {@code fragment}. */
    protected static boolean hasMessageContaining(JsonArray diags, String fragment) {
        for (int i = 0; i < diags.size(); i++) {
            JsonObject d = diags.get(i).getAsJsonObject();
            if (d.has("message") && d.get("message").getAsString().contains(fragment))
                return true;
        }
        return false;
    }

    /** Return the diagnostic array from a {@code publishDiagnostics} notification. */
    protected static JsonArray diagsFrom(JsonObject notification) {
        return notification.getAsJsonObject("params").getAsJsonArray("diagnostics");
    }

    /** Opens a document and returns the diagnostics first published for it */
    protected JsonArray openAndCheck(String uri, String text) throws Exception {
        didOpen(uri, text);
        JsonObject notif = nextDiagsForUri(uri, PARSE_TIMEOUT);
        assertNotNull("Expected publishDiagnostics for " + uri + "; stderr:\n" + stderr(), notif);
        return diagsFrom(notif);
    }

    /** "line:severity:message" for each diagnostic (severity 1 is Error, 2 Warning) */
    protected static List<String> summary(JsonArray diags) {
        List<String> result = new ArrayList<>();
        for (int i = 0; i < diags.size(); i++) {
            JsonObject d = diags.get(i).getAsJsonObject();
            result.add(d.getAsJsonObject("range").getAsJsonObject("start").get("line").getAsInt()
                    + ":" + d.get("severity").getAsInt() + ":" + d.get("message").getAsString());
        }
        return result;
    }

    /** Return the zero-based start line of the first diagnostic, or -1. */
    protected static int firstDiagLine(JsonArray diags) {
        if (diags == null || diags.isEmpty()) return -1;
        return diags.get(0).getAsJsonObject()
                .getAsJsonObject("range")
                .getAsJsonObject("start")
                .get("line").getAsInt();
    }
}
