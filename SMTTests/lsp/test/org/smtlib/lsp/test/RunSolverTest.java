package org.smtlib.lsp.test;

import com.google.gson.JsonObject;
import org.junit.Assume;
import org.junit.Test;

import java.io.File;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;

import static org.junit.Assert.*;

/**
 * Solver runs: the cases the golden scripts (tests/run) cannot express — cancellation, code-lens refresh
 * requests, and a real solver (skipped where absent).
 */
public class RunSolverTest extends ProtocolTestBase {

    private static final String URI = "file:///test/run.smt2";
    private static final long RUN_TIMEOUT = 20;

    static final String SAT = "(set-logic QF_UF)\n"
            + "(declare-fun p () Bool)\n"
            + "(assert p)\n"
            + "(check-sat)\n";

    @Override
    protected boolean autoStart() {
        return false;
    }

    private int sendRun(String uri, String extraArgsJson) throws Exception {
        return client.sendRequest("workspace/executeCommand",
                "{\"command\":\"jsmtlib.runSolver\",\"arguments\":[{\"uri\":\"" + uri + "\""
                + (extraArgsJson == null ? "" : ",\"args\":" + extraArgsJson) + "}]}");
    }

    /** Runs the solver on URI and returns the command's result */
    private JsonObject run(String extraArgsJson) throws Exception {
        JsonObject resp = client.responseTo(sendRun(URI, extraArgsJson), RUN_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull("expected a response to runSolver; stderr:\n" + stderr(), resp);
        assertFalse(resp.toString(), resp.has("error"));
        return resp.getAsJsonObject("result");
    }

    private List<String> lenses() throws Exception {
        int id = client.sendRequest("textDocument/codeLens", "{\"textDocument\":{\"uri\":\"" + URI + "\"}}");
        JsonObject resp = client.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull(resp);
        List<String> list = new ArrayList<>();
        for (var e : resp.getAsJsonArray("result")) {
            JsonObject lens = e.getAsJsonObject();
            JsonObject cmd = lens.getAsJsonObject("command");
            assertEquals("jsmtlib.runSolver", cmd.get("command").getAsString());
            list.add(lens.getAsJsonObject("range").getAsJsonObject("start").get("line").getAsInt()
                    + ":" + cmd.get("title").getAsString());
        }
        return list;
    }

    @Test
    public void codeLensRefreshIsRequestedWhenSupported() throws Exception {
        launch();
        int id = client.sendRequest("initialize", "{\"processId\":null,\"rootUri\":null,"
                + "\"capabilities\":{\"workspace\":{\"codeLens\":{\"refreshSupport\":true}}}}");
        assertNotNull(client.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS));
        client.sendNotification("initialized", "{}");
        openAndCheck(URI, SAT);
        run(null);
        JsonObject req = client.nextRequest("workspace/codeLens/refresh", SHORT_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull(req);
        client.respond(req.get("id"), "null");
    }

    /** A solver executable that never answers */
    private static String silentSolver() throws Exception {
        Assume.assumeFalse("needs a shell script", System.getProperty("os.name").startsWith("Windows"));
        File f = File.createTempFile("silent-solver", ".sh");
        f.deleteOnExit();
        Files.writeString(f.toPath(), "#!/bin/sh\nexec sleep 60\n");
        assertTrue(f.setExecutable(true));
        return f.getAbsolutePath();
    }

    @Test
    public void cancelRunStopsTheSolver() throws Exception {
        String silent = silentSolver();
        startServer();
        openAndCheck(URI, SAT);
        int id = sendRun(URI, "[\"--solver\",\"z3-4.16.0\",\"--exec\",\"" + silent + "\"]");
        Thread.sleep(1000);
        int cancel = client.sendRequest("workspace/executeCommand",
                "{\"command\":\"jsmtlib.cancelRun\",\"arguments\":[{\"uri\":\"" + URI + "\"}]}");
        JsonObject c = client.responseTo(cancel, SHORT_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull(c);
        assertTrue(c.toString(), c.get("result").getAsBoolean());
        JsonObject resp = client.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull("the cancelled run must answer; stderr:\n" + stderr(), resp);
        assertTrue(resp.toString(), resp.getAsJsonObject("result").get("cancelled").getAsBoolean());
    }

    @Test
    public void cancelRequestStopsTheSolver() throws Exception {
        String silent = silentSolver();
        startServer();
        openAndCheck(URI, SAT);
        int id = sendRun(URI, "[\"--solver\",\"z3-4.16.0\",\"--exec\",\"" + silent + "\"]");
        Thread.sleep(1000);
        client.sendNotification("$/cancelRequest", "{\"id\":" + id + "}");
        JsonObject resp = client.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull("the cancelled request must answer; stderr:\n" + stderr(), resp);
        assertEquals(resp.toString(), -32800, resp.getAsJsonObject("error").get("code").getAsInt());
        // the solver process is gone: a new run on the document is not blocked
        JsonObject r = run(null);
        assertEquals("test", r.get("solver").getAsString());
    }

    @Test
    public void realSolverRun() throws Exception {
        String dir = System.getenv("SMT_SOLVER_DIR");
        Assume.assumeTrue("z3-4.16.0 not present", dir != null && new File(dir, "z3-4.16.0").exists());
        startServer("--solver", "z3-4.16.0");
        openAndCheck(URI, SAT + "(assert (not p))\n(check-sat)\n");
        JsonObject r = run(null);
        assertEquals("z3-4.16.0", r.get("solver").getAsString());
        assertEquals("unsat", r.get("status").getAsString());
        assertEquals(List.of("3:sat (z3-4.16.0)  Run z3-4.16.0", "5:unsat (z3-4.16.0)  Run z3-4.16.0"), lenses());
    }
}
