package org.smtlib.lsp.test;

import com.google.gson.JsonObject;
import org.junit.Test;

import java.util.concurrent.TimeUnit;

import static org.junit.Assert.*;

/**
 * Tests the LSP initialize / initialized handshake over the wire.
 *
 * Verifies that the server:
 * - responds to initialize with the expected capabilities
 * - accepts the initialized notification without error
 * - responds to shutdown with null result
 * - terminates cleanly after exit
 */
public class InitializeTest extends ProtocolTestBase {

    @Override
    protected boolean autoStart() {
        return false;
    }

    @Test
    public void initializeReturnsCapabilities() throws Exception {
        launch();
        JsonObject resp = initialize(null);

        assertFalse("Initialize must not return an error", resp.has("error"));
        assertTrue("Initialize must return a result", resp.has("result"));

        JsonObject caps = resp.getAsJsonObject("result").getAsJsonObject("capabilities");
        assertNotNull("Capabilities must be present", caps);

        // textDocumentSync: 1 = Full
        assertEquals("textDocumentSync should be Full (1)",
                1, caps.get("textDocumentSync").getAsInt());

        assertTrue("hoverProvider must be true",
                caps.get("hoverProvider").getAsBoolean());
        assertTrue("documentSymbolProvider must be true",
                caps.get("documentSymbolProvider").getAsBoolean());
        assertTrue("workspaceSymbolProvider must be true",
                caps.get("workspaceSymbolProvider").getAsBoolean());
    }

    @Test
    public void exitAfterShutdownHasStatusZero() throws Exception {
        startServer();
        int id = client.sendRequest("shutdown", null);
        assertNotNull(client.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS));
        client.sendNotification("exit", null);
        assertTrue("server must exit", server.waitFor(SHORT_TIMEOUT, TimeUnit.SECONDS));
        assertEquals(0, server.exitValue());
    }

    @Test
    public void exitWithoutShutdownHasStatusOne() throws Exception {
        startServer();
        client.sendNotification("exit", null);
        assertTrue("server must exit", server.waitFor(SHORT_TIMEOUT, TimeUnit.SECONDS));
        assertEquals(1, server.exitValue());
    }

    @Test
    public void shutdownReturnsNull() throws Exception {
        startServer();
        client.sendRequest("shutdown", null);
        JsonObject resp = client.nextResponse(SHORT_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull("Expected shutdown response", resp);
        assertFalse("Shutdown must not return an error", resp.has("error"));
        // result must be null (JSON null)
        assertTrue("Shutdown result must be null",
                resp.has("result") && resp.get("result").isJsonNull());
    }

    @Test
    public void unknownRequestReturnsMethodNotFound() throws Exception {
        startServer();
        client.sendRequest("smtlib/nonExistentMethod", "{}");
        JsonObject resp = client.nextResponse(SHORT_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull("Expected a response to unknown method", resp);
        // LSP4J returns an error with code -32601 (MethodNotFound)
        assertTrue("Unknown method must return an error", resp.has("error"));
        assertEquals("Error code must be MethodNotFound (-32601)",
                -32601, resp.getAsJsonObject("error").get("code").getAsInt());
    }
}
