package org.smtlib.lsp.test;

import com.google.gson.JsonObject;
import org.junit.Test;

import java.util.List;
import java.util.concurrent.TimeUnit;

import static org.junit.Assert.*;
import static org.smtlib.lsp.test.CheckingTest.FOO_WARNING;
import static org.smtlib.lsp.test.CheckingTest.RDL;
import static org.smtlib.lsp.test.CheckingTest.RDL_ERROR;

/**
 * The configuration's three layers (launch arguments, initializationOptions.args, the jsmtlib.args
 * setting), observed through their effect on checking: --relax removes the QF_RDL decimal error. (It
 * should also produce RDL_WARNING; see CheckingTest.relaxedDecimalWarning.)
 */
public class ConfigurationTest extends ProtocolTestBase {

    private static final String URI = "file:///test/config.smt2";
    private static final List<String> STRICT = List.of(RDL_ERROR, FOO_WARNING);
    private static final List<String> RELAXED = List.of(FOO_WARNING);

    @Override
    protected boolean autoStart() {
        return false;
    }

    private void changeSettings(String settingsJson) throws Exception {
        client.sendNotification("workspace/didChangeConfiguration", "{\"settings\":" + settingsJson + "}");
    }

    private String nextErrorMessage() throws Exception {
        JsonObject msg = client.nextNotification("window/showMessage", SHORT_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull("expected window/showMessage; stderr:\n" + stderr(), msg);
        assertEquals(1, msg.getAsJsonObject("params").get("type").getAsInt());
        return msg.getAsJsonObject("params").get("message").getAsString();
    }

    @Test
    public void defaultIsStrict() throws Exception {
        startServer();
        assertEquals(STRICT, summary(openAndCheck(URI, RDL)));
    }

    @Test
    public void launchArguments() throws Exception {
        startServer("--relax");
        assertEquals(RELAXED, summary(openAndCheck(URI, RDL)));
    }

    @Test
    public void initializationOptions() throws Exception {
        launch();
        initialize("{\"args\":[\"--relax\"]}");
        assertEquals(RELAXED, summary(openAndCheck(URI, RDL)));
    }

    @Test
    public void rejectedInitializationOptionsAreReported() throws Exception {
        launch();
        initialize("{\"args\":[\"--out\",\"x.txt\"]}");
        assertTrue(nextErrorMessage().contains("--out"));
        assertEquals(STRICT, summary(openAndCheck(URI, RDL)));
    }

    @Test
    public void settingChangeRechecksOpenDocuments() throws Exception {
        startServer();
        assertEquals(STRICT, summary(openAndCheck(URI, RDL)));
        changeSettings("{\"jsmtlib\":{\"args\":[\"--relax\"]}}");
        assertEquals(RELAXED, summary(diagsFrom(nextDiagsForUri(URI, PARSE_TIMEOUT))));
        changeSettings("{\"jsmtlib\":{\"args\":[]}}");
        assertEquals(STRICT, summary(diagsFrom(nextDiagsForUri(URI, PARSE_TIMEOUT))));
    }

    @Test
    public void settingAddsToLaunchArguments() throws Exception {
        startServer("--relax");
        changeSettings("{\"jsmtlib\":{\"args\":[\"-t\",\"5\"]}}");
        assertEquals(RELAXED, summary(openAndCheck(URI, RDL)));
    }

    @Test
    public void invalidSettingIsReportedAndIgnored() throws Exception {
        startServer("--relax");
        changeSettings("{\"jsmtlib\":{\"args\":[\"--timeout\",\"abc\"]}}");
        assertTrue(nextErrorMessage().contains("--timeout"));
        assertEquals(RELAXED, summary(openAndCheck(URI, RDL)));
    }

    @Test
    public void fileArgumentInSettingIsRejected() throws Exception {
        startServer();
        changeSettings("{\"jsmtlib\":{\"args\":[\"foo.smt2\"]}}");
        assertTrue(nextErrorMessage().contains("foo.smt2"));
    }

    @Test
    public void nonStringArgumentIsRejected() throws Exception {
        startServer();
        changeSettings("{\"jsmtlib\":{\"args\":[\"--relax\",5]}}");
        assertTrue(nextErrorMessage().contains("array of strings"));
    }

    @Test
    public void settingsWithoutJsmtlibSectionAreIgnored() throws Exception {
        startServer("--relax");
        changeSettings("{\"other\":{\"args\":[\"--timeout\",\"abc\"]}}");
        assertEquals(RELAXED, summary(openAndCheck(URI, RDL)));
    }
}
