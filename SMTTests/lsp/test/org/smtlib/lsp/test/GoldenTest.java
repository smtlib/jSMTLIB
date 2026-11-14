package org.smtlib.lsp.test;

import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;

import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;
import java.util.stream.Stream;

import static org.junit.Assert.*;

/**
 * Runs each step script {@code tests/<area>/<name>.lsp} against a freshly launched server and compares
 * the transcript with the golden {@code <name>.lsp.out}. On a mismatch the transcript is written to
 * {@code <name>.lsp.out.actual}. The script's syntax is described in tests/README.md.
 */
@RunWith(Parameterized.class)
public class GoldenTest extends ProtocolTestBase {

    private static final long RUN_TIMEOUT = 20;

    @Parameterized.Parameters(name = "{0}")
    public static List<Object[]> scripts() throws IOException {
        File root = testsDir();
        List<Object[]> list = new ArrayList<>();
        try (Stream<java.nio.file.Path> paths = Files.walk(root.toPath())) {
            paths.filter(p -> p.toString().endsWith(".lsp")).sorted()
                 .forEach(p -> list.add(new Object[] { root.toPath().relativize(p).toString() }));
        }
        return list;
    }

    private static File testsDir() {
        String dir = System.getProperty("lsp.tests.dir");
        assertNotNull("system property lsp.tests.dir must be set", dir);
        return new File(dir);
    }

    private final File script;
    private final StringBuilder out = new StringBuilder();
    private boolean launched = false;

    public GoldenTest(String name) {
        script = new File(testsDir(), name);
    }

    @Override
    protected boolean autoStart() {
        return false;
    }

    @Test
    public void golden() throws Exception {
        for (String raw : Files.readAllLines(script.toPath())) {
            String line = raw.strip();
            if (line.isEmpty() || line.startsWith("#")) continue;
            out.append("> ").append(line).append('\n');
            String[] words = line.split("\\s+", 2);
            step(words[0], words.length > 1 ? words[1] : "");
        }
        compare(out.toString());
    }

    private File goldenFile() {
        return new File(script.getPath() + ".out");
    }

    private void compare(String actual) throws IOException {
        File golden = goldenFile();
        File actualFile = new File(golden.getPath() + ".actual");
        String expected = golden.exists() ? Files.readString(golden.toPath()).replace("\r\n", "\n") : null;
        if (actual.equals(expected)) {
            Files.deleteIfExists(actualFile.toPath());
            return;
        }
        Files.writeString(actualFile.toPath(), actual);
        if (expected == null) fail("No golden " + golden + "; transcript written to " + actualFile + ":\n" + actual);
        assertEquals(script.getName() + " (transcript written to " + actualFile + ")", expected, actual);
    }

    // -----------------------------------------------------------------------
    // Steps
    // -----------------------------------------------------------------------

    private void step(String command, String rest) throws Exception {
        if (!launched && !command.equals("launch") && !command.equals("initialize")) {
            startServer();
            launched = true;
        }
        switch (command) {
            case "launch" -> {
                launch(rest.isEmpty() ? new String[0] : rest.split("\\s+"));
                launched = true;
            }
            case "initialize" -> {
                if (!launched) {
                    launch();
                    launched = true;
                }
                JsonObject resp = initialize(rest.isEmpty() ? null : rest);
                if (resp.has("error")) printError(resp.getAsJsonObject("error"));
            }
            case "open" -> {
                didOpen(uri(rest), read(rest));
                printDiagnostics(rest);
            }
            case "change" -> {
                String[] w = rest.split("\\s+");
                didChange(uri(w[0]), 2, read(w[1]));
                printDiagnostics(w[0]);
            }
            case "diagnostics" -> printDiagnostics(rest);
            case "settings" -> client.sendNotification("workspace/didChangeConfiguration",
                    "{\"settings\":" + rest + "}");
            case "message" -> {
                JsonObject m = client.nextNotification("window/showMessage", SHORT_TIMEOUT, TimeUnit.SECONDS);
                if (m == null) out.append("  (no message)\n");
                else printMessage(m.getAsJsonObject("params"));
            }
            case "log" -> {
                JsonObject m = client.nextNotification("window/logMessage", SHORT_TIMEOUT, TimeUnit.SECONDS);
                if (m == null) out.append("  (no log message)\n");
                else for (String l : m.getAsJsonObject("params").get("message").getAsString().split("\n")) {
                    out.append("  | ").append(l).append('\n');
                }
            }
            case "run" -> {
                String[] w = rest.split("\\s+", 2);
                String args = w.length > 1 ? ",\"args\":" + w[1] : "";
                int id = client.sendRequest("workspace/executeCommand",
                        "{\"command\":\"jsmtlib.runSolver\",\"arguments\":[{\"uri\":\"" + uri(w[0]) + "\"" + args + "}]}");
                JsonObject resp = client.responseTo(id, RUN_TIMEOUT, TimeUnit.SECONDS);
                assertNotNull("no response to run; stderr:\n" + stderr(), resp);
                printRun(resp);
            }
            case "lenses" -> {
                int id = client.sendRequest("textDocument/codeLens", "{\"textDocument\":{\"uri\":\"" + uri(rest) + "\"}}");
                JsonObject resp = client.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS);
                assertNotNull(resp);
                for (JsonElement e : resp.getAsJsonArray("result")) {
                    JsonObject lens = e.getAsJsonObject();
                    out.append("  ").append(range(lens.getAsJsonObject("range"))).append(' ')
                       .append(lens.getAsJsonObject("command").get("title").getAsString()).append('\n');
                }
            }
            case "request" -> {
                String[] w = rest.split("\\s+", 2);
                int id = client.sendRequest(w[0], w.length > 1 ? w[1] : null);
                printResponse(client.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS));
            }
            default -> fail(script + ": unknown step " + command);
        }
    }

    private String read(String file) throws IOException {
        return Files.readString(new File(script.getParentFile(), file).toPath());
    }

    private String uri(String file) {
        return "file:///lsp-tests/" + file;
    }

    // -----------------------------------------------------------------------
    // Rendering (lines and columns 1-based)
    // -----------------------------------------------------------------------

    private void printDiagnostics(String file) throws Exception {
        JsonObject n = nextDiagsForUri(uri(file), PARSE_TIMEOUT);
        if (n == null) {
            out.append("  (no diagnostics published)\n");
            return;
        }
        JsonArray diags = diagsFrom(n);
        if (diags.isEmpty()) out.append("  (no diagnostics)\n");
        for (JsonElement e : diags) {
            JsonObject d = e.getAsJsonObject();
            int severity = d.has("severity") ? d.get("severity").getAsInt() : 0;
            out.append("  ").append(range(d.getAsJsonObject("range"))).append(' ')
               .append(severity == 1 ? "error" : severity == 2 ? "warning" : "severity " + severity).append(' ')
               .append(d.get("source").getAsString()).append(": ")
               .append(d.get("message").getAsString()).append('\n');
        }
    }

    private void printMessage(JsonObject params) {
        int type = params.get("type").getAsInt();
        String[] names = { "?", "error", "warning", "info", "log" };
        out.append("  ").append(type < names.length ? names[type] : "type " + type).append(": ")
           .append(params.get("message").getAsString()).append('\n');
    }

    private void printRun(JsonObject resp) {
        if (resp.has("error")) {
            printError(resp.getAsJsonObject("error"));
            return;
        }
        JsonObject r = resp.getAsJsonObject("result");
        out.append("  solver ").append(r.get("solver").getAsString())
           .append(", exit ").append(r.get("exitCode").getAsInt())
           .append(", status ").append(r.get("status").isJsonNull() ? "none" : r.get("status").getAsString())
           .append(r.get("cancelled").getAsBoolean() ? ", cancelled" : "").append('\n');
        for (JsonElement e : r.getAsJsonArray("transcript")) {
            JsonObject t = e.getAsJsonObject();
            int line = t.get("line").getAsInt();
            out.append("  ").append(line < 0 ? "-" : Integer.toString(line + 1)).append(' ')
               .append(t.get("kind").getAsString()).append(' ').append(t.get("text").getAsString()).append('\n');
        }
    }

    private void printResponse(JsonObject resp) {
        if (resp == null) out.append("  (no response)\n");
        else if (resp.has("error")) printError(resp.getAsJsonObject("error"));
        else out.append("  ").append(resp.get("result")).append('\n');
    }

    private void printError(JsonObject error) {
        out.append("  error ").append(error.get("code").getAsInt()).append(": ")
           .append(error.get("message").getAsString()).append('\n');
    }

    private static String range(JsonObject r) {
        return pos(r.getAsJsonObject("start")) + "-" + pos(r.getAsJsonObject("end"));
    }

    private static String pos(JsonObject p) {
        return (p.get("line").getAsInt() + 1) + ":" + (p.get("character").getAsInt() + 1);
    }
}
