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
    /** The client capabilities the next initialize declares */
    private String capabilities = "{}";
    /** What the client answers workspace/configuration with: the jsmtlib section */
    private volatile String configuration = "null";
    /** The server-to-client requests received and not yet printed, as "method params" */
    private final java.util.List<String> requestsSeen = new java.util.concurrent.CopyOnWriteArrayList<>();
    private Thread responder;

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
        // paths of the files beside the script differ from machine to machine
        String dir = script.getParentFile().toPath().toUri().toString();
        compare(out.toString().replace(dir, "<dir>/").replace(script.getParentFile().getPath(), "<dir>"));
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

    /** Launches the server and starts answering its requests */
    private void launchServer(String... args) throws Exception {
        launch(args);
        launched = true;
        responder = new Thread(this::respond, "golden-responder");
        responder.setDaemon(true);
        responder.start();
    }

    /** Answers each server-to-client request (workspace/configuration with 'configuration', others with
     *  null) and records it */
    private void respond() {
        try {
            while (true) {
                JsonObject req = client.nextRequest(1, TimeUnit.HOURS);
                if (req == null) continue;
                String method = req.get("method").getAsString();
                requestsSeen.add(method + (req.has("params") ? " " + req.get("params") : ""));
                if (method.equals("workspace/configuration")) {
                    int n = req.getAsJsonObject("params").getAsJsonArray("items").size();
                    StringBuilder answer = new StringBuilder("[");
                    for (int i = 0; i < n; i++) answer.append(i > 0 ? "," : "").append(configuration);
                    client.respond(req.get("id"), answer.append("]").toString());
                } else {
                    client.respond(req.get("id"), "null");
                }
            }
        } catch (InterruptedException | IOException e) {
            // the test is over
        }
    }

    @Override
    protected void stopServer() throws Exception {
        if (responder != null) responder.interrupt();
        super.stopServer();
    }

    private void step(String command, String rest) throws Exception {
        if (command.equals("requires")) {
            String dir = System.getenv("SMT_SOLVER_DIR");
            org.junit.Assume.assumeTrue(rest + " is not present",
                    dir != null && (new File(dir, rest).exists() || new File(dir, rest + ".exe").exists()));
            return;
        }
        if (!launched && !command.equals("launch") && !command.equals("initialize")
                && !command.equals("capabilities") && !command.equals("configuration")) {
            launchServer();
            initialize(null, capabilities);
        }
        switch (command) {
            case "launch" -> launchServer(rest.isEmpty() ? new String[0]
                    : rest.replace("<dir>", script.getParentFile().getPath()).split("\\s+"));
            case "changedOnDisk" -> {
                // the client's file watcher reports that the real file f changed on disk
                String[] w = rest.split("\\s+");
                client.sendNotification("workspace/didChangeWatchedFiles",
                        "{\"changes\":[{\"uri\":\"" + realUri(w[0]) + "\",\"type\":2}]}");
                if (w[0].endsWith(".smt2")) printDiagnostics(w[0]);
            }
            case "capabilities" -> capabilities = rest;
            case "configuration" -> configuration = rest;
            case "initialize" -> {
                if (!launched) launchServer();
                JsonObject resp = initialize(rest.isEmpty() ? null : rest, capabilities);
                if (resp.has("error")) printError(resp.getAsJsonObject("error"));
            }
            case "requests" -> {
                // the requests so far: wait until none has arrived for a moment
                int seen = -1;
                while (seen != requestsSeen.size()) {
                    seen = requestsSeen.size();
                    Thread.sleep(300);
                }
                if (requestsSeen.isEmpty()) out.append("  (no requests)\n");
                for (String r : requestsSeen) out.append("  ").append(r).append('\n');
                requestsSeen.clear();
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
            case "edit" -> {
                // as change, without waiting for the recheck
                String[] w = rest.split("\\s+");
                didChange(uri(w[0]), 2, read(w[1]));
            }
            case "diagnostics" -> printDiagnostics(rest);
            case "close" -> {
                didClose(uri(rest));
                printDiagnostics(rest);
            }
            case "hover" -> {
                String[] w = rest.split("\\s+");
                int id = client.sendRequest("textDocument/hover", "{\"textDocument\":{\"uri\":\"" + uri(w[0])
                        + "\"},\"position\":{\"line\":" + (Integer.parseInt(w[1]) - 1) + ",\"character\":"
                        + (Integer.parseInt(w[2]) - 1) + "}}");
                JsonObject resp = client.responseTo(id, RUN_TIMEOUT, TimeUnit.SECONDS);
                assertNotNull("no response to hover; stderr:\n" + stderr(), resp);
                if (resp.get("result").isJsonNull()) out.append("  (no hover)\n");
                else for (String l : resp.getAsJsonObject("result").getAsJsonObject("contents").get("value")
                        .getAsString().split("\n")) {
                    out.append("  | ").append(l).append('\n');
                }
            }
            case "query" -> {
                String[] w = rest.split("\\s+", 2);
                JsonObject arg = new JsonObject();
                arg.addProperty("uri", uri(w[0]));
                arg.addProperty("command", w[1]);
                int id = client.sendRequest("workspace/executeCommand",
                        "{\"command\":\"jsmtlib.query\",\"arguments\":[" + arg + "]}");
                JsonObject resp = client.responseTo(id, RUN_TIMEOUT, TimeUnit.SECONDS);
                assertNotNull("no response to query; stderr:\n" + stderr(), resp);
                printRun(resp);
            }
            case "definition", "typeDefinition", "references", "highlight", "prepareRename", "rename" -> {
                String[] w = rest.split("\\s+", 4);   // a new name may contain spaces (|a b|)
                String method = switch (command) {
                    case "highlight" -> "documentHighlight";
                    default -> command;
                };
                String params = "{\"textDocument\":{\"uri\":\"" + uri(w[0]) + "\"},\"position\":{\"line\":"
                        + (Integer.parseInt(w[1]) - 1) + ",\"character\":" + (Integer.parseInt(w[2]) - 1) + "}"
                        + (command.equals("references") ? ",\"context\":{\"includeDeclaration\":true}" : "")
                        + (command.equals("rename") ? ",\"newName\":\"" + w[3] + "\"" : "") + "}";
                int id = client.sendRequest("textDocument/" + method, params);
                JsonObject resp = client.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS);
                assertNotNull("no response to " + method + "; stderr:\n" + stderr(), resp);
                if (resp.has("error")) {
                    printError(resp.getAsJsonObject("error"));
                } else if (resp.get("result").isJsonNull()) {
                    out.append("  (none)\n");
                } else if (command.equals("rename")) {
                    for (var edits : resp.getAsJsonObject("result").getAsJsonObject("changes").entrySet()) {
                        for (JsonElement e : edits.getValue().getAsJsonArray()) {
                            JsonObject te = e.getAsJsonObject();
                            out.append("  ").append(range(te.getAsJsonObject("range"))).append(" -> ")
                               .append(te.get("newText").getAsString()).append('\n');
                        }
                    }
                } else if (command.equals("prepareRename")) {
                    JsonObject r = resp.getAsJsonObject("result");
                    out.append("  ").append(range(r.getAsJsonObject("range"))).append(' ')
                       .append(r.get("placeholder").getAsString()).append('\n');
                } else {
                    JsonArray a = resp.get("result").getAsJsonArray();
                    if (a.isEmpty()) out.append("  (none)\n");
                    for (JsonElement e : a) {
                        out.append("  ").append(range(e.getAsJsonObject().getAsJsonObject("range"))).append('\n');
                    }
                }
            }
            case "folding" -> {
                JsonObject resp = docRequest("textDocument/foldingRange", rest, "");
                for (JsonElement e : resp.getAsJsonArray("result")) {
                    JsonObject f = e.getAsJsonObject();
                    out.append("  lines ").append(f.get("startLine").getAsInt() + 1).append('-')
                       .append(f.get("endLine").getAsInt() + 1)
                       .append(f.has("kind") ? " " + f.get("kind").getAsString() : "").append('\n');
                }
            }
            case "selection" -> {
                String[] w = rest.split("\\s+");
                JsonObject resp = docRequest("textDocument/selectionRange", w[0], ",\"positions\":[{\"line\":"
                        + (Integer.parseInt(w[1]) - 1) + ",\"character\":" + (Integer.parseInt(w[2]) - 1) + "}]");
                JsonObject sel = resp.getAsJsonArray("result").get(0).getAsJsonObject();
                while (sel != null) {
                    out.append("  ").append(range(sel.getAsJsonObject("range"))).append('\n');
                    sel = sel.has("parent") ? sel.getAsJsonObject("parent") : null;
                }
            }
            case "symbols" -> {
                JsonObject resp = docRequest("textDocument/documentSymbol", rest, "");
                printSymbols(resp.getAsJsonArray("result"), "  ");
            }
            case "format" -> {
                JsonObject resp = docRequest("textDocument/formatting", rest,
                        ",\"options\":{\"tabSize\":2,\"insertSpaces\":true}");
                printEdits(resp);
            }
            case "rangeFormat" -> {
                String[] w = rest.split("\\s+");
                JsonObject resp = docRequest("textDocument/rangeFormatting", w[0], ",\"range\":{\"start\":{\"line\":"
                        + (Integer.parseInt(w[1]) - 1) + ",\"character\":" + (Integer.parseInt(w[2]) - 1)
                        + "},\"end\":{\"line\":" + (Integer.parseInt(w[3]) - 1) + ",\"character\":"
                        + (Integer.parseInt(w[4]) - 1) + "}},\"options\":{\"tabSize\":2,\"insertSpaces\":true}");
                printEdits(resp);
            }
            case "complete" -> {
                String[] w = rest.split("\\s+");
                JsonObject resp = docRequest("textDocument/completion", w[0], ",\"position\":{\"line\":"
                        + (Integer.parseInt(w[1]) - 1) + ",\"character\":" + (Integer.parseInt(w[2]) - 1) + "}");
                JsonElement result = resp.get("result");
                JsonArray items = result.isJsonArray() ? result.getAsJsonArray() : result.getAsJsonObject().getAsJsonArray("items");
                List<String> labels = new ArrayList<>();
                for (JsonElement e : items) labels.add(e.getAsJsonObject().get("label").getAsString());
                out.append("  ").append(labels.isEmpty() ? "(none)" : String.join(" ", labels)).append('\n');
            }
            case "resolve" -> {
                String[] w = rest.split("\\s+");
                JsonObject resp = docRequest("textDocument/completion", w[0], ",\"position\":{\"line\":"
                        + (Integer.parseInt(w[1]) - 1) + ",\"character\":" + (Integer.parseInt(w[2]) - 1) + "}");
                JsonElement result = resp.get("result");
                JsonArray items = result.isJsonArray() ? result.getAsJsonArray() : result.getAsJsonObject().getAsJsonArray("items");
                JsonObject item = null;
                for (JsonElement e : items) {
                    if (e.getAsJsonObject().get("label").getAsString().equals(w[3])) item = e.getAsJsonObject();
                }
                if (item == null) {
                    out.append("  (no item ").append(w[3]).append(")\n");
                    break;
                }
                int id = client.sendRequest("completionItem/resolve", item.toString());
                JsonObject r = client.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS);
                assertNotNull("no response to completionItem/resolve; stderr:\n" + stderr(), r);
                if (r.has("error")) {
                    printError(r.getAsJsonObject("error"));
                    break;
                }
                JsonObject res = r.getAsJsonObject("result");
                if (res.has("detail")) out.append("  detail: ").append(res.get("detail").getAsString()).append('\n');
                if (!res.has("documentation")) out.append("  (no documentation)\n");
                else {
                    JsonElement d = res.get("documentation");
                    String text = d.isJsonPrimitive() ? d.getAsString() : d.getAsJsonObject().get("value").getAsString();
                    for (String line : text.split("\n", -1)) out.append("  | ").append(line).append('\n');
                }
            }
            case "signature" -> {
                String[] w = rest.split("\\s+");
                JsonObject resp = docRequest("textDocument/signatureHelp", w[0], ",\"position\":{\"line\":"
                        + (Integer.parseInt(w[1]) - 1) + ",\"character\":" + (Integer.parseInt(w[2]) - 1) + "}");
                if (resp.get("result").isJsonNull()) {
                    out.append("  (none)\n");
                } else {
                    JsonObject h = resp.getAsJsonObject("result");
                    int active = h.has("activeSignature") ? h.get("activeSignature").getAsInt() : 0;
                    int param = h.has("activeParameter") ? h.get("activeParameter").getAsInt() : 0;
                    JsonArray sigs = h.getAsJsonArray("signatures");
                    for (int i = 0; i < sigs.size(); i++) {
                        out.append(i == active ? "  * " : "    ").append(sigs.get(i).getAsJsonObject().get("label").getAsString())
                           .append(i == active ? "  [argument " + (param + 1) + "]" : "").append('\n');
                    }
                }
            }
            case "tokens" -> {
                // the server's legend (SemanticTokensProvider)
                String[] types = { "keyword", "function", "variable", "parameter", "number", "string", "comment", "property", "type" };
                String[] mods = { "declaration", "readonly", "defaultLibrary" };
                JsonObject resp = docRequest("textDocument/semanticTokens/full", rest, "");
                JsonArray data = resp.getAsJsonObject("result").getAsJsonArray("data");
                String[] lines = read(rest).split("\r\n|\r|\n", -1);
                int line = 0;
                int ch = 0;
                for (int i = 0; i + 4 < data.size(); i += 5) {
                    int dl = data.get(i).getAsInt();
                    line += dl;
                    ch = dl == 0 ? ch + data.get(i + 1).getAsInt() : data.get(i + 1).getAsInt();
                    int len = data.get(i + 2).getAsInt();
                    StringBuilder m = new StringBuilder();
                    for (int b = 0; b < mods.length; b++) {
                        if ((data.get(i + 4).getAsInt() & (1 << b)) != 0) m.append(' ').append(mods[b]);
                    }
                    out.append("  ").append(line + 1).append(':').append(ch + 1).append(' ')
                       .append(types[data.get(i + 3).getAsInt()]).append(m).append("  ")
                       .append(lines[line], ch, ch + len).append('\n');
                }
            }
            case "pull" -> {
                JsonObject resp = docRequest("textDocument/diagnostic", rest, "");
                JsonObject r = resp.getAsJsonObject("result");
                out.append("  report ").append(r.get("kind").getAsString()).append('\n');
                JsonArray items = r.getAsJsonArray("items");
                if (items.isEmpty()) out.append("  (no diagnostics)\n");
                for (JsonElement e : items) {
                    JsonObject d = e.getAsJsonObject();
                    out.append("  ").append(range(d.getAsJsonObject("range"))).append(' ')
                       .append(d.get("source").getAsString()).append(": ").append(d.get("message").getAsString()).append('\n');
                }
            }
            case "runTo" -> {
                String[] w = rest.split("\\s+");
                int id = client.sendRequest("workspace/executeCommand",
                        "{\"command\":\"jsmtlib.runSolver\",\"arguments\":[{\"uri\":\"" + uri(w[0])
                        + "\",\"through\":" + (Integer.parseInt(w[1]) - 1) + "}]}");
                JsonObject resp = client.responseTo(id, RUN_TIMEOUT, TimeUnit.SECONDS);
                assertNotNull("no response to run; stderr:\n" + stderr(), resp);
                printRun(resp);
            }
            case "openAs" -> {
                String[] w = rest.split("\\s+");
                didOpen(realUri(w[0]), read(w[1]));
                printDiagnostics(w[0]);
            }
            case "progress" -> {
                // the progress notifications so far: wait until none has arrived for a moment
                JsonObject p;
                while ((p = client.nextNotification("$/progress", 500, TimeUnit.MILLISECONDS)) != null) {
                    JsonObject v = p.getAsJsonObject("params").getAsJsonObject("value");
                    out.append("  ").append(v.get("kind").getAsString());
                    for (String f : new String[] { "title", "message", "percentage", "cancellable" }) {
                        if (v.has(f)) out.append(' ').append(f).append('=').append(v.get(f).getAsString());
                    }
                    out.append('\n');
                }
            }
            case "batch", "batchUris" -> {
                String[] w = rest.split("\\s+", command.equals("batch") ? 2 : 0);
                JsonObject arg = new JsonObject();
                if (command.equals("batch")) {
                    arg.addProperty("folder", realUri(w[0]));
                    if (w.length > 1) {
                        for (var e : com.google.gson.JsonParser.parseString(w[1]).getAsJsonObject().entrySet()) {
                            arg.add(e.getKey(), e.getValue());
                        }
                    }
                } else {
                    JsonArray uris = new JsonArray();
                    for (String f : w) uris.add(realUri(f));
                    arg.add("uris", uris);
                }
                int id = client.sendRequest("workspace/executeCommand",
                        "{\"command\":\"jsmtlib.runSolverBatch\",\"arguments\":[" + arg + "]}");
                JsonObject resp = client.responseTo(id, RUN_TIMEOUT, TimeUnit.SECONDS);
                assertNotNull("no response to batch; stderr:\n" + stderr(), resp);
                printBatch(resp);
            }
            case "settings" -> client.sendNotification("workspace/didChangeConfiguration",
                    "{\"settings\":" + rest + "}");
            case "messages" -> {
                // all the messages so far: until none arrives for a moment
                JsonObject m;
                while ((m = client.nextNotification("window/showMessage", 500, TimeUnit.MILLISECONDS)) != null) {
                    printMessage(m.getAsJsonObject("params"));
                }
            }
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
                    JsonObject cmd = lens.getAsJsonObject("command");
                    out.append("  ").append(range(lens.getAsJsonObject("range"))).append(' ')
                       .append(cmd.get("title").getAsString());
                    // the arguments other than the URI, e.g. the line of "Run to here"
                    if (cmd.has("arguments")) {
                        for (var a : cmd.getAsJsonArray("arguments").get(0).getAsJsonObject().entrySet()) {
                            if (!a.getKey().equals("uri")) out.append(" [").append(a.getKey()).append('=').append(a.getValue()).append(']');
                        }
                    }
                    out.append('\n');
                }
            }
            case "command", "compare" -> {
                // command <name> <f> [<json>]; compare <f> <json>: jsmtlib.compareSolvers
                String[] w = rest.split("\\s+", command.equals("command") ? 3 : 2);
                String name = command.equals("command") ? w[0] : "jsmtlib.compareSolvers";
                int k = command.equals("command") ? 1 : 0;
                JsonObject arg = w.length > k + 1
                        ? com.google.gson.JsonParser.parseString(w[k + 1]).getAsJsonObject() : new JsonObject();
                arg.addProperty("uri", uri(w[k]));
                int id = client.sendRequest("workspace/executeCommand",
                        "{\"command\":\"" + name + "\",\"arguments\":[" + arg + "]}");
                JsonObject resp = client.responseTo(id, RUN_TIMEOUT, TimeUnit.SECONDS);
                assertNotNull("no response to " + name + "; stderr:\n" + stderr(), resp);
                if (command.equals("command")) printResponse(resp);
                else printCompare(resp);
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

    /** Sends a request about document f with the given extra parameters (",..." or ""); returns the response */
    private JsonObject docRequest(String method, String f, String extra) throws Exception {
        int id = client.sendRequest(method, "{\"textDocument\":{\"uri\":\"" + uri(f) + "\"}" + extra + "}");
        JsonObject resp = client.responseTo(id, SHORT_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull("no response to " + method + "; stderr:\n" + stderr(), resp);
        assertFalse(resp.toString(), resp.has("error"));
        return resp;
    }

    private void printSymbols(JsonArray symbols, String indent) {
        for (JsonElement e : symbols) {
            JsonObject sym = e.getAsJsonObject();
            out.append(indent).append(sym.get("name").getAsString()).append(" (kind ").append(sym.get("kind").getAsInt())
               .append(") ").append(range(sym.getAsJsonObject("range"))).append('\n');
            if (sym.has("children")) printSymbols(sym.getAsJsonArray("children"), indent + "  ");
        }
    }

    /** The real URI of a file or folder beside the script (as the server writes file URIs) */
    private String realUri(String file) {
        return new File(script.getParentFile(), file).toPath().toUri().toString();
    }

    /** A batch result: per document its file name and outcome (not its time) */
    private void printBatch(JsonObject resp) {
        if (resp.has("error")) {
            printError(resp.getAsJsonObject("error"));
            return;
        }
        JsonObject r = resp.getAsJsonObject("result");
        out.append("  documents ").append(r.get("documents").getAsInt())
           .append(r.get("cancelled").getAsBoolean() ? ", cancelled" : "").append('\n');
        for (JsonElement e : r.getAsJsonArray("results")) {
            JsonObject d = e.getAsJsonObject();
            String u = d.get("uri").getAsString();
            out.append("  ").append(u.substring(u.lastIndexOf('/') + 1));
            for (var f : d.entrySet()) {
                if (f.getKey().equals("uri") || f.getKey().equals("milliseconds")) continue;
                out.append(' ').append(f.getKey()).append('=')
                   .append(f.getValue().isJsonNull() ? "null" : f.getValue().getAsString());
            }
            out.append('\n');
        }
    }

    /** A comparison: per solver its outcome, with its answers by 1-based line and its number of errors (not
     *  its time, nor the errors' text, which names paths) */
    private void printCompare(JsonObject resp) {
        if (resp.has("error")) {
            printError(resp.getAsJsonObject("error"));
            return;
        }
        JsonObject r = resp.getAsJsonObject("result");
        if (r.get("cancelled").getAsBoolean()) out.append("  cancelled\n");
        for (JsonElement e : r.getAsJsonArray("results")) {
            JsonObject d = e.getAsJsonObject();
            out.append("  ").append(d.get("solver").getAsString());
            for (var f : d.entrySet()) {
                switch (f.getKey()) {
                    case "solver", "milliseconds" -> { }
                    case "answers" -> {
                        out.append(" answers=");
                        String sep = "";
                        for (JsonElement a : f.getValue().getAsJsonArray()) {
                            JsonObject ao = a.getAsJsonObject();
                            out.append(sep).append(ao.get("line").getAsInt() + 1).append(':')
                               .append(ao.get("answer").getAsString());
                            sep = ",";
                        }
                    }
                    case "errors" -> out.append(" errors=").append(f.getValue().getAsJsonArray().size());
                    default -> out.append(' ').append(f.getKey()).append('=')
                            .append(f.getValue().isJsonNull() ? "null" : f.getValue().getAsString());
                }
            }
            out.append('\n');
        }
    }

    // -----------------------------------------------------------------------
    // Rendering (lines and columns 1-based)
    // -----------------------------------------------------------------------

    private void printDiagnostics(String file) throws Exception {
        JsonObject n = nextDiagsFor("/" + file, PARSE_TIMEOUT);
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
           .append(", status ").append(!r.has("status") || r.get("status").isJsonNull() ? "none" : r.get("status").getAsString())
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

    /** Prints a formatting response's edits: range, then the new text */
    private void printEdits(JsonObject resp) {
        JsonArray edits = resp.getAsJsonArray("result");
        if (edits.isEmpty()) out.append("  (no edits)\n");
        for (JsonElement e : edits) {
            JsonObject te = e.getAsJsonObject();
            out.append("  edit ").append(range(te.getAsJsonObject("range"))).append(":\n");
            for (String l : te.get("newText").getAsString().split("\n", -1)) out.append("  | ").append(l).append('\n');
        }
    }

    private static String range(JsonObject r) {
        return pos(r.getAsJsonObject("start")) + "-" + pos(r.getAsJsonObject("end"));
    }

    private static String pos(JsonObject p) {
        return (p.get("line").getAsInt() + 1) + ":" + (p.get("character").getAsInt() + 1);
    }
}
