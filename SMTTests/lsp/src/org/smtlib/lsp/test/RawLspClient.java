package org.smtlib.lsp.test;

import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import com.google.gson.JsonParser;

import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.util.List;
import java.util.concurrent.BlockingQueue;
import java.util.concurrent.CopyOnWriteArrayList;
import java.util.concurrent.LinkedBlockingQueue;
import java.util.concurrent.TimeUnit;

/**
 * Minimal JSON-RPC client for over-the-wire LSP testing.
 *
 * Writes and reads raw Content-Length-framed JSON, without LSP4J's client-side serialization. Incoming
 * messages are sorted into three queues: notifications (method, no id), responses (id, no method) and
 * server-to-client requests (both). Anything on the stream that is not a well-formed message is recorded
 * as a protocol violation (see {@link #violations()}): stray output on the server's stdout shows up there.
 */
public class RawLspClient {

    private final OutputStream out;
    private final InputStream  in;
    private int nextId = 1;

    private final BlockingQueue<JsonObject> notifications = new LinkedBlockingQueue<>();
    private final BlockingQueue<JsonObject> responses     = new LinkedBlockingQueue<>();
    private final BlockingQueue<JsonObject> requests      = new LinkedBlockingQueue<>();
    private final List<String> violations = new CopyOnWriteArrayList<>();

    private volatile boolean running = true;

    public RawLspClient(OutputStream serverInput, InputStream serverOutput) {
        this.out = serverInput;
        this.in  = serverOutput;

        Thread reader = new Thread(() -> {
            while (running) {
                try {
                    String raw = readMessage();
                    if (raw == null) break;
                    JsonObject msg;
                    try {
                        msg = JsonParser.parseString(raw).getAsJsonObject();
                    } catch (RuntimeException e) {
                        violations.add("not a JSON object: " + raw);
                        continue;
                    }
                    boolean hasId = msg.has("id");
                    boolean hasMethod = msg.has("method");
                    if (hasMethod && !hasId) notifications.offer(msg);
                    else if (hasId && !hasMethod) responses.offer(msg);
                    else if (hasId) requests.offer(msg);
                    else violations.add("neither request, response nor notification: " + raw);
                } catch (IOException e) {
                    break;
                }
            }
        }, "RawLspClient-reader");
        reader.setDaemon(true);
        reader.start();
    }

    /** Sends a request with a new id and returns the id */
    public int sendRequest(String method, String params) throws IOException {
        int id = nextId++;
        String body = params == null
                ? "{\"jsonrpc\":\"2.0\",\"id\":" + id + ",\"method\":\"" + method + "\"}"
                : "{\"jsonrpc\":\"2.0\",\"id\":" + id + ",\"method\":\"" + method + "\",\"params\":" + params + "}";
        writeMessage(body);
        return id;
    }

    /** Sends a notification */
    public void sendNotification(String method, String params) throws IOException {
        String body = params == null
                ? "{\"jsonrpc\":\"2.0\",\"method\":\"" + method + "\"}"
                : "{\"jsonrpc\":\"2.0\",\"method\":\"" + method + "\",\"params\":" + params + "}";
        writeMessage(body);
    }

    /** Answers a server-to-client request with the given JSON result */
    public void respond(JsonElement id, String resultJson) throws IOException {
        writeMessage("{\"jsonrpc\":\"2.0\",\"id\":" + id + ",\"result\":" + resultJson + "}");
    }

    /** The next response, in arrival order, or null on timeout */
    public JsonObject nextResponse(long timeout, TimeUnit unit) throws InterruptedException {
        return responses.poll(timeout, unit);
    }

    /** The response with the given id, discarding others, or null on timeout */
    public JsonObject responseTo(int id, long timeout, TimeUnit unit) throws InterruptedException {
        long deadline = System.nanoTime() + unit.toNanos(timeout);
        while (true) {
            long remaining = deadline - System.nanoTime();
            if (remaining <= 0) return null;
            JsonObject msg = responses.poll(remaining, TimeUnit.NANOSECONDS);
            if (msg == null) return null;
            if (msg.get("id").getAsInt() == id) return msg;
        }
    }

    /** Notifications read from the queue while waiting for another method, oldest first */
    private final java.util.LinkedList<JsonObject> deferred = new java.util.LinkedList<>();

    /** The next notification with the given method, or null on timeout; notifications with other methods
     *  stay queued, in order */
    public synchronized JsonObject nextNotification(String method, long timeout, TimeUnit unit)
            throws InterruptedException {
        for (var it = deferred.iterator(); it.hasNext();) {
            JsonObject msg = it.next();
            if (method.equals(msg.get("method").getAsString())) {
                it.remove();
                return msg;
            }
        }
        long deadline = System.nanoTime() + unit.toNanos(timeout);
        while (true) {
            long remaining = deadline - System.nanoTime();
            if (remaining <= 0) return null;
            JsonObject msg = notifications.poll(remaining, TimeUnit.NANOSECONDS);
            if (msg == null) return null;
            if (method.equals(msg.get("method").getAsString())) return msg;
            deferred.add(msg);
        }
    }

    /** The next server-to-client request, whatever its method, or null on timeout */
    public JsonObject nextRequest(long timeout, TimeUnit unit) throws InterruptedException {
        return requests.poll(timeout, unit);
    }

    /** The next server-to-client request with the given method, discarding others, or null on timeout */
    public JsonObject nextRequest(String method, long timeout, TimeUnit unit) throws InterruptedException {
        return next(requests, method, timeout, unit);
    }

    private static JsonObject next(BlockingQueue<JsonObject> queue, String method, long timeout, TimeUnit unit)
            throws InterruptedException {
        long deadline = System.nanoTime() + unit.toNanos(timeout);
        while (true) {
            long remaining = deadline - System.nanoTime();
            if (remaining <= 0) return null;
            JsonObject msg = queue.poll(remaining, TimeUnit.NANOSECONDS);
            if (msg == null) return null;
            if (method.equals(msg.get("method").getAsString())) return msg;
        }
    }

    /** Malformed input seen on the server's output stream */
    public List<String> violations() {
        return violations;
    }

    public void stop() {
        running = false;
    }

    // -----------------------------------------------------------------------
    // Content-Length framing
    // -----------------------------------------------------------------------

    private void writeMessage(String body) throws IOException {
        byte[] bytes = body.getBytes(StandardCharsets.UTF_8);
        String header = "Content-Length: " + bytes.length + "\r\n\r\n";
        synchronized (out) {
            out.write(header.getBytes(StandardCharsets.US_ASCII));
            out.write(bytes);
            out.flush();
        }
    }

    private String readMessage() throws IOException {
        int contentLength = -1;
        while (true) {
            String line = readLine();
            if (line == null) return null;    // EOF
            if (line.isEmpty()) break;         // blank line ends headers
            if (line.startsWith("Content-Length:")) {
                contentLength = Integer.parseInt(line.substring("Content-Length:".length()).trim());
            } else if (!line.startsWith("Content-Type:")) {
                violations.add("not a header line: " + line);
            }
        }
        if (contentLength < 0) {
            violations.add("message without Content-Length");
            return readMessage();
        }

        byte[] buf = new byte[contentLength];
        int read = 0;
        while (read < contentLength) {
            int n = in.read(buf, read, contentLength - read);
            if (n < 0) return null;
            read += n;
        }
        return new String(buf, StandardCharsets.UTF_8);
    }

    /** Reads a CRLF-terminated line; a bare LF also ends a line (stray println output); null on EOF */
    private String readLine() throws IOException {
        StringBuilder sb = new StringBuilder();
        while (true) {
            int b = in.read();
            if (b < 0) return sb.length() == 0 ? null : sb.toString();
            if (b == '\n') {
                int n = sb.length();
                if (n > 0 && sb.charAt(n - 1) == '\r') sb.setLength(n - 1);
                else violations.add("line not ended by CRLF: " + sb);
                return sb.toString();
            }
            sb.append((char) b);
        }
    }
}
