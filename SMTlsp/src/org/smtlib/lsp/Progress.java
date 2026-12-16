package org.smtlib.lsp;

import org.smtlib.Utils;

import org.eclipse.lsp4j.ProgressParams;
import org.eclipse.lsp4j.WorkDoneProgressBegin;
import org.eclipse.lsp4j.WorkDoneProgressCreateParams;
import org.eclipse.lsp4j.WorkDoneProgressEnd;
import org.eclipse.lsp4j.WorkDoneProgressNotification;
import org.eclipse.lsp4j.WorkDoneProgressReport;
import org.eclipse.lsp4j.jsonrpc.messages.Either;
import org.eclipse.lsp4j.services.LanguageClient;

import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;

/**
 * Work-done progress for a solver run or a batch of runs, reported with a token the client gave in its
 * request or one the server creates (if the client supports that). Without a token every method does
 * nothing. The progress is cancellable; the caller maps the token to what cancelling stops.
 */
final class Progress {

    private static final AtomicInteger counter = new AtomicInteger();

    private final LanguageClient client;
    private final Either<String, Integer> token;

    private Progress(LanguageClient client, Either<String, Integer> token) {
        this.client = client;
        this.token = token;
    }

    /** No progress: every method does nothing */
    static Progress none() {
        return new Progress(null, null);
    }

    /**
     * Progress with the client's token, or else, if the client supports it, a token created now (this
     * waits for the client's answer, so it must not run on the thread that reads messages); else none
     */
    static Progress create(LanguageClient client, Either<String, Integer> clientToken, boolean createSupported) {
        if (client == null) return new Progress(null, null);
        if (clientToken != null) return new Progress(client, clientToken);
        if (!createSupported) return new Progress(null, null);
        Either<String, Integer> token = Either.forLeft("jsmtlib-" + counter.incrementAndGet());
        try {
            client.createProgress(new WorkDoneProgressCreateParams(token)).get(10, TimeUnit.SECONDS);
            return new Progress(client, token);
        } catch (Exception e) {
            Utils.jacocoNeverExecuted();   // a client that declares window/workDoneProgress/create answers it
            ServerLog.serverLog("window/workDoneProgress/create failed: " + e);
            return new Progress(null, null);
        }
    }

    /** The token as a string, for looking it up when the client cancels; null if there is none */
    String key() {
        return token == null ? null : token.isLeft() ? token.getLeft() : token.getRight().toString();
    }

    static String key(Either<String, Integer> token) {
        return token.isLeft() ? token.getLeft() : token.getRight().toString();
    }

    void begin(String title, String message, Integer percentage) {
        WorkDoneProgressBegin b = new WorkDoneProgressBegin();
        b.setTitle(title);
        b.setCancellable(true);
        b.setMessage(message);
        b.setPercentage(percentage);
        send(b);
    }

    void report(String message, Integer percentage) {
        WorkDoneProgressReport r = new WorkDoneProgressReport();
        r.setMessage(message);
        r.setPercentage(percentage);
        send(r);
    }

    void end(String message) {
        WorkDoneProgressEnd e = new WorkDoneProgressEnd();
        e.setMessage(message);
        send(e);
    }

    private void send(WorkDoneProgressNotification n) {
        if (token != null) client.notifyProgress(new ProgressParams(token, Either.forLeft(n)));
    }

    /** "k of n <what>", or null if n is 0 */
    static String count(int k, int n, String what) {
        return n == 0 ? null : k + " of " + n + " " + what;
    }

    /** k as a percentage of n, or null if n is 0 */
    static Integer percent(int k, int n) {
        return n == 0 ? null : k * 100 / n;
    }
}
