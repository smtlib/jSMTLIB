/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.io.BufferedReader;
import java.io.FileWriter;
import java.io.IOException;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.io.OutputStreamWriter;
import java.io.Writer;
import java.nio.charset.Charset;
import java.util.concurrent.BlockingQueue;
import java.util.concurrent.LinkedBlockingQueue;
import java.util.concurrent.TimeUnit;
import java.util.function.Function;

/** This class implements launching, writing to, and reading responses from a
 * launched process (in particular, solver processes).
 * @author David Cok
 */
public class SolverProcess {

    /** How long (ms) to wait for error-stream text to arrive before concluding a command
     * produced none, and (once some has arrived) how much longer to wait for further
     * stragglers before returning it. There is no OS-level signal tying completeness of
     * stderr to the recognized end marker on stdout, so this is a bounded best-effort wait,
     * not a guarantee; see StreamGobbler.drain() for why even the first check needs this,
     * not just the straggler wait -- it is paid on every command, including ones with no
     * error to find, not only when error text is actually flowing. Kept small rather than 0
     * because it is paid per command, not per script: see SMT/experiments/error-settle-wait/
     * for measurements showing z3/cvc5/yices2/smtinterpol write to stderr only rarely under
     * jSMTLIB's launch flags (z3 does so occasionally, for unparseable input), so a larger
     * value buys little extra safety at a real per-command cost on long scripts. */
    public long errorSettleMillis = 1;

    /** Once the solver's standard output has ended, how long (ms) to wait at most for its
     *  standard error to end too, so that what it wrote there just before exiting (typically
     *  an error) is read in full rather than lost to the stderr reader not having caught up */
    public long endDrainMillis = 2000;

    /** The start of a comment line read from stderr whose end has not yet arrived; it is
     *  judged once it has (see listen()) */
    private String unfinishedErrorComment = "";

    /** Standard-error text read along with a reply on standard output, which it did not displace: the
     *  solver's diagnostic output, kept until {@link #takeDiagnosticOutput(boolean)} */
    private final StringBuilder diagnosticOutput = new StringBuilder();

    /** Whether the last line of diagnosticOutput has not yet ended: the next standard-error text, up to
     *  its first line end, then belongs to it, not to a later command */
    private boolean diagnosticLineOpen = false;

    /** Set true by a caller for the duration of a single command whose expected response
     * text may contain literal, non-SMT-LIB unbalanced parentheses (e.g. some z3
     * :reason-unknown text), so the end-marker recognizer does not wait forever for
     * parentheses to balance. */
    public boolean badFormat = false;

    /** Set before start() by an adapter whose solver writes only diagnostics to stderr, to discard them */
    public boolean discardErrorOutput = false;

    /** The platform line separator. */
    final static protected String eol = System.getProperty("line.separator");

    // Set by start() and kept by exit(): a thread blocked in listen() when another thread calls
    // exit() (e.g. through forceExit()) still reads them once it wakes (#156)
    /** Reads the process's standard output. */
    protected StreamGobbler standardOut;
    /** Reads the process's standard error. */
    protected StreamGobbler errorOut;

    /** Wraps an exception thrown because of a failure in the prover */
    public static class ProverException extends RuntimeException {
        private static final long serialVersionUID = 1L;

        /** Creates an exception with the given message. */
        public ProverException(String s) { super(s); }
        /** Creates an exception with the given message and cause. */
        public ProverException(String s, Throwable cause) { super(s, cause); }
    }

    /** Thrown when a command gets literally no response from the solver -- either because
     *  the process was already confirmed dead before this command was even written (the
     *  pre-write liveness check in send()), or because its output stream closed while
     *  listening without ever producing anything on either stream (the forced-EOF check in
     *  listen()). Both cases mean the same thing to a caller -- "nothing came back" -- so
     *  they're unified under one exception type rather than requiring two separate checks;
     *  it still IS-A IOException, so an unaware catch (IOException e) (e.g. every command
     *  but exit in AbstractSolver#sendCommand, and every direct sendAndListen() call in the
     *  legacy Solver_z3_4_3) keeps working unchanged. Only AbstractSolver#sendExitCommand()
     *  catches this specifically, to tolerate a solver that never acknowledges exit (many
     *  legitimately don't) as a benign empty response rather than an error. */
    public static class NoResponseException extends IOException {
        private static final long serialVersionUID = 1L;

        /** Creates an exception with the given message. */
        public NoResponseException(String s) { super(s); }
    }

    /** The command-line arguments that launch a new process */
    protected String[] app;

    /** The charset used to encode text sent to the process and decode text read back from it */
    protected Charset charset;

    /** The text that marks the end of the text returned from the process */
    protected String endMarker;

    /** The Java process object (initialized by start() )*/
    protected volatile Process process;

    /** When the process was started, and (once it has ended) how long it ran, in nanoseconds */
    private long startNanos;
    private volatile java.util.concurrent.CompletableFuture<Long> runNanos;

    /** Set once jSMTLIB itself has stopped or interrupted the process */
    private volatile boolean stoppedHere = false;

    /** The Writer object that writes to the spawned process (initialized by start() )*/
    protected volatile Writer toProcess;

    /** A place (e.g., log file), if non-null, to write all outbound communications for diagnostic purposes */
    public /*@Nullable*/Writer log;


    /** Constructs a SolverProcess object, without actually starting the process as yet.
     * @param cmd the command-line that will launch the desired process
     * @param endMarker text that marks the end of text returned from the process, e.g. the end of the
     * prompt for new input
     * @param logfile if not null, the name of a file to log communications to, for diagnostic purposes
     */
    public SolverProcess(String[] cmd, String endMarker, /*@Nullable*/String logfile) {
        this(cmd, endMarker, logfile, Charset.defaultCharset());
    }

    /** As {@link #SolverProcess(String[], String, String)}, but explicitly setting the charset
     * used to encode text sent to the process and decode text read back from it.
     * @param charset the charset to use for the process's stdin/stdout/stderr
     */
    public SolverProcess(String[] cmd, String endMarker, /*@Nullable*/String logfile, Charset charset) {
        this.endMarker = endMarker;
        this.charset = charset;
        try {
            if (logfile != null) {
                log = new FileWriter(logfile);
            }
        } catch (IOException e) {
            System.err.println("Failed to create solver log file " + logfile + ": " + e);
        }
        setCmd(cmd);
    }

    /** The charset being used to encode text sent to the process and decode text read back from it */
    public Charset getCharset() {
        return charset;
    }

    /** Enables changing the command-line; must be called prior to start() */
    public final void setCmd(String[] cmd) {
        this.app = cmd;
        try {
            if (log != null && cmd != null) {
                // TODO: Might be nicer to escape any backslashes and enclose strings in quotes, in case arguments contain spaces or special characters
                log.write(";; ");
                for (String s: cmd) { log.write(s); log.write(" "); }
                log.write(eol);
            }
        } catch (IOException e) {
            System.err.println("Failed to write to solver log file : " + e);
        }
    }

    /** The JVM shutdown hook that kills the process if the JVM exits first; null when not running. */
    protected volatile Thread shutdownThread = null;

    /** Orders a launch in start() against the shutdown hook, which sets shuttingDown, and against exit(), which
     *  sets stopped (all guarded by this lock) */
    private final Object startLock = new Object();
    private boolean shuttingDown = false;
    private boolean stopped = false;

    /** Starts the process; if the argument is true, then also listens to its output until a prompt is read.
     * @param listen true if the process prints banner/greeting text of its own before it is ready to
     * read commands (e.g. a version line, a copyright notice) that must be read and discarded before the
     * first real command is sent, lest it be mistaken for that command's response; listen() blocks until
     * the end marker is recognized, however long the banner actually takes to arrive, so this does not
     * need -- and must not be replaced by -- a fixed delay. Pass false when the process prints nothing
     * until it has consumed its first command (true of every solver currently adapted here; each launches
     * with a quiet/non-interactive flag specifically to suppress any such banner at the source).
     * @throws ProverException if this SolverProcess has already been started (each instance is single-use;
     * solver adapters construct a fresh SolverProcess per start() rather than reusing one) */
    public void start(boolean listen) throws ProverException {
        if (process != null) throw new ProverException("SolverProcess.start() called on an already-started process");
        // The hook is registered before the launch, so that no process outlives the JVM: when the JVM is
        // already exiting, registration fails and nothing is launched. startLock orders the launch against
        // the hook: either the launch comes first and the hook kills the process, or the hook comes first
        // and the launch is refused.
        Thread hook = new Thread(this::killOnShutdown, "solver-shutdown-hook");
        try {
            Runtime.getRuntime().addShutdownHook(hook);
        } catch (IllegalStateException e) {
            throw new ProverException("not started: the JVM is shutting down", e);
        }
        shutdownThread = hook;
        try {
            synchronized (startLock) {
                if (shuttingDown) throw new ProverException("not started: the JVM is shutting down");
                if (stopped) throw new ProverException("not started: stopped by exit()");
                startNanos = System.nanoTime();
                process = discardErrorOutput
                        ? new ProcessBuilder(app).redirectError(ProcessBuilder.Redirect.DISCARD).start()
                        : Runtime.getRuntime().exec(app);
            }
            // a local copy: an exit() from here on kills the process and nulls the field
            Process proc = process;
            if (proc == null) throw new NoResponseException("Solver process stopped by exit() as it started");
            runNanos = proc.onExit().thenApply(p -> System.nanoTime() - startNanos);
            // Removed once the process has ended for any reason (exit(), a crash, an external kill),
            // since the JVM's hook registry would otherwise pin this SolverProcess until the JVM exits
            proc.onExit().thenRun(() -> unregisterShutdownHook(hook));
            toProcess = new OutputStreamWriter(proc.getOutputStream(), charset);
            errorOut = new StreamGobbler(proc.getErrorStream(), null, charset);
            standardOut = new StreamGobbler(proc.getInputStream(), s->endsWith(s,endMarker), charset);
            errorOut.log = log;
            standardOut.log = log;
            errorOut.setName("stderr-gobbler");
            standardOut.setName("stdout-gobbler");
            errorOut.start();
            standardOut.start();
            if (listen) listen();
        } catch (IOException e) {
            abandonStart(hook);
            // Java 21.0.3+ changed the IOException message format for exec failures from
            // "error=N, description" to "Exec failed, error: N (description) ".
            // Normalize to the older form so test output is stable across JVM versions.
            String msg = e.getMessage().replaceAll("Exec failed, error: (\\d+) \\((.+?)\\)\\s*$", "error=$1, $2");
            throw new ProverException(msg, e);
        } catch (ProverException e) {
            abandonStart(hook);
            throw e;
        } catch (RuntimeException e) {
            abandonStart(hook);
            throw new ProverException(e.getMessage(), e);
        }
    }

    /** The shutdown hook's action: refuses any later launch and kills the process if one is running. */
    private void killOnShutdown() {
        Process p;
        synchronized (startLock) {
            shuttingDown = true;
            p = process;
        }
        if (p != null) p.destroyForcibly();
    }

    /** Undoes a start() that failed, so that it leaves nothing behind: kills the process, if it was
     * launched, and removes the shutdown hook. */
    private void abandonStart(Thread hook) {
        Process p = process;
        if (p != null) {
            p.destroyForcibly();
            process = null;
        }
        unregisterShutdownHook(hook);
    }

    boolean endsWith(StringBuilder sb, String endMarker) {
        int sblen = sb.length();
        int len = endMarker.length();
        if (sblen < len) return false;
        int i = len;
        while (i > 0 && endMarker.charAt(len-i) == sb.charAt(sblen-i)) --i;
        if (i != 0) return false;
        // In some cases, the endMarker is just an eol, but the ojutput can be a long
        // S-expression broken up with eols. SO we must recognize an end of input only
        // if the parentheses are balanced.
        // Parentheses inside a string literal (an echoed string, or error prose such as z3's
        // "Expecting sort list '(': ...") are not counted, else they could unbalance the count
        // and make this recognizer wait forever. A doubled "" (SMT-LIB's escaped quote)
        // toggles twice, so a per-character toggle suffices. An excess ')' cannot be
        // balanced by waiting, so it also ends the reply.
        int count = 0;
        boolean inString = false;
        for (i = 0; i < sblen; ++i) {
            char c = sb.charAt(i);
            if (c == '"') {
                inString = !inString;
            } else if (!inString) {
                if (c == '(') count++;
                else if (c == ')') count--;
            }
        }
        // badFormat lets a caller (e.g. get_info on :reason-unknown) declare in advance that
        // the upcoming response text may contain literal unbalanced parentheses, so we do not
        // wait forever for a balance that will never come.
        return badFormat || count <= 0;
    }

    /** Listens to the process's standard output until the designated endMarker is read,
     * combined with whatever error output has arrived. The reply is what the solver wrote on
     * standard output; the error output is returned instead only when standard output holds no
     * reply (it is empty, or it ended with an incomplete one): some solvers write errors there.
     * Error output not returned is kept as diagnostic output (see takeDiagnosticOutput).
     */
    public String listen() throws IOException {
        // blocks until the end marker is recognized, or the process dies; unless pipelined reading
        // (readOutput) has already read the end of the output, after which no more text can come
        String out = outputEnded ? "" : standardOut.take();
        boolean outWasForcedEof = outputEnded || standardOut.lastTakeWasForcedEof();
        // Comment lines alone are no response: z3 writes some after a response, and when they
        // are read on their own they belong to an earlier command (#99)
        while (!outWasForcedEof && isOnlyComments(out)) {
            if (log != null) { log.write(";OUT: "); log.write(out); log.flush(); }
            out = standardOut.take();
            outWasForcedEof = standardOut.lastTakeWasForcedEof();
        }
        if (outWasForcedEof) outputEnded = true;
        // errorOut has no end marker of its own -- there is no OS-level guarantee that error
        // text for this command has already been fully written and read by the time
        // standardOut's end marker shows up, so this is a bounded best-effort drain of
        // whatever has arrived, not a proof of completeness. Once stdout has ended, though, the
        // solver is exiting, so stderr is read to its end (bounded by endDrainMillis).
        String rawErr = outWasForcedEof ? errorOut.drainToEnd(endDrainMillis) : errorOut.drain(errorSettleMillis);
        String err = withoutComments(continueDiagnosticLine(rawErr, outWasForcedEof), outWasForcedEof);
        // A forced EOF (stdout closed before ever matching the end marker) with nothing
        // recovered from *either* stream means the solver died without producing any
        // response at all for this command. Left unhandled, that's otherwise
        // indistinguishable from a legitimate empty response (e.g. an end-marker match
        // with nothing before it, common under :print-success false) -- and this closes a
        // residual race in send()'s pre-write liveness check: process.isAlive() can still
        // read true for a command sent immediately after the solver has actually died (OS
        // process-death bookkeeping lags the pipe closing), so the write goes through, and
        // this is what used to silently swallow that command's response -- observed as one
        // cascaded post-death error (always exactly the first command after the one that
        // actually killed the solver) going completely missing from a script's output
        // under heavy system load, with no trace in either stream. When stderr *did* catch
        // something (e.g. a solver crash dump written before the process died), that text
        // still flows through the normal out-is-empty-so-use-err path below, same as it
        // always has -- this only applies when both streams came back with nothing.
        // Always thrown here, unconditionally -- see NoResponseException's javadoc for why
        // the tolerate-or-not decision belongs one layer up, not here.
        if (outWasForcedEof && out.isEmpty() && err.isEmpty()) {
            throw new NoResponseException("Solver process closed its output stream without a response");
        }
        if (log != null) {
            if (!out.isEmpty()) { log.write(";OUT: "); log.write(out); log.write(eol); log.flush(); } // input usually ends with a prompt and no line terminator
            if (!rawErr.isEmpty()) { log.write(";ERR: "); log.write(rawErr); } // input usually ends with a line terminator, we think
        }
        String reply = out.endsWith(endMarker) ? out.substring(0, out.length() - endMarker.length()) : out;
        if (err.isEmpty()) return reply;
        // Standard error answers only when standard output has no reply: it is empty (as when the
        // solver writes its errors on standard error), or it ended with an incomplete one (a solver
        // dying). An unended line there, though, may be a prompt (yices2) or the start of a line still
        // arriving, and does not answer if standard output wrote anything.
        boolean noReply = reply.trim().isEmpty() || (outWasForcedEof && !isCompleteReply(reply));
        if (noReply && (err.endsWith("\n") || out.isEmpty())) return err;
        diagnosticOutput.append(err);
        diagnosticLineOpen = !outWasForcedEof && !err.endsWith("\n");
        return reply;
    }

    /** Whether the text is one complete response (an atom, a string literal, a quoted symbol or a
     *  balanced S-expression), apart from surrounding white space */
    private static boolean isCompleteReply(String text) {
        String t = text.trim();
        return AbstractSolver.responseEnd(t + "\n", 0) == t.length();
    }

    /** The standard-error text but for its start, up to its first line end, if that finishes an unended
     *  line of diagnostic output; that start is added to the diagnostic output. If the stream has ended, an
     *  unended line is finished anyway. */
    private String continueDiagnosticLine(String err, boolean ended) {
        if (!diagnosticLineOpen) return err;
        int eol = err.indexOf('\n');
        if (eol < 0 && !ended) {
            diagnosticOutput.append(err);
            return "";
        }
        int end = eol < 0 ? err.length() : eol + 1;
        diagnosticOutput.append(err, 0, end);
        diagnosticLineOpen = false;
        return err.substring(end);
    }

    /** Adds the start of a line of standard-error text, read when pipelining, to the diagnostic output,
     *  as an unended line that the next standard-error text read finishes */
    public void openDiagnosticLine(String text) {
        diagnosticOutput.append(text);
        diagnosticLineOpen = true;
    }

    /** Returns and clears the solver's diagnostic output: standard-error text read with a reply on
     *  standard output, which answered instead (see listen()). An unended last line is kept until it
     *  ends, so that it is logged whole, unless all is true (the solver is being stopped). */
    public String takeDiagnosticOutput(boolean all) {
        int end = all || !diagnosticLineOpen ? diagnosticOutput.length() : diagnosticOutput.lastIndexOf("\n") + 1;
        String text = diagnosticOutput.substring(0, end);
        diagnosticOutput.delete(0, end);
        return text;
    }

    /** Whether the text has a comment line and nothing else but whitespace */
    static boolean isOnlyComments(String text) {
        boolean comment = false;
        for (String line: text.split("\n")) {
            String s = line.trim();
            if (s.isEmpty()) continue;
            if (s.charAt(0) != ';') return false;
            comment = true;
        }
        return comment;
    }

    /** The stderr text but for its comment lines (z3 writes some). A comment line that has not
     *  yet ended, unless the solver has stopped, is kept to be judged with the text that ends it,
     *  since it may arrive in pieces, read for different commands (#99). */
    private String withoutComments(String err, boolean ended) {
        err = unfinishedErrorComment + err;
        unfinishedErrorComment = "";
        int lastLine = err.lastIndexOf('\n') + 1;
        if (!ended && lastLine < err.length() && err.substring(lastLine).trim().startsWith(";")) {
            unfinishedErrorComment = err.substring(lastLine);
            err = err.substring(0, lastLine);
        }
        if (err.indexOf(';') < 0) return err;
        StringBuilder sb = new StringBuilder();
        for (String line: err.split("(?<=\n)")) {
            if (!line.trim().startsWith(";")) sb.append(line);
        }
        return sb.toString();
    }

    /** The text the solver wrote that has not been read as a response, on stdout and on stderr (in that order):
     *  e.g. a report it wrote just before exiting on its own, such as when its whole-run time limit ended it between
     *  commands. Meant for use after the process has exited, when both streams reach EOF and this returns promptly;
     *  it does not wait for a response to a command. */
    public String[] unreadOutput() {
        return new String[] { unread(standardOut), unread(errorOut) };
    }

    private String unread(/*@Nullable*/ StreamGobbler stream) {
        try {
            return stream == null ? "" : stream.drainToEnd(endDrainMillis);
        } catch (IOException e) {
            return ""; // nothing more to read
        }
    }

    /** Whether the process has ended on its own (not stopped or interrupted here), waiting at most waitMillis
     *  for that, after running at least the given number of seconds */
    public boolean endedAfter(double seconds, long waitMillis) {
        java.util.concurrent.CompletableFuture<Long> run = runNanos;
        if (run == null || stoppedHere) return false;
        try {
            return run.get(waitMillis, TimeUnit.MILLISECONDS) >= seconds * 1e9;
        } catch (java.util.concurrent.TimeoutException | java.util.concurrent.ExecutionException e) {
            return false;
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            return false;
        }
    }

    /** Interrupts the command the solver is running by sending it SIGINT: z3 then abandons the
     *  command (check-sat answers unknown) and goes on; most other solvers exit. Windows has no
     *  such signal, so there the process is ended. */
    public void interrupt() {
        Process p = process;
        if (p == null) return;
        stoppedHere = true;
        if (SMT.platformName().equals("windows")) {
            p.destroyForcibly();
            return;
        }
        try {
            new ProcessBuilder("kill", "-INT", Long.toString(p.pid())).start().waitFor();
        } catch (IOException | InterruptedException e) {
            // the solver is left running
        }
    }

    /** Returns true if the process is still running; this relies on exceptions
     * for control flow and may be a bit expensive.
     */
    public boolean isRunning(boolean expectStopped) {
        Process p = process;
        if (p == null) return false;
        try {
            p.exitValue();
            if (!expectStopped) {
                if (log != null) {
                    try {
                        log.write("Solver has unexpectedly terminated"); log.write(eol); log.flush();
                    } catch (IOException e) {
                        // ignore
                    }
                }
            }
            return false;
        } catch (IllegalThreadStateException e) {
            return true;
        }
    }

    /** Removes the shutdown hook registered in start(): once the process has ended, or when start() fails. */
    private void unregisterShutdownHook(Thread hook) {
        try {
            Runtime.getRuntime().removeShutdownHook(hook);
        } catch (IllegalStateException e) {
            // The JVM is exiting: the hook runs or has run, and finds nothing to kill
        }
        if (shutdownThread == hook) shutdownThread = null;
    }

    /** Aborts the process; returns immediately if already stopped. Called before or during start(), it
     *  stops the process start() launches, or keeps start() from launching one. */
    public void exit() {
        Process p;
        synchronized (startLock) {
            stopped = true;
            p = process;
        }
        if (p == null) return;
        p.destroyForcibly();
        process = null;
        toProcess = null;
        // destroyForcibly() closes the process's pipes, which drives each gobbler's read()
        // loop to EOF on its own; joining here just makes shutdown deterministic so repeated
        // start()/exit() cycles (e.g. across many tests) don't accumulate live threads.
        joinQuietly(standardOut);
        joinQuietly(errorOut);
        if (log != null) {
            try {
                log.write(";;Exiting solver");
                log.write(eol);
                log.flush();
                log.close();
            } catch (IOException e) {
                // Ignore
            }
        }
    }

    /** Whether the process was started and has since exited */
    public boolean hasExited() {
        Process p = process;
        return p != null && !p.isAlive();
    }

    /** Waits at most millis for the process to end; returns whether it has */
    public boolean waitForEnd(long millis) {
        Process p = process;
        if (p == null) return true;
        try {
            return p.waitFor(millis, java.util.concurrent.TimeUnit.MILLISECONDS);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            return !p.isAlive();
        }
    }

    private static void joinQuietly(Thread t) {
        if (t == null) return;
        try {
            t.join(500);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
        }
    }

    /** The number of line terminators sent to the process so far */
    private int linesSent = 0;

    /** The number of the solver input line that the next text sent starts on (lines counted from 1) */
    public int nextLine() {
        return linesSent + 1;
    }

    /** Whether the last complete line sent ended in a comment (see {@link #nextLineFollowsComment}) */
    private boolean afterCommentLine = false;
    /** The state of the line being sent: whether a comment has begun on it, and whether a string
     *  literal or quoted symbol is open (in which a ; begins no comment) */
    private boolean lineHasComment = false, inString = false, inBars = false;

    /** Whether the line the next text sent starts on directly follows a line that ended in a comment
     *  (z3 before 5.1.0 counts columns one higher on such a line, #196) */
    public boolean nextLineFollowsComment() {
        return afterCommentLine;
    }

    /** Counts the lines in text sent, noting which end in a comment */
    private void scanSent(String text) {
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            if (c == '\n') {
                linesSent++;
                afterCommentLine = lineHasComment;
                lineHasComment = false;
            } else if (lineHasComment) {
                // the rest of the line is comment
            } else if (inString) {
                if (c == '"') inString = false;
            } else if (inBars) {
                if (c == '|') inBars = false;
            } else if (c == '"') {
                inString = true;
            } else if (c == '|') {
                inBars = true;
            } else if (c == ';') {
                lineHasComment = true;
            }
        }
    }

    /** Sends all the given text arguments, then (if listen is true) listens for the designated end marker text */
    public /*@Nullable*/ String send(boolean listen, String ... args) throws IOException {
        // Read once: exit() on another thread may null them (#156)
        Writer to = toProcess;
        Process p = process;
        if (to == null) throw new ProverException("The solver has not been started");
        // Check liveness *before* writing, rather than relying on the write/read to fail on
        // its own. Writes to an already-exited process's pipe are not reliably synchronous
        // with the process's death: the OS may buffer several KB before a write actually
        // fails, and a subsequent listen() can then race between the process being reported
        // dead and the stderr StreamGobbler thread finishing its last read -- observed as
        // intermittent, non-deterministic gaps in cascaded post-death error output (some
        // commands got a clean deterministic error, others silently got an empty response
        // that wasn't recognized as an error at all). Failing fast here, uniformly, once
        // death is known, removes that race for every command after the first. Thrown as
        // NoResponseException, same as listen()'s forced-EOF case -- see that exception's
        // javadoc for why the tolerate-or-not decision (needed only for the exit command)
        // belongs one layer up in AbstractSolver, not here: this check applies uniformly
        // to every command, and must keep reporting an already-dead process as an error
        // for every command except exit (see tests/bugs/bug2.tst's golden, where several
        // commands after the one that actually killed the solver are each expected to
        // show up as a cascaded error, not go silently missing).
        if (p != null && !p.isAlive()) {
            throw new NoResponseException("Solver process has already exited");
        }
        // The pre-write isAlive() check above closes most of the race, but not all of it:
        // the process can still die between that check and this write/flush actually
        // reaching the pipe (isAlive()'s OS-level bookkeeping and the pipe's own closure
        // are not synchronized), producing a raw IOException (e.g. "Broken pipe") that,
        // left as-is, would reach AbstractSolver's generic catch and be reported as an
        // ordinary error -- indistinguishable from a real response -- instead of being
        // recognized as "nothing came back" the same way the pre-write check and
        // listen()'s forced-EOF check both already are. Wrapped here so all three failure
        // points funnel through the same NoResponseException, letting the one caller that
        // needs to tolerate it (AbstractSolver#sendExitCommand) do so uniformly regardless
        // of exactly which of the three actually fired for a given command. Only the
        // process pipe itself is wrapped -- a failure writing to the optional diagnostic
        // log file is a local disk problem, not a signal about the solver, and must not be
        // mischaracterized as one.
        for (String arg: args) {
            if (log != null) log.write(arg);
        }
        try {
            for (String arg: args) {
                to.write(arg);
                scanSent(arg);
            }
            to.flush();
        } catch (IOException e) {
            throw new NoResponseException("Solver process closed its input stream while writing: " + e.getMessage());
        }
        if (log != null) log.flush();
        if (listen) return listen();
        return null;
    }

    /** Stops the solver's OS process if it is still running, leaving this object as it is: later
     *  sends then fail as "Solver process has already exited", and {@link #exit()} cleans up. */
    public void stopIfRunning() {
        Process p = process;
        if (p != null && p.isAlive()) {
            stoppedHere = true;
            p.destroyForcibly();
            try {
                p.waitFor(2, java.util.concurrent.TimeUnit.SECONDS);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
            }
        }
    }

    /** Sends all the given text arguments, then listens for the designated end marker text */
    public /*@Nullable*/ String sendAndListen(String ... args) throws IOException {
        return send(true, args);
    }

    /** Sends all the given text arguments, but does not wait for a response */
    public void sendNoListen(String ... args) throws IOException {
        send(false, args);
    }

    /** Set once reading ({@link #readOutput(long)} or {@link #listen()}) has reached the end of standard output */
    private boolean outputEnded = false;

    /** Whether reading has reached the end of standard output: the process has exited or closed it */
    public boolean outputEnded() {
        return outputEnded;
    }

    /** For pipelined reading, which, unlike {@link #listen()}, does not pair the text with one
     *  command: the next text the solver wrote on standard output, waiting up to waitMillis for it
     *  (not at all if 0; until some arrives or the output ends if negative). Returns null if none
     *  arrived in that time, or if the output has ended (see {@link #outputEnded()}). */
    public /*@Nullable*/ String readOutput(long waitMillis) throws IOException {
        if (outputEnded || standardOut == null) return null;
        String out;
        try {
            out = standardOut.poll(waitMillis);
        } catch (IOException e) {
            outputEnded = true;
            throw e;
        }
        if (out == null) return null;
        if (standardOut.lastTakeWasForcedEof()) outputEnded = true;
        if (log != null && !out.isEmpty()) { log.write(";OUT: "); log.write(out); log.write(eol); log.flush(); }
        return out;
    }

    /** For pipelined reading: the text that has arrived on standard error, waiting up to
     *  waitMillis for some (see StreamGobbler.drain) */
    public String readErrorOutput(long waitMillis) throws IOException {
        if (errorOut == null) return "";
        return continueDiagnosticLine(logError(errorOut.drain(waitMillis)), false);
    }

    /** For pipelined reading, once the output has ended: the rest of the text on standard error,
     *  up to its end (waiting at most endDrainMillis) */
    public String readRemainingErrorOutput() throws IOException {
        if (errorOut == null) return "";
        return continueDiagnosticLine(logError(errorOut.drainToEnd(endDrainMillis)), true);
    }

    private String logError(String err) throws IOException {
        if (log != null && !err.isEmpty()) { log.write(";ERR: "); log.write(err); log.flush(); }
        return err;
    }

// TODO - combine listen and noListen versions of send?

    /** Continuously drains one of the process's output streams (stdout or stderr) on a
     *  dedicated thread, so that a solver writing a large amount of text to one stream
     *  can never be blocked by the other stream's OS pipe buffer filling up while this
     *  process is busy reading elsewhere -- reading stdout and stderr sequentially in a
     *  single thread cannot make that guarantee.
     *
     *  Complete chunks of text are handed off to the consumer through a BlockingQueue,
     *  which is what supplies the actual thread-safety here: only this thread ever touches
     *  the in-progress StringBuilder, and only complete, immutable Strings cross to another
     *  thread, via a queue implementation that already provides the necessary locking and
     *  visibility guarantees. No manual synchronized/wait/notify is needed.
     */
    public static final class StreamGobbler extends Thread {

        /** One handoff from the gobbler thread to a consumer: either a complete chunk of text
         * (an end-marker match, or a raw read for streams with no end marker), a signal that
         * the stream reached EOF (with any trailing unmatched text), or the IOException that
         * ended the read loop. */
        private static final class Chunk {
            final String text;
            final boolean eof;
            final IOException error;
            private Chunk(String text, boolean eof, IOException error) {
                this.text = text; this.eof = eof; this.error = error;
            }
            static Chunk text(String s) { return new Chunk(s, false, null); }
            static Chunk eof(String s) { return new Chunk(s, true, null); }
            static Chunk error(IOException e) { return new Chunk("", true, e); }
        }

        /*@ non_null */ InputStream is;
        /*@ nullable */ Function<StringBuilder,Boolean> endRecognizer;
        /*@ non_null */ Charset charset;
        /*@ nullable */ Writer log;

        private final BlockingQueue<Chunk> queue = new LinkedBlockingQueue<Chunk>();

        /** Creates a reader of {@code is}; {@code endRecognizer}, if not null, says when the text read so
         *  far ends a response. */
        public StreamGobbler(/*@ non_null */InputStream is,
                                /*@ nullable */ Function<StringBuilder,Boolean> endRecognizer,
                                /*@ non_null */ Charset charset) {
            this.is = is;
            this.endRecognizer = endRecognizer;
            this.charset = charset;
            setDaemon(true);
        }

        public void run()
        {
            char[] buf = new char[10000];
            StringBuilder local = new StringBuilder(); // thread-confined: only this thread ever touches it
            try (
                InputStreamReader isr = new InputStreamReader(is, charset);
                BufferedReader br = new BufferedReader(isr); ){
                int n;
                while ((n = br.read(buf)) != -1) {
                    local.append(buf,0,n);
                    if (endRecognizer == null || endRecognizer.apply(local)) {
                        offer(Chunk.text(local.toString()));
                        local.setLength(0);
                    }
                }
                // end of stream reached -- fall through to report EOF with any trailing text
            } catch (IOException ioe) {
                if (local.length() > 0) offer(Chunk.text(local.toString())); // what was read is kept
                offer(Chunk.error(ioe));
                return;
            }
            offer(Chunk.eof(local.toString()));
        }

        private void offer(Chunk c) {
            try {
                queue.put(c);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
            }
        }

        /** Blocks until a complete chunk is available: an end-marker match, or -- if the
         * process dies first without ever producing one -- whatever trailing text (possibly
         * empty) had already arrived. Never blocks forever: EOF always produces a chunk. */
        String take() throws IOException {
            try {
                Chunk c = queue.take();
                ended |= c.eof;
                if (c.error != null) throw c.error;
                lastTakeWasForcedEof = c.eof;
                return c.text;
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                throw new IOException("Interrupted while waiting for solver output", e);
            }
        }

        /** Like take(), but waits at most waitMillis (not at all if 0; without limit if
         * negative); returns null if no chunk arrived in that time. */
        /*@Nullable*/ String poll(long waitMillis) throws IOException {
            if (waitMillis < 0) return take();
            try {
                Chunk c = queue.poll(waitMillis, TimeUnit.MILLISECONDS);
                if (c == null) return null;
                ended |= c.eof;
                if (c.error != null) throw c.error;
                lastTakeWasForcedEof = c.eof;
                return c.text;
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                throw new IOException("Interrupted while waiting for solver output", e);
            }
        }

        /** Set by the most recent take() call on this (consumer) thread: true if that
         * chunk came from the stream physically closing before ever matching the end
         * marker, false if it came from a normal end-marker match. Not thread-safe in
         * general, but take() and this getter are only ever called back-to-back by the
         * same thread (SolverProcess.listen()), so no synchronization is needed -- the
         * BlockingQueue handoff inside take() already provides the necessary
         * happens-before edge for the write to be visible here. */
        boolean lastTakeWasForcedEof() {
            return lastTakeWasForcedEof;
        }

        private boolean lastTakeWasForcedEof = false;

        /** Whether the end of the stream has been taken from the queue (by the consumer thread) */
        private volatile boolean ended = false;

        /** Returns the text that has not been taken, up to the end of the stream, waiting at most
         *  maxMillis in all for that end. A failure of the stream ends the text; it is thrown only if
         *  no text came before it (as for drain). */
        String drainToEnd(long maxMillis) throws IOException {
            StringBuilder out = new StringBuilder();
            long deadline = System.nanoTime() + TimeUnit.MILLISECONDS.toNanos(maxMillis);
            try {
                while (!ended) {
                    long left = deadline - System.nanoTime();
                    Chunk c = left > 0 ? queue.poll(left, TimeUnit.NANOSECONDS) : queue.poll();
                    if (c == null) break;
                    ended |= c.eof;
                    if (c.error != null && out.length() == 0) throw c.error;
                    out.append(c.text);
                }
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                throw new IOException("Interrupted while draining solver output", e);
            }
            return out.toString();
        }

        /** Drains whatever text has arrived, waiting up to settleMillis for the *first* chunk
         * before concluding there is none, and (once at least one chunk has arrived) up to
         * settleMillis again for further stragglers before giving up. Always returns -- never
         * blocks indefinitely -- once the stream reaches EOF or a settle window elapses. A failure of
         * the stream ends the text; it is thrown only if no text came before it.
         *
         * The first wait matters as much as the straggler one: this thread only just unblocked
         * from standardOut.take(), which guarantees the solver has finished writing this
         * response's stdout, but says nothing about whether our own stderr-gobbler thread --
         * scheduled completely independently -- has finished reading and queuing whatever
         * error text the solver wrote alongside it. A non-blocking first check can catch that
         * gobbler thread simply not having caught up yet, even though the solver did write
         * error text for this command, and concludes "no error" -- observed as an entire
         * command's error-and-echo block silently missing from a script's output, not merely
         * truncated at a boundary, while later commands in the same run are unaffected. */
        String drain(long settleMillis) throws IOException {
            StringBuilder out = new StringBuilder();
            try {
                Chunk c = queue.poll(settleMillis, TimeUnit.MILLISECONDS); // brief grace period, first chunk
                while (c != null) {
                    ended |= c.eof;
                    if (c.error != null && out.length() == 0) throw c.error;
                    out.append(c.text);
                    if (c.eof) break;
                    c = queue.poll(settleMillis, TimeUnit.MILLISECONDS); // brief grace period for stragglers
                }
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                throw new IOException("Interrupted while draining solver error output", e);
            }
            return out.toString();
        }
    }
}
