/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.io.IOException;
import java.io.StringWriter;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import org.smtlib.ICommand.*;
import org.smtlib.IExpr.IKeyword;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.IExpr.IStringLiteral;
import org.smtlib.SMT.Configuration;
import org.smtlib.sexpr.Parser;


/** This class implements the operations of the org.smtlib.ISolver interface that map
 *  directly onto a single translated command sent to the solver process, with the
 *  expected response of a fully SMT-LIB compliant solver (a flat success/error/sat/unsat/
 *  unknown/unsupported, or a bare value/attribute-pair for get-option/get-info): the
 *  command is translated with {@link #translate(INode)} and sent via {@link
 *  #sendCommand(ICommand)}. get_assertions/get_value/get_assignment/get_unsat_core/
 *  get_unsat_assumptions additionally reparse a non-flat response as the structured list
 *  they're actually specified to return (a {@code (term value)} pair list, a name list,
 *  etc. — see {@link org.smtlib.sexpr.Parser#parseValueList()} and its siblings), since
 *  {@link #parseResponse(String)}'s generic parse only handles flat outcomes and just
 *  returns a raw s-expression for anything else. A subclass whose target solver deviates
 *  from strict SMT-LIB concrete syntax or response format overrides {@link
 *  #translate(INode)} and/or {@link #parseResponse(String)}; a subclass whose target
 *  solver deviates in some other way overrides the individual ISolver method itself,
 *  same as before.
 *  <p>
 *  {@link #start()} has a working default: it starts the solver process with the command line
 *  the adapter's constructor chose, then runs {@link #afterStart()} (for an adapter's own
 *  priming) and applies the startup settings; an adapter whose start sequence differs overrides it.
 *  {@link #exit()} also has a working default (send the exit command tolerating a
 *  silent process exit, then tear down the process) that's generic enough to cover every
 *  solver seen so far; a subclass only overrides it when exiting needs solver-specific
 *  handling beyond that.
 *  <p>
 *  Thus this class can still be used as a base class for a solver adapter class that
 *  wants the convenience of not having to implement every operation at once (remove
 *  AbstractSolver as a base class and retain ISolver as an interface to check that all
 *  ISolver methods are indeed present in the derived class), while getting working
 *  default behavior for the operations that don't need solver-specific handling.
 *
 * @author David Cok
 *
 */
public class AbstractSolver implements ISolver {

    /** True when running on Windows. */
    protected static boolean isWindows = System.getProperty("os.name").contains("Wind");
    /** True when running on macOS. */
    protected static boolean isMac = System.getProperty("os.name").contains("Mac");

    /** The {@code :print-success} keyword. */
    final protected IKeyword printSuccess;


    /** The object that interacts with external processes */
    protected SolverProcess solverProcess;

    /** The correction to a line number the solver reports for the command whose response is being
     *  read: line N of the solver's input is shown as line {@code N - linesOffset}, the line of the
     *  user's source on which that command starts. The solver numbers the lines it receives, which
     *  are not the source's: jSMTLIB adds lines (a priming :print-success, a pipelining barrier, an
     *  adapter's own query), omits lines (blank lines, commands answered here) and sends each command
     *  on one line. So rather than tracking each such difference, linesOffset is set by
     *  {@link #sendScriptText} whenever text is sent for a command of the script, from the solver line
     *  that text starts on and the command's source line (see {@link #setSourceLine}). A command
     *  without a source line (one built through the API) counts as the line after the previous one.
     *  An adapter rewrites the line numbers in its solver's messages with {@link #withSourceLines}. */
    protected int linesOffset = 0;

    /** Whether the command whose response is being read was sent on the line directly after a comment
     *  line (see {@link SolverProcess#nextLineFollowsComment}); set with linesOffset */
    protected boolean followsComment = false;

    /** The source line of the command being executed (see {@link #setSourceLine}); a command
     *  without one counts as the line after the previous command */
    private int sourceLine = 0;

    /** Whether an executor gives each command's source line (see {@link #setSourceLine}); if
     *  not, each text sent for a command counts as the line after the previous one */
    private boolean linesGiven = false;

    /** Positive while the adapter sends a query of its own, which is no command of the script */
    private int ownQueries = 0;

    /** linesOffset as set from each solver line on, kept when {@link #reportsEarlierLines()} */
    private final java.util.TreeMap<Integer,Integer> offsetsFrom = new java.util.TreeMap<>();

    @Override
    public void setSourceLine(int line) {
        sourceLine = line > 0 ? line : sourceLine + 1;
        linesGiven = true;
    }

    /** The solver line, as the solver numbers lines in its messages, on which the next text sent
     *  starts; overridden for a solver that does not number the lines of its whole input */
    protected int nextSolverLine() {
        return solverProcess.nextLine();
    }

    /** Whether the solver's messages name lines of earlier commands (see {@link #earlierSourceLine}) */
    protected boolean reportsEarlierLines() {
        return false;
    }

    /** Sends text for the command being executed (not text the adapter adds of its own accord),
     *  first setting linesOffset for it; returns the response if listen is true, else null */
    protected /*@Nullable*/ String sendScriptText(boolean listen, String... text) throws IOException {
        if (ownQueries == 0) {
            if (!linesGiven) sourceLine++;
            int solverLine = nextSolverLine();
            linesOffset = solverLine - sourceLine;
            followsComment = solverProcess.nextLineFollowsComment();
            if (reportsEarlierLines()) {
                java.util.Map.Entry<Integer,Integer> last = offsetsFrom.lastEntry();
                if (last == null || last.getValue() != linesOffset) offsetsFrom.put(solverLine, linesOffset);
            }
        }
        if (!listen) {
            solverProcess.sendNoListen(text);
            return null;
        }
        String response = solverProcess.sendAndListen(text);
        logSolverDiagnostics();
        return response;
    }

    /** Logs the standard-error text the solver wrote along with its replies (see
     *  SolverProcess.takeDiagnosticOutput), noting a whole-run time-limit report there: the reply
     *  stands, but the solver has ended */
    protected void logSolverDiagnostics() {
        logSolverDiagnostics(false);
    }

    /** As {@link #logSolverDiagnostics()}; all includes an unended last line, for when the solver is stopped */
    protected void logSolverDiagnostics(boolean all) {
        if (solverProcess == null) return;
        String diag = solverProcess.takeDiagnosticOutput(all);
        if (diag.trim().isEmpty()) return;
        timeLimitResponse(diag);
        smtConfig.log.logDiag(diag.trim());
    }

    /** The source line for line n of the solver's input, which may be that of an earlier command */
    protected int earlierSourceLine(int n) {
        java.util.Map.Entry<Integer,Integer> e = offsetsFrom.floorEntry(n);
        return n - (e == null ? linesOffset : e.getValue());
    }

    /** Patterns matching the line numbers in this solver's messages about the command answered: group 1
     *  is the text before the number, group 2 the number, group 3 the text after it, and an optional
     *  group 4 the column number that follows */
    protected java.util.List<java.util.regex.Pattern> lineNumberPatterns() {
        return java.util.List.of();
    }

    /** What to add to a column number this solver reports so that columns count from 1, as lines do:
     *  1 for a solver whose columns count from 0 (#196) */
    protected int columnCorrection() {
        return 0;
    }

    /** Whether this solver's columns are one higher than usual on the line directly after a comment
     *  line (z3 before 5.1.0, #196), so that no correction is needed there */
    protected boolean columnsHigherAfterComment() {
        return false;
    }

    /** The text with each line number lineNumberPatterns finds in it rewritten as a source line (see
     *  linesOffset), and each column number found with it counting from 1 */
    protected String withSourceLines(String text) {
        for (java.util.regex.Pattern p: lineNumberPatterns()) {
            java.util.regex.Matcher m = p.matcher(text);
            StringBuilder sb = new StringBuilder();
            while (m.find()) {
                int n = Integer.parseInt(m.group(2));
                String column = "";
                if (m.groupCount() >= 4 && m.group(4) != null) {
                    int correction = columnCorrection();
                    if (correction != 0 && followsComment && columnsHigherAfterComment()) correction = 0;
                    column = String.valueOf(Integer.parseInt(m.group(4)) + correction);
                }
                m.appendReplacement(sb, java.util.regex.Matcher.quoteReplacement(m.group(1) + (n - linesOffset) + m.group(3) + column));
            }
            m.appendTail(sb);
            text = sb.toString();
        }
        return text;
    }

    /** SMT configuration — set by each concrete subclass constructor. */
    protected SMT.Configuration smtConfig;

    /** Map that keeps current values of options. */
    protected Map<String, IAttributeValue> options = new HashMap<String, IAttributeValue>();

    /** The response to the most recent check-sat or check-sat-assuming, or null if there is none.
     *  Whether the solver is still in the mode it set is given by {@link #checkStatus()}. */
    protected /*@Nullable*/ IResponse checkSatStatus = null;

    /** Overridden by a subclass whose target solver's :error-behavior is immediate-exit
     *  (e.g. cvc5, yices2) rather than the SMT-LIB default of continued-execution -- such a
     *  solver's process may start exiting asynchronously right after it reports an error,
     *  and {@link SolverProcess#send(boolean, String...)}'s own process.isAlive() check can
     *  still read true for a brief window afterward (OS process-death bookkeeping lags the
     *  actual exit) -- see {@link #sendCommand(ICommand, boolean)}, which uses this to give
     *  a solver that just reported an error a moment to actually finish dying before the
     *  next command's liveness check runs, closing that race deterministically rather than
     *  guessing from the error's content whether the process will actually exit. */
    protected boolean selfReportsImmediateExit() { return false; }

    /** Called with each response parsed from the solver, pipelined or not. After an error after which
     *  the solver no longer processes input ({@link #errorStopsSolver(IResponse)}), its process is
     *  stopped now if it is still running -- whether it was about to exit or not, every later command
     *  then answers that the solver process has exited, and exit() cleans up normally (only the OS
     *  process is stopped; the adapter is left as it is). After another error from a
     *  {@link #selfReportsImmediateExit()} solver, whose process may or may not exit, the process is
     *  given a moment to finish exiting if it is going to (see {@link #IMMEDIATE_EXIT_SETTLE_MILLIS}). */
    protected /*@Nullable*/ IResponse checkImmediateExit(/*@Nullable*/ IResponse result) {
        if (result == null || !result.isError()) return result;
        if (solverProcess != null && errorStopsSolver(result)) {
            solverProcess.stopIfRunning();
        } else if (selfReportsImmediateExit()) {
            try {
                Thread.sleep(IMMEDIATE_EXIT_SETTLE_MILLIS);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
            }
        }
        return result;
    }

    /** Whether, after the given error response, the solver stops processing input (whether or
     *  not its process actually exits). False by default; see Solver_cvc5. */
    protected boolean errorStopsSolver(IResponse error) {
        return false;
    }

    /** How long to pause after an error response from a {@link #selfReportsImmediateExit()}
     *  solver that does not certainly stop it, before letting the next command reach
     *  {@link SolverProcess}'s liveness check -- usually long enough for a process that is exiting
     *  to have done so, but a heuristic: an error known to stop the solver is handled
     *  deterministically instead (see {@link #checkImmediateExit}). Only paid on error responses. */
    private static final long IMMEDIATE_EXIT_SETTLE_MILLIS = 50;

    @Override
    public String solverName() {
        return getClass().toString().substring(6);
    }

    @Override
    public void forceExit() {
        logSolverDiagnostics(true);
        if (solverProcess != null) solverProcess.exit();
    }

    /** Interrupts the command the solver is running (see {@link SolverProcess#interrupt()}) */
    public void interrupt() {
        if (solverProcess != null) solverProcess.interrupt();
    }


    /** Creates a solver with a default configuration. */
    public AbstractSolver() {
        try {
            SMT.Configuration c = new SMT.Configuration();
            printSuccess = new Parser(c,c.smtFactory.createSource(":print-success",null)).parseKeyword();
        } catch (Exception e) {
            Utils.jacocoNeverExecuted(); // parsing a fixed keyword
            throw new RuntimeException("Failed to create an AbstractSolver: " + e);
        }
    }

    /** The response to a successful command: empty if {@code smtConfig.nosuccess} is set, otherwise success. */
    public IResponse successOrEmpty(SMT.Configuration smtConfig) {
        return smtConfig.nosuccess ? smtConfig.responseFactory.empty() : smtConfig.responseFactory.success();
    }


    /** Answers a set-option of :print-success locally (it is never sent), else returns null */
    public IResponse checkPrintSuccess(SMT.Configuration smtConfig,IKeyword key, IAttributeValue value) {
        if (Content.same(key, printSuccess)) {
            // a C_set_option can't hold a wrongly typed value, but ISolver.set_option can be given one (#41, #174)
            String invalid = Utils.invalidOptionValue(key, value);
            if (invalid != null) return smtConfig.responseFactory.error(value == null ? null : value.pos(), invalid);
            smtConfig.nosuccess = Content.is(value, Utils.FALSE);
            return successOrEmpty(smtConfig);
        }
        return null;
    }

    /** Translates an in-memory node into the text sent to the solver process. The base
     *  behavior assumes the solver is fully SMT-LIB compliant, so it is exactly what the
     *  default printer produces. Override in a subclass whose target solver deviates from
     *  strict SMT-LIB concrete syntax. */
    protected String translate(INode sexpr) throws IVisitor.VisitorException {
        StringWriter sw = new StringWriter();
        org.smtlib.sexpr.Printer.write(smtConfig, sw, sexpr);
        String text = sw.toString();
        if (!hasDefineConst() && sexpr instanceof ICommand.Idefine_const c) text = asDefineFun(text, c);
        return text;
    }

    /** The text sent for cmd: a raw command's own text (#173), otherwise its translation */
    protected final String textToSend(ICommand cmd) throws IVisitor.VisitorException {
        return cmd instanceof org.smtlib.ext.Iraw r ? r.text() : translate(cmd);
    }

    /** Whether the solver has define-const (SMT-LIB 2.7); if not, translate sends the define-fun it
     *  abbreviates */
    protected boolean hasDefineConst() {
        return true;
    }

    /** The printed (define-const m S t) as (define-fun  m()S t): the same length, so the solver's
     *  columns for S and t, and all that follows, match the source; m's is one less */
    private String asDefineFun(String printed, ICommand.Idefine_const cmd) {
        String symbol = smtConfig.defaultPrinter.toString(cmd.symbol());
        String prefix = "(define-const " + symbol + " ";
        if (!printed.startsWith(prefix)) return "(define-fun " + symbol + " () " + printed.substring(("(define-const " + symbol).length()).trim();
        return "(define-fun  " + symbol + "()" + printed.substring(prefix.length());
    }

    /** A parser of the configured factory ({@code smtConfig.smtFactory}) that reads the given solver reply */
    protected IParser responseParser(String response) {
        return smtConfig.smtFactory.createParser(smtConfig, smtConfig.smtFactory.createSource(response, null));
    }

    /** Parses the solver's raw response text. The base behavior assumes the response is
     *  exactly standard SMT-LIB concrete syntax: success/sat/unsat/unknown/unsupported/
     *  true/false, an {@code (error "...")} s-expression, a bare value (get-option), or a
     *  single {@code (:keyword value)} attribute pair (get-info). It does not build the
     *  richer structured IResponse subtypes that get_value/get_model/get_proof/
     *  get_assertions/get_unsat_core/get_unsat_assumptions/get_assignment need, nor does it
     *  correct for any real solver's non-compliant quirks (e.g. legacy bit-vector literal
     *  syntax) — override in a subclass whose target solver needs either. */
    protected IResponse parseResponse(String response) {
        if (response.contains("(error")) response = withSourceLines(response);
        try {
            return responseParser(response).parseResponse(response);
        } catch (java.io.IOException e) {
            Utils.jacocoNeverExecuted(); // the response is read from a string
            return smtConfig.responseFactory.error("Failed to read the response: " + response + " " + e);
        }
    }

    /** Translates the given command and sends it to the solver process, returning the
     *  parsed response. This is the mechanism behind the default implementations below;
     *  a subclass may also call it directly to send a command built some other way. */
    protected IResponse sendCommand(ICommand cmd) {
        return sendCommand(cmd, false);
    }

    /** Sends the exit command, tolerating the solver producing literally no response
     *  (SolverProcess.NoResponseException) as a benign, expected outcome rather than an
     *  error -- many solvers legitimately print nothing before terminating in response to
     *  exit. The tolerated result is "", which Parser.parseResponse("") already turns into
     *  a plain empty response -- the same outcome a real empty response (e.g. under
     *  :print-success false) already produces, so no separate response-construction case
     *  is needed here. A subclass's exit() should call this instead of
     *  sendCommand(commandFactory.exit()) directly. */
    protected IResponse sendExitCommand() {
        // exit answers success (nothing is tolerated); sendCommand reports anything else (#149)
        IResponse r = sendCommand(smtConfig.commandFactory.exit(), true);
        if (pipelinedEver && solverProcess != null) {
            // The solver stops after exit; whatever else it wrote, up to the end of its output, is out of step
            long deadline = System.currentTimeMillis() + END_WAIT_MILLIS;
            try {
                long left;
                while (!solverProcess.outputEnded() && (left = deadline - System.currentTimeMillis()) > 0) {
                    String out = solverProcess.readOutput(left);
                    if (out != null) unread.append(out);
                }
            } catch (IOException e) {
                // nothing more to read
            }
            reportLeftover();
        }
        return r;
    }

    private IResponse sendCommand(ICommand cmd, boolean tolerateSilentExit) {
        return sendCommand(cmd, tolerateSilentExit, false);
    }

    /** Replaces known sources of non-deterministic content in a raw solver response with a
     *  fixed placeholder, so that --testing runs produce byte-for-byte reproducible output
     *  across machines and repeated runs. Deliberately a short, explicit list rather than a
     *  broad catch-all, so it can't silently mask an actual difference in solver output:
     *  elapsed-time figures (e.g. cvc5's :all-statistics response embeds these as bare,
     *  unquoted "NNNms" tokens, which aren't valid SMT-LIB syntax at all and would
     *  otherwise cascade into a wall of "Invalid token" parse errors that also differ
     *  every run), and, in a reply to {@code get-info :all-statistics}, every number: statistics
     *  are run-dependent by nature, and solvers name them as they please. Their names are kept. */
    protected static String normalizeForTesting(String raw, IKeyword infoflag) {
        String s = raw;
        s = s.replaceAll("\\d+(\\.\\d+)?ms", "TIME");
        if (Utils.ALL_STATISTICS.value().equals(infoflag.value())) {
            s = s.replaceAll("(?<=[\\s(])-?\\d+(\\.\\d+)?(?=[\\s)])", "VALUE");
        }
        return s;
    }

    /** True once the solver's whole-run time limit (smtConfig.timeoutTotal) has ended it; every later command then
     *  gets responseFactory.timeout() (exit tolerates it), rather than an error about the process having exited. */
    protected boolean endedByTimeLimit = false;

    /** Whether the raw response text is this solver's report that its whole-run time limit (smtConfig.timeoutTotal)
     *  ended it; consulted only when that limit is set. Solvers report this in their own ways, so an adapter whose
     *  solver has such a limit overrides this; the default recognizes nothing. */
    protected boolean isTimeLimitResponse(String rawResponse) {
        return false;
    }

    /** Returns responseFactory.timeout(), recording that the solver has ended, if the raw response reports that the
     *  solver's whole-run time limit ended it; otherwise null. For adapters that send commands by their own means. */
    protected /*@Nullable*/ IResponse timeLimitResponse(/*@Nullable*/ String rawResponse) {
        if (smtConfig.timeoutTotal > 0 && rawResponse != null && isTimeLimitResponse(rawResponse)) {
            endedByTimeLimit = true;
            return smtConfig.responseFactory.timeout();
        }
        return null;
    }

    /** For when a send has found the solver process gone: the timeout response if the process left this solver's
     *  report that its whole-run time limit ended it unread (that limit runs on the wall clock, so it can end the
     *  solver between commands, and its report then answers no command), or if it ended once that limit had
     *  passed; otherwise null */
    protected /*@Nullable*/ IResponse timeLimitResponseAfterExit() {
        if (!(smtConfig.timeoutTotal > 0) || solverProcess == null) return null;
        // each stream separately, as the solver may write other text on the stream without the report
        for (String text: solverProcess.unreadOutput()) {
            IResponse timedOut = timeLimitResponse(text);
            if (timedOut != null) return timedOut;
        }
        return timeLimitPassedResponse();
    }

    /** How long (ms) to wait for the solver process to end, once a send has found it gone or ending */
    protected static final long END_WAIT_MILLIS = 2000;

    /** Returns responseFactory.timeout(), recording that the solver has ended, if the process ended once its
     *  whole-run time limit had passed, which then ended it; otherwise null. The solver's report of that may be
     *  missing or unread (seen on Windows CI), so this does not depend on it. */
    private /*@Nullable*/ IResponse timeLimitPassedResponse() {
        if (smtConfig.timeoutTotal > 0 && solverProcess != null
                && solverProcess.endedAfter(smtConfig.timeoutTotal, END_WAIT_MILLIS)) {
            endedByTimeLimit = true;
            return smtConfig.responseFactory.timeout();
        }
        return null;
    }

    /** The error every command answers once the solver process has exited (other than by its whole-run time limit) */
    public static final String SOLVER_EXITED = "The solver process has exited";

    /** The response to a command whose sending failed with e: if the solver process has exited (waiting briefly for
     *  that), timeout if its whole-run time limit ended it, else the error {@link #SOLVER_EXITED}; otherwise
     *  otherwise */
    protected IResponse sendFailure(Exception e, IResponse otherwise) {
        if (e instanceof SolverProcess.NoResponseException) {
            IResponse timedOut = timeLimitResponseAfterExit();
            if (timedOut != null) return timedOut;
            if (solverProcess == null || solverProcess.waitForEnd(END_WAIT_MILLIS)) {
                return smtConfig.responseFactory.error(SOLVER_EXITED);
            }
        }
        return otherwise;
    }

    /** As {@link #sendFailure(Exception, IResponse)}, with an error giving text and e otherwise */
    protected IResponse sendFailure(String text, Exception e) {
        return sendFailure(e, smtConfig.responseFactory.error(text + " " + e));
    }

    /** The response to any command once the solver process has exited: timeout if its whole-run time limit ended
     *  it, else the error {@link #SOLVER_EXITED}; null while the process runs (or has not been started) */
    public /*@Nullable*/ IResponse exitedResponse() {
        if (endedByTimeLimit) return smtConfig.responseFactory.timeout();
        if (solverProcess == null || !solverProcess.hasExited()) return null;
        IResponse timedOut = timeLimitResponseAfterExit();
        return timedOut != null ? timedOut : smtConfig.responseFactory.error(SOLVER_EXITED);
    }

    /** Once the solver process has exited, every command but exit (and a comment, which has no response) answers
     *  {@link #exitedResponse()}, including those an adapter answers itself or checks with its own queries.
     *  A set-info :smt-lib-version that is not the first command since start or reset is an error (#207). */
    @Override
    public IResponse execute(ICommand cmd) {
        if (!(cmd instanceof Iexit) && !(cmd instanceof Icomment)) {
            IResponse exited = exitedResponse();
            if (exited != null) return exited;
        }
        IResponse misplaced = misplacedVersion(smtConfig, cmd, smtlibVersionAllowed);
        IResponse r = misplaced != null ? misplaced : cmd.execute(this);
        smtlibVersionAllowed = versionAllowedAfter(cmd, r, smtlibVersionAllowed);
        return r;
    }

    /** Whether a set-info :smt-lib-version may be executed next (see {@link #versionAllowedAfter}) */
    private boolean smtlibVersionAllowed = true;

    /** The message for a set-info :smt-lib-version that is not the first command since start or reset */
    public static final String MISPLACED_VERSION =
            "The :smt-lib-version attribute may only be set as the first command of a script, or immediately after a reset command";

    /** Whether cmd is a set-info :smt-lib-version */
    public static boolean isSmtlibVersionInfo(ICommand cmd) {
        return cmd instanceof Iset_info si && Content.same(Utils.SMTLIB_VERSION, si.infoflag());
    }

    /** The error for cmd if it is a set-info :smt-lib-version that may not be executed now (allowed is
     *  false), else null */
    public static /*@Nullable*/ IResponse.IError misplacedVersion(SMT.Configuration config, ICommand cmd, boolean allowed) {
        return !allowed && isSmtlibVersionInfo(cmd) ? config.responseFactory.error(cmd.pos(), MISPLACED_VERSION) : null;
    }

    /** Whether a set-info :smt-lib-version may follow cmd, whose response is r. It must be the first command
     *  since the solver started or was reset (the standard does not say so for reset, which returns to the
     *  starting state), so it may follow a reset, or an accepted set-info :smt-lib-version, but no other
     *  command; a comment, which is not a command of the script, changes nothing. allowed is whether it
     *  could precede cmd. */
    public static boolean versionAllowedAfter(ICommand cmd, IResponse r, boolean allowed) {
        if (cmd instanceof Icomment) return allowed;
        return cmd instanceof Ireset || (isSmtlibVersionInfo(cmd) && !r.isError());
    }

    /** The solver's raw response to cmd (sent by sendCommand and waited for), corrected where the solver departs
     *  from SMT-LIB; an adapter overrides this to patch a specific non-conforming response */
    protected String correctResponse(ICommand cmd, String response) {
        return response;
    }

    private IResponse sendCommand(ICommand cmd, boolean tolerateSilentExit, boolean scrubNonDeterminism) {
        if (endedByTimeLimit) {
            return tolerateSilentExit ? smtConfig.responseFactory.empty() : smtConfig.responseFactory.timeout();
        }
        String translatedCmd = null;
        try {
            if (!capturing) readPipelined(true);
            translatedCmd = textToSend(cmd);
            if (capturing) return sendWithoutWaiting(translatedCmd, shapeOf(cmd), null);
            if (!solverPrintsSuccess() && !tolerateSilentExit) {
                // A solver that writes nothing for success: sent as when pipelining, and read up to the barrier
                IKeyword scrub = scrubNonDeterminism && smtConfig.testing && cmd instanceof Iget_info g ? g.infoflag() : null;
                Pending p = (Pending)sendWithoutWaiting(translatedCmd, shapeOf(cmd), scrub);
                readPipelined(true);
                return p.response();
            }
            String response = sendScriptText(true, translatedCmd, "\n");
            // A null response (observed rarely, likely a SolverProcess read-timing race)
            // would otherwise reach parseResponse() and surface as an uncaught
            // NullPointerException from deep in the parser, crashing the whole run
            // instead of just this one command.
            if (response == null) {
                return smtConfig.responseFactory.error("No response received from the solver for: " + translatedCmd);
            }
            // exit in a pipelined run: text read with its response is out of step (see sendExitCommand)
            if (tolerateSilentExit && pipelinedEver) response = keepFirstResponse(response);
            IResponse timedOut = timeLimitResponse(response);
            if (timedOut != null) return timedOut;
            response = correctResponse(cmd, response);
            if (scrubNonDeterminism && smtConfig.testing && cmd instanceof Iget_info g) response = normalizeForTesting(response, g.infoflag());
            IResponse result = parseResponse(response);
            // parseResponse() (or a subclass override) can itself return null for some
            // malformed/edge-case response text without throwing -- same defensive
            // reasoning as the null-response guard above: surface it as an error rather
            // than let a null IResponse propagate up and crash the caller.
            if (result == null) {
                return smtConfig.responseFactory.error("Could not parse response from the solver for: " + translatedCmd + " -- raw response: " + response);
            }
            Shape shape = shapeOf(cmd);
            return checkShape(shape, translatedCmd, response,
                    checkImmediateExit(checkNonResponse(result, shape == Shape.ANY, translatedCmd, response)));
        } catch (IOException e) {
            if (tolerateSilentExit && e instanceof SolverProcess.NoResponseException) return smtConfig.responseFactory.empty();
            return sendFailure("Error writing to solver: " + translatedCmd, e);
        } catch (IVisitor.VisitorException e) {
            return smtConfig.responseFactory.error("Error writing to solver: " + translatedCmd + " " + e);
        }
    }

    // Pipelining: a pipelined command is sent without waiting for its response, which is read later
    // and matched to it by position, since the solver writes one response per command in order.
    // Each response must have the bare shape its command can produce (#149); one that does not is an
    // error, as is output left over once every command is answered. A solver that writes nothing for
    // a successful command (see solverPrintsSuccess) is matched by shape instead, with an echo sent
    // as a barrier after each command.

    /** The response returned for a command sent by {@link #sendPipelined(ICommand)} whose actual
     *  response has not yet been read; {@link #isReady()} tells when it has (see
     *  {@link #readPipelined(boolean)}), and {@link #response()} then gives it. */
    public static final class Pending implements IResponse {
        /** The text sent to the solver */
        final String sent;
        /** The kind of response the command has */
        final Shape shape;
        /** For a barrier (see readPipelined), the text it echoes; else null */
        final /*@Nullable*/ String marker;
        /** linesOffset for the command */
        final int linesOffset;
        /** followsComment for the command */
        final boolean followsComment;
        /** For get-info when testing, the flag whose response is scrubbed (see normalizeForTesting); else null */
        final /*@Nullable*/ IKeyword scrub;
        private /*@Nullable*/ IResponse response = null;

        Pending(String sent, Shape shape, /*@Nullable*/ String marker, int linesOffset, boolean followsComment, /*@Nullable*/ IKeyword scrub) {
            this.sent = sent;
            this.shape = shape;
            this.marker = marker;
            this.linesOffset = linesOffset;
            this.followsComment = followsComment;
            this.scrub = scrub;
        }

        /** True once the response to the command has been read. */
        public boolean isReady() { return response != null; }

        /** The response read for the command, or null if not yet read */
        public /*@Nullable*/ IResponse response() { return response; }

        @Override public boolean isOK() { return false; }
        @Override public boolean isError() { return false; }
        @Override public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException {
            throw new IVisitor.VisitorException(null, "A pipelined response has not been read yet");
        }
        @Override public String toString() { return response == null ? "<pending>" : response.toString(); }
    }

    /** True while {@link #sendPipelined(ICommand)} executes a command, so that
     *  {@link #sendCommand(ICommand)} sends it without waiting */
    private boolean capturing = false;

    /** Commands sent without waiting whose responses have not yet been read, oldest first */
    private final java.util.ArrayDeque<Pending> pending = new java.util.ArrayDeque<>();

    /** Text read from the solver's standard output not yet matched to a command */
    private final StringBuilder unread = new StringBuilder();

    /** Text read from the solver's standard error not yet reported */
    private final StringBuilder unreadErrorOutput = new StringBuilder();

    /** Whether {@link #sendPipelined(ICommand)} may send the command without waiting for its
     *  response. True for the commands whose execution here sends the command (once) and has
     *  nothing to do with its response beyond returning it -- except check-sat, whose response
     *  becomes {@link #checkSatStatus} when it is read. A subclass returns false for a command
     *  whose solver response needs correcting before it is compliant, or that it executes
     *  otherwise, and for all commands if it does not send them through sendCommand. */
    public boolean pipelines(ICommand cmd) {
        return cmd instanceof Ideclare_fun || cmd instanceof Ideclare_const
                || cmd instanceof Ideclare_sort || cmd instanceof Ideclare_sort_parameter
                || cmd instanceof Idefine_fun || cmd instanceof Idefine_fun_rec
                || cmd instanceof Idefine_funs_rec || cmd instanceof Idefine_sort
                || cmd instanceof Ideclare_datatype || cmd instanceof Ideclare_datatypes
                || cmd instanceof Iassert || cmd instanceof Ipush || cmd instanceof Ipop
                || cmd instanceof Icheck_sat || cmd instanceof Icheck_sat_assuming
                || cmd instanceof Iset_logic || cmd instanceof Iset_info
                || cmd instanceof Ireset_assertions;
        // not reset: it is followed by the startup settings (see applyStartupSettings), sent and read in turn
    }

    /** Executes a command for which {@link #pipelines(ICommand)} is true, sending it to the solver
     *  without waiting for the response. Returns a {@link Pending} response if the command was
     *  sent, or the actual response if it was not (e.g. an error found before sending). Any other
     *  request to this solver first waits for the pending responses, but a caller must call
     *  {@link #readPipelined(boolean)} with true itself before executing a command that is checked
     *  against an earlier response (such as get-value against check-sat). */
    public IResponse sendPipelined(ICommand cmd) {
        // as in execute: once the solver has exited, the adapter's own checks are not reached
        IResponse exited = exitedResponse();
        if (exited != null) return exited;
        IResponse misplaced = misplacedVersion(smtConfig, cmd, smtlibVersionAllowed);
        if (misplaced != null) {
            smtlibVersionAllowed = false;
            return misplaced;
        }
        IResponse response;
        capturing = true;
        try {
            response = cmd.execute(this);
        } finally {
            capturing = false;
        }
        // a response not yet read counts as accepted
        smtlibVersionAllowed = versionAllowedAfter(cmd, response, smtlibVersionAllowed);
        // Answered without being sent (e.g. unsupported): as when not pipelining, an earlier
        // command's response may show that the solver has exited
        if (!(response instanceof Pending) && hasPending()) {
            // reading them stops the process after an error that stops the solver (checkImmediateExit)
            readPipelined(true);
            exited = exitedResponse();
            if (exited != null) return exited;
        }
        return response;
    }

    /** Executes the commands in order, as a script does: returns the first error, or else the last
     *  command's response. Commands that {@link #pipelines(ICommand)} allows are sent without waiting
     *  for their responses; check-sat, check-sat-assuming and every other command first wait for the
     *  pending responses, so that none is executed after an error. Used by IScript.execute when
     *  {@link SMT.Configuration#pipeline} is set. */
    public IResponse executePipelined(List<ICommand> commands) {
        List<Pending> sent = new java.util.ArrayList<>();
        // success, or the last command's response; a comment, which has none, changes nothing
        IResponse response = smtConfig.responseFactory.success();
        for (ICommand c: commands) {
            setSourceLine(Utils.sourceLine(c));
            if (c instanceof Icomment) {
                // sent in order, with no response to wait for
                execute(c);
                continue;
            }
            if (pipelines(c) && !(c instanceof Icheck_sat) && !(c instanceof Icheck_sat_assuming)) {
                response = sendPipelined(c);
                if (response instanceof Pending p) {
                    sent.add(p);
                    continue;
                }
            } else {
                IResponse err = firstError(sent);
                if (err != null) return err;
                response = execute(c);
            }
            if (response.isError()) {
                IResponse err = firstError(sent);
                return err != null ? err : response;
            }
        }
        IResponse err = firstError(sent);
        if (err != null) return err;
        return response instanceof Pending p ? p.response() : response;
    }

    /** Waits for the responses to the sent commands and returns the first error among them, or null */
    private /*@Nullable*/ IResponse firstError(List<Pending> sent) {
        if (sent.isEmpty()) return null;
        readPipelined(true);
        IResponse err = null;
        for (Pending p: sent) {
            if (p.response().isError()) {
                err = p.response();
                break;
            }
        }
        sent.clear();
        return err;
    }

    /** Whether some pipelined command's response has not yet been read */
    public boolean hasPending() {
        return !pending.isEmpty();
    }

    /** Whether a command has been pipelined since finishPipelined last ran */
    private boolean pipelinedSinceFinish = false;

    /** Whether a command has been pipelined at all */
    private boolean pipelinedEver = false;

    private IResponse sendWithoutWaiting(String translatedCmd, Shape shape, /*@Nullable*/ IKeyword scrub) {
        pipelinedSinceFinish = true;
        pipelinedEver = true;
        Pending p;
        try {
            sendScriptText(false, translatedCmd, "\n");
            p = new Pending(translatedCmd, shape, null, linesOffset, followsComment, scrub);
            pending.add(p);
            // so that a response (e.g. an error) is matched to its own command
            if (!solverPrintsSuccess()) sendBarrier();
        } catch (IOException e) {
            // The solver has stopped: report it as for any command sent after that
            p = new Pending(translatedCmd, shape, null, linesOffset, followsComment, scrub);
            p.response = sendFailure("Error writing to solver: " + translatedCmd, e);
        }
        return p;
    }

    /** How often (ms) reading that waits for a response also checks standard error */
    private static final long PIPELINE_POLL_MILLIS = 100;

    /** Reads what the solver has written for pipelined commands, matching each response to its
     *  command in order; with wait, until every pending command has its response (or the solver
     *  has stopped), else only what has already arrived. Standard error is checked each time
     *  output is read. Which command its text belongs to is not known while the solver runs, so
     *  it is kept until either the solver stops, when it becomes the response of the first
     *  command without one (as listen() would return it), or every pending response has been
     *  read, when it is logged as diagnostic output. */
    public void readPipelined(boolean wait) {
        // Without pending commands, leave everything to listen(), as without pipelining
        if (pending.isEmpty()) {
            if (wait) reportLeftover();
            return;
        }
        if (wait && !solverPrintsSuccess()) sendBarrier();
        while (!pending.isEmpty()) {
            checkErrorOutput(0);
            if (matchUnread()) continue;
            if (solverProcess == null || solverProcess.outputEnded()) {
                resolveAfterEnd();
                break;
            }
            String out;
            try {
                out = solverProcess.readOutput(wait ? PIPELINE_POLL_MILLIS : 0);
            } catch (IOException e) {
                resolveAfterEnd();
                break;
            }
            if (out != null) unread.append(out);
            else if (!wait) break;
        }
        if (pending.isEmpty()) {
            checkErrorOutput(0);
            // Text read beyond the responses is left, without waiting, for the next command
            // (a solver one response ahead then shows as a response out of step); waiting, no
            // command is left to take it
            if (wait) reportLeftover();
            logSolverDiagnostics();
            String err = takeErrorOutput(false);
            if (!err.isEmpty()) smtConfig.log.logDiag(err.trim());
            // An unended line is kept as an open line of diagnostic output, which the next text read
            // finishes, whether pipelined or by listen() (see SolverProcess.openDiagnosticLine)
            if (solverProcess != null && unreadErrorOutput.length() > 0 && unreadErrorOutput.charAt(0) != ';') {
                solverProcess.openDiagnosticLine(unreadErrorOutput.toString());
                unreadErrorOutput.setLength(0);
            }
        }
    }

    /** The first response in text, the rest of which is kept in unread: one read can return more than one
     *  response, e.g. when a solver one response ahead answers the command before exit late */
    private String keepFirstResponse(String text) {
        int start = 0;
        while (start < text.length() && Character.isWhitespace(text.charAt(start))) start++;
        int end = responseEnd(text, start);
        if (end <= start) return text;
        unread.append(text, end, text.length());
        return text.substring(0, end);
    }

    /** Reports output read beyond the responses to the pipelined commands, but for comment lines (z3 writes
     *  some), which are not responses (as in matchUnread) */
    private void reportLeftover() {
        StringBuilder sb = new StringBuilder();
        for (String line: unread.toString().split("\n", -1)) {
            if (!line.stripLeading().startsWith(";")) sb.append(line).append('\n');
        }
        String extra = sb.toString().trim();
        unread.setLength(0);
        if (!extra.isEmpty()) reportOutOfStep(extra);
    }

    /** At the end of a pipelined run: waits briefly for output still arriving after the last
     *  response, and reports any as out of step */
    public void finishPipelined() {
        readPipelined(true);
        if (solverProcess == null || !pipelinedSinceFinish) return;
        pipelinedSinceFinish = false;
        try {
            String out;
            while ((out = solverProcess.readOutput(PIPELINE_POLL_MILLIS)) != null) unread.append(out);
        } catch (IOException e) {
            // nothing more to read
        }
        reportLeftover();
    }

    private void checkErrorOutput(long waitMillis) {
        if (solverProcess == null) return;
        try {
            unreadErrorOutput.append(solverProcess.readErrorOutput(waitMillis));
        } catch (IOException e) {
            // nothing more to read
        }
    }

    /** The standard-error text read and not yet reported, as written but for comment lines (z3
     *  writes some), which listen() ignores too. The text arrives in pieces, so only whole lines are
     *  judged: unless all is true (the solver has stopped), an unfinished last line is left for later. */
    private String takeErrorOutput(boolean all) {
        int end = all ? unreadErrorOutput.length() : unreadErrorOutput.lastIndexOf("\n") + 1;
        String[] lines = unreadErrorOutput.substring(0, end).split("\n", -1);
        unreadErrorOutput.delete(0, end);
        StringBuilder text = new StringBuilder();
        for (int i = 0; i < lines.length; i++) {
            if (lines[i].startsWith(";")) continue;
            text.append(lines[i]);
            if (i < lines.length - 1) text.append('\n');
        }
        return text.toString().trim().isEmpty() ? "" : text.toString();
    }

    /** Matches the next complete response in the unread text, if any, to the oldest pending
     *  command; returns whether it did */
    private boolean matchUnread() {
        int start = 0;
        int end;
        while (true) {
            while (start < unread.length() && Character.isWhitespace(unread.charAt(start))) start++;
            if (start < unread.length() && unread.charAt(start) == ';') {
                // a comment line (z3 writes some): not a response
                int eol = unread.indexOf("\n", start);
                if (eol < 0) return false;
                start = eol + 1;
                continue;
            }
            end = responseEnd(unread, start);
            if (end < 0) return false;
            break;
        }
        String text = unread.substring(start, end);
        unread.delete(0, end);
        if (!solverPrintsSuccess()) return matchSilent(text);
        Pending p = pending.poll();
        resolve(p, toResponse(p, text));
        return true;
    }

    /** Whether the solver writes 'success' for a successful command, so that every command gets one
     *  response. True by default (the solver process is kept at :print-success true); an adapter
     *  whose solver does not (alt-ergo) returns false, and its responses are then matched by shape
     *  (see matchSilent), its commands being sent as when pipelining even when not (see sendCommand). */
    protected boolean solverPrintsSuccess() {
        return true;
    }

    /** Set when pipelined responses were found out of step with their commands: a response of the
     *  wrong shape, or output left over once every command was answered */
    private boolean outOfStep = false;

    /** Whether pipelined responses have been found out of step with their commands (#149) */
    public boolean outOfStep() {
        return outOfStep;
    }

    private int barriers = 0;

    /** For a solver that writes nothing for a successful command: sends an echo, whose response
     *  marks the end of the responses to the commands pending before it */
    private void sendBarrier() {
        if (pending.peekLast() != null && pending.peekLast().marker != null) return;
        String marker = "jsmtlib-sync-" + (++barriers);
        String sent = "(echo \"" + marker + "\")";
        try {
            solverProcess.sendNoListen(sent, "\n");
            pending.add(new Pending(sent, Shape.ANY, marker, linesOffset, false, null));
        } catch (IOException e) {
            // The solver has stopped; the pending commands are resolved as its output ends
        }
    }

    /** Matches one response when the solver writes nothing for a successful command: a barrier's
     *  echo answers, with success, every command before it still without a response; sat, unsat or
     *  unknown answers the oldest command without a response if that has a value of any shape (echo,
     *  get-option, raw), else the next check-sat (the commands before it having succeeded); an error or
     *  unsupported answers the oldest command without a response, though which command it belongs
     *  to cannot be known for certain, as does anything else if that command has a value (a get-
     *  command or echo); anything else is out of step */
    private boolean matchSilent(String text) {
        String t = text.trim();
        if (isBarrierFor(t)) {
            Pending p;
            while ((p = pending.poll()) != null && p.marker == null) {
                resolve(p, p.shape == Shape.CHECK_SAT
                        ? smtConfig.responseFactory.error("No response from the solver to: " + p.sent.trim())
                        : successOrEmpty(smtConfig));
            }
            return true;
        }
        IResponse parsed = smtConfig.log.unheld(() -> parseResponse(text));
        if (parsed instanceof ISymbol sym && CHECK_SAT_RESPONSES.contains(sym.value())) {
            Pending p = pending.peek();
            // e.g. a raw (check-sat), which is sent with only its barrier after it
            if (p != null && p.marker == null && p.shape == Shape.ANY) {
                resolve(pending.poll(), toResponse(p, text));
                return true;
            }
            while ((p = pending.peek()) != null && p.shape != Shape.CHECK_SAT && p.marker == null) {
                resolve(pending.poll(), successOrEmpty(smtConfig));
            }
            if (p == null || p.marker != null) reportOutOfStep(text);
            else resolve(pending.poll(), toResponse(p, text));
            return true;
        }
        Pending p = pending.peek();
        if (p.marker != null) {
            reportOutOfStep(text);
            return true;
        }
        pending.poll();
        boolean errorLike = parsed != null && (parsed.isError()
                || (parsed instanceof ISymbol sym && "unsupported".equals(sym.value())));
        boolean hasValue = p.shape == Shape.VALUE || p.shape == Shape.ANY;
        resolve(p, errorLike || hasValue ? toResponse(p, text) : outOfStepResponse(p.sent, text));
        return true;
    }

    private static boolean isBarrierFor(String text, String marker) {
        return text.equals("\"" + marker + "\"") || text.equals(marker);
    }

    private boolean isBarrierFor(String text) {
        for (Pending p: pending) {
            if (p.marker != null && isBarrierFor(text, p.marker)) return true;
        }
        return false;
    }

    /** Output that no pending command can take */
    private void reportOutOfStep(String text) {
        // the solver's report that its whole-run limit ended it is not out of step
        if (endedByTimeLimit && isTimeLimitResponse(text)) return;
        outOfStep = true;
        smtConfig.log.logError(smtConfig.responseFactory.error("Unexpected output from the solver: " + text.trim()));
    }

    /** The responses that answer check-sat and check-sat-assuming (besides error and unsupported) */
    private static final java.util.Set<String> CHECK_SAT_RESPONSES = java.util.Set.of(
            "sat", "unsat", "unknown", "timeout", "memout", "incomplete");

    /** The kinds of response a command has besides an error or unsupported (#149) */
    protected enum Shape {
        /** success */
        SUCCESS,
        /** sat, unsat, unknown (or timeout, memout, incomplete): check-sat and check-sat-assuming */
        CHECK_SAT,
        /** a value other than a bare symbol: the get- commands but get-option */
        VALUE,
        /** any non-empty value, including a bare symbol: get-option's value, and echo's text, which
         *  some solvers write unquoted (their adapters answer a user's echo themselves) */
        ANY
    }

    /** The kind of response cmd has */
    protected static Shape shapeOf(ICommand cmd) {
        if (cmd instanceof Icheck_sat || cmd instanceof Icheck_sat_assuming) return Shape.CHECK_SAT;
        if (cmd instanceof Iget_option || cmd instanceof Iecho || cmd instanceof org.smtlib.ext.Iraw) return Shape.ANY;
        if (cmd instanceof Iget_assertions || cmd instanceof Iget_assignment || cmd instanceof Iget_info
                || cmd instanceof Iget_model || cmd instanceof Iget_proof || cmd instanceof Iget_unsat_assumptions
                || cmd instanceof Iget_unsat_core || cmd instanceof Iget_value) return Shape.VALUE;
        return Shape.SUCCESS;
    }

    /** Whether the response has a bare shape the command can produce: an error or unsupported for any
     *  command, else as the shape says */
    private static boolean fitsShape(Shape shape, IResponse r) {
        if (r.isError()) return true;
        if (!(r instanceof ISymbol sym)) return shape == Shape.VALUE || shape == Shape.ANY;
        String v = sym.value();
        if (v.equals("unsupported")) return true;
        return switch (shape) {
            case SUCCESS -> v.equals("success");
            case CHECK_SAT -> CHECK_SAT_RESPONSES.contains(v);
            case VALUE -> false;
            case ANY -> !v.isEmpty();
        };
    }

    /** r, if it has the given shape; else the error for a response out of step with the command sent,
     *  whose raw response was text */
    protected IResponse checkShape(Shape shape, String sent, String text, IResponse r) {
        return fitsShape(shape, r) ? r : outOfStepResponse(sent, text);
    }

    private IResponse outOfStepResponse(String sent, String text) {
        outOfStep = true;
        String t = text.trim();
        return smtConfig.responseFactory.error("Out of step: the response to " + sent.trim() + " was "
                + (t.isEmpty() ? "empty" : t));
    }

    /** The index just past the response that starts at start (an atom, a string literal, a quoted
     *  symbol, or one balanced S-expression), or -1 if that response is not yet complete */
    public static int responseEnd(CharSequence s, int start) {
        int n = s.length();
        if (start >= n) return -1;
        int depth = 0;
        int i = start;
        while (i < n) {
            char c = s.charAt(i);
            if (c == '"') {
                // a string literal; "" within it is an escaped quote
                i++;
                while (true) {
                    if (i >= n) return -1;
                    if (s.charAt(i) == '"') {
                        if (i + 1 >= n) return -1; // cannot yet tell whether this is ""
                        if (s.charAt(i + 1) != '"') break;
                        i++;
                    }
                    i++;
                }
                i++;
            } else if (c == '|') {
                int close = i + 1;
                while (close < n && s.charAt(close) != '|') close++;
                if (close >= n) return -1;
                i = close + 1;
            } else if (c == '(') {
                depth++;
                i++;
            } else if (c == ')') {
                depth--;
                i++;
            } else if (depth > 0) {
                i++;
                continue;
            } else {
                // an atom: ends at whitespace or a delimiter
                int atomStart = i;
                while (i < n && !Character.isWhitespace(s.charAt(i)) && "()\";|".indexOf(s.charAt(i)) < 0) i++;
                if (i >= n) return -1; // it may continue
                // an atom that is no SMT-LIB token (e.g. bitwuzla's "[error]") starts non-SMT-LIB text,
                // which runs to the end of its line, as a reply does when not pipelining (#214)
                for (int k = atomStart; k < i; k++) {
                    char a = s.charAt(k);
                    if (!Character.isLetterOrDigit(a) && "~!@$%^&*_-+=<>.?/:#".indexOf(a) < 0) {
                        while (i < n && s.charAt(i) != '\n') i++;
                        return i >= n ? -1 : i;
                    }
                }
                return i;
            }
            if (depth <= 0) return i;
        }
        return -1;
    }

    private IResponse toResponse(Pending p, String rawText) {
        IResponse timedOut = timeLimitResponse(rawText);
        if (timedOut != null) return timedOut;
        String text = p.scrub == null ? rawText : normalizeForTesting(rawText, p.scrub);
        // Logged at once, as when not pipelining: an adapter may parse with the output redirected.
        // Line numbers in it are those of p's command, sent before the commands sent since.
        int current = linesOffset;
        boolean currentFollowsComment = followsComment;
        linesOffset = p.linesOffset;
        followsComment = p.followsComment;
        IResponse result;
        try {
            result = smtConfig.log.unheld(() -> parseResponse(text));
        } finally {
            linesOffset = current;
            followsComment = currentFollowsComment;
        }
        if (result == null) {
            return smtConfig.responseFactory.error("Could not parse response from the solver for: " + p.sent + " -- raw response: " + text);
        }
        return checkShape(p.shape, p.sent, text,
                checkImmediateExit(checkNonResponse(result, p.shape == Shape.ANY, p.sent, text)));
    }

    /** The bare symbols that are responses in themselves, including the empty response; any
     *  other answers only get-option and echo */
    private static final java.util.Set<String> SYMBOL_RESPONSES = java.util.Set.of(
            "", "success", "unsupported", "sat", "unsat", "unknown", "timeout", "memout", "incomplete");

    /** How long a solver that wrote something other than a response is given to finish exiting,
     *  before it is judged to be still running (only paid on that abnormal path) */
    private static final long NON_RESPONSE_SETTLE_MILLIS = 500;

    /** Rejects a bare symbol that cannot answer the command sent (#134), such as the first word of
     *  a crash message: an error saying the solver stopped, if it did, or else one giving the text.
     *  anySymbol says whether the command may be answered by any symbol (see Shape.ANY). */
    private IResponse checkNonResponse(IResponse result, boolean anySymbol, String sent, String raw) {
        if (anySymbol || !(result instanceof ISymbol) || SYMBOL_RESPONSES.contains(((ISymbol)result).value())) {
            return result;
        }
        if (solverProcess != null && hasStopped()) {
            if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Solver output: " + raw.trim());
            return smtConfig.responseFactory.error(SOLVER_EXITED);
        }
        return smtConfig.responseFactory.error(Parser.UNEXPECTED_RESPONSE + raw.trim());
    }

    /** Whether the solver process has exited, waiting up to NON_RESPONSE_SETTLE_MILLIS for it */
    private boolean hasStopped() {
        long deadline = System.currentTimeMillis() + NON_RESPONSE_SETTLE_MILLIS;
        while (solverProcess.isRunning(true)) {
            if (System.currentTimeMillis() >= deadline) return false;
            try {
                Thread.sleep(10);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                return false;
            }
        }
        return true;
    }

    private void resolve(Pending p, IResponse r) {
        p.response = r;
        if (checkSatStatus == p) checkSatStatus = r;
    }

    /** Gives every pending command a response once the solver's output has ended, as sending the
     *  commands one at a time would: the first gets what the solver wrote on standard error, if
     *  anything; the rest (or all) get the error for a solver that has exited. */
    private void resolveAfterEnd() {
        if (solverProcess != null) {
            try {
                unreadErrorOutput.append(solverProcess.readRemainingErrorOutput());
            } catch (IOException e) {
                // nothing more to read
            }
        }
        String err = takeErrorOutput(true);
        String extra = unread.toString().trim();
        unread.setLength(0);
        if (!extra.isEmpty()) err = err.isEmpty() ? extra : extra + "\n" + err;
        IResponse timedOut = err.isEmpty() ? null : timeLimitResponse(err);
        if (timedOut == null) timedOut = timeLimitPassedResponse();
        boolean first = true;
        Pending p;
        while ((p = pending.poll()) != null) {
            if (p.marker != null) continue;
            IResponse r;
            if (endedByTimeLimit || timedOut != null) {
                r = smtConfig.responseFactory.timeout();
            } else if (first && !err.isEmpty()) {
                r = toResponse(p, err);
            } else {
                r = smtConfig.responseFactory.error(SOLVER_EXITED);
            }
            first = false;
            resolve(p, r);
        }
    }

    /** Starts the solver process, then runs {@link #afterStart()}; a failure is reported as an error
     *  naming the executable. Adapters whose start sequence differs override this.
     *  @see org.smtlib.ISolver#start() */
    @Override
    public IResponse start() {
        recordStartupSettings();
        try {
            solverProcess.start(false);
            IResponse r = afterStart();
            if (r != null) return r;
            r = applyStartupSettings();
            if (r != null) return r;
            if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Started " + startedName());
            return smtConfig.responseFactory.success();
        } catch (Exception e) {
            return smtConfig.responseFactory.error("Failed to start process " + solverProcess.app[0] + " : " + e.getMessage());
        }
    }

    /** Records the startup values that {@link #applyStartupSettings()} restores: -q and the output channels
     *  (--out, --diag) as they are when the solver starts */
    protected void recordStartupSettings() {
        nosuccessAtStart = smtConfig.nosuccess;
        smtlibAtStart = smtConfig.smtlib;
        outAtStart = smtConfig.log.getOut();
        diagAtStart = smtConfig.log.getDiag();
        regularChannelAtStart = options.get(Utils.REGULAR_OUTPUT_CHANNEL);
        diagnosticChannelAtStart = options.get(Utils.DIAGNOSTIC_OUTPUT_CHANNEL);
    }

    /** Applies the command-line settings that correspond to SMT-LIB options, at start and again after each (reset),
     *  which returns every option to its default: -q (:print-success) and --out/--diag (the output channels), which
     *  jSMTLIB handles itself, --seed (:random-seed), which is sent, and the --set-option options, which go through
     *  set_option as the script's set-option commands do. Settings that a solver takes on its own
     *  command line (the timeouts) are not sent. An adapter overrides this where its solver differs. Returns an
     *  error if the solver rejects a setting, else null. */
    protected /*@Nullable*/ IResponse applyStartupSettings() throws IOException {
        smtConfig.nosuccess = nosuccessAtStart;
        smtConfig.smtlib = smtlibAtStart;
        smtConfig.log.setChannels(outAtStart, diagAtStart);
        restoreOption(Utils.REGULAR_OUTPUT_CHANNEL, regularChannelAtStart);
        restoreOption(Utils.DIAGNOSTIC_OUTPUT_CHANNEL, diagnosticChannelAtStart);
        IResponse r = hasSeedOption() ? sendSeed() : null;
        if (r != null) return r;
        ownQueries++; // no script lines
        try {
            return smtConfig.applySetOptions(this);
        } finally {
            ownQueries--;
        }
    }

    /** The value of {@code smtConfig.nosuccess} when the solver started */
    protected boolean nosuccessAtStart;

    /** The SMT-LIB version when the solver started: a (reset) forgets a script's :smt-lib-version */
    protected SMT.Configuration./*@Nullable*/ SMTLIB smtlibAtStart;

    /** The output channels when the solver started */
    protected java.io.PrintStream outAtStart, diagAtStart;

    /** The cached channel options when the solver started (an adapter may cache their defaults); null if none */
    protected /*@Nullable*/ IAttributeValue regularChannelAtStart, diagnosticChannelAtStart;

    private void restoreOption(String option, /*@Nullable*/ IAttributeValue value) {
        if (value == null) options.remove(option);
        else options.put(option, value);
    }

    /** The adapter's setup once the process has started; an error response stops start(), null continues */
    protected /*@Nullable*/ IResponse afterStart() throws Exception {
        return null;
    }

    /** The name in start()'s "#Started" diagnostic */
    protected String startedName() {
        return smtConfig.solvername;
    }

    /** Whether the solver has the standard :random-seed option, through which start() passes --seed;
     *  an adapter whose solver has none reports --seed ignored instead */
    protected boolean hasSeedOption() {
        return true;
    }

    /** Passes --seed, if given, as the standard :random-seed option; called from applyStartupSettings(), at start
     *  after afterStart() and after each (reset), while :print-success is true. Returns an error if the solver rejects it, else null. */
    protected /*@Nullable*/ IResponse sendSeed() throws IOException {
        if (smtConfig.seed == 0) return null;
        String reply = solverProcess.sendAndListen("(set-option :random-seed " + smtConfig.seed + ")\n").trim();
        if (reply.equals("success")) return null;
        return smtConfig.responseFactory.error("The solver rejected --seed " + smtConfig.seed + ": " + reply);
    }

    /** Reports that --seed, if given, is ignored, for an adapter whose solver has no random seed */
    protected void reportSeedIgnored() {
        if (smtConfig.seed != 0) {
            smtConfig.log.logDiag("#" + smtConfig.solvername + " has no random seed option; --seed " + smtConfig.seed + " is ignored");
        }
    }

    /** @see org.smtlib.ISolver#exit() */
    @Override
    public IResponse exit() {
        IResponse response = sendExitCommand();
        logSolverDiagnostics(true);
        solverProcess.exit();
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Ended " + smtConfig.solvername);
        solverProcess = null;
        return response;
    }


    @Override
    public IResponse echo(IStringLiteral arg) {
        return sendCommand(smtConfig.commandFactory.echo(arg));
    }

    /** Forwards a comment (a C_comment, e.g. one the command-line tool makes from the comments before a
     *  parsed command, #42) to the solver process, uniformly for every solver adapter: a comment is
     *  legal SMT-LIB input (any conforming solver must silently ignore it), and the solver's log then
     *  shows the script's comments. It has no response to wait for. */
    @Override public void comment(String comment) {
        try {
            solverProcess.sendNoListen(comment);
        } catch (IOException e) {
            if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Failed to send comment to " + smtConfig.solvername + ": " + e);
        }
    }

    /** A set-logic the solver accepts ends sat or unsat mode; one it rejects (as SMT-LIB requires
     *  outside start mode) changes nothing.
     *  @see org.smtlib.ISolver#set_logic(IPos,String) */
    @Override
    public IResponse set_logic(/*@Nullable*/ IPos pos, String logicName) {
        return sendChange(StackChange.SET_LOGIC, smtConfig.commandFactory.set_logic(smtConfig.exprFactory.symbol(logicName)));
    }

    /** @see org.smtlib.ISolver#reset() */
    @Override
    public IResponse reset() {
        checkSatStatus = null;
        checkMade = false;
        clearChanges();
        // set before sending: the reset's own response, which an adapter may make while sending it, follows -q
        smtConfig.nosuccess = nosuccessAtStart;
        IResponse r = sendCommand(smtConfig.commandFactory.reset());
        if (r.isError()) return r;
        try {
            IResponse s = applyStartupSettings();
            return s != null ? s : r;
        } catch (IOException e) {
            return sendFailure("Error writing to solver: (reset)", e);
        }
    }

    /** @see org.smtlib.ISolver#reset_assertions() */
    @Override
    public IResponse reset_assertions() {
        return sendChange(StackChange.RESET_ASSERTIONS, smtConfig.commandFactory.reset_assertions());
    }

    /** @see org.smtlib.ISolver#push(int) */
    @Override
    public IResponse push(int number) {
        if (number < 0) return negativeCount(number);
        return sendChange(StackChange.PUSH, smtConfig.commandFactory.push(smtConfig.exprFactory.numeral(number)));
    }

    /** @see org.smtlib.ISolver#pop(int) */
    @Override
    public IResponse pop(int number) {
        if (number < 0) return negativeCount(number);
        return sendChange(StackChange.POP, smtConfig.commandFactory.pop(smtConfig.exprFactory.numeral(number)));
    }

    /** The error for a negative push or pop count, which only the API can give (#174) */
    protected IResponse negativeCount(int number) {
        return smtConfig.responseFactory.error("A numeral may not be negative: " + number);
    }

    /** The error for get_value() with no terms, which only the API can give (#174) */
    protected IResponse noTerms() {
        return smtConfig.responseFactory.error(org.smtlib.command.C_get_value.NO_TERMS);
    }

    /** @see org.smtlib.ISolver#assertExpr(IExpr) */
    @Override
    public IResponse assertExpr(IExpr sexpr) {
        return sendChange(StackChange.ASSERT, smtConfig.commandFactory.assertCommand(sexpr));
    }

    /** @see org.smtlib.ISolver#check_sat()*/
    @Override
    public IResponse check_sat() {
        checkMade = true;
        clearChanges();
        checkSatStatus = sendCommand(smtConfig.commandFactory.check_sat());
        return checkSatStatus;
    }

    /** @see org.smtlib.ISolver#check_sat_assuming(IExpr...)*/
    @Override
    public IResponse check_sat_assuming(IExpr ... exprs) {
        checkMade = true;
        clearChanges();
        checkSatStatus = sendCommand(smtConfig.commandFactory.check_sat_assuming(java.util.Arrays.asList(exprs)));
        return checkSatStatus;
    }

    /** @see org.smtlib.ISolver#define_const(ICommand.Idefine_const)  */
    @Override
    public IResponse define_const(Idefine_const cmd) {
        return define_fun(cmd);
    }

    /** @see org.smtlib.ISolver#define_fun(ICommand.Idefine_fun)  */
    @Override
    public IResponse define_fun(Idefine_fun cmd) {
        return sendChange(StackChange.DEFINE_FUN, cmd);
    }

    /** @see org.smtlib.ISolver#define_fun_rec(ICommand.Idefine_fun_rec)  */
    @Override
    public IResponse define_fun_rec(Idefine_fun_rec cmd) {
        return sendChange(StackChange.DEFINE_FUN_REC, cmd);
    }

    /** @see org.smtlib.ISolver#define_funs_rec(ICommand.Idefine_funs_rec)  */
    @Override
    public IResponse define_funs_rec(Idefine_funs_rec cmd) {
        return sendChange(StackChange.DEFINE_FUN_REC, cmd);
    }

    /** @see org.smtlib.ISolver#declare_const(ICommand.Ideclare_const)  */
    @Override
    public IResponse declare_const(Ideclare_const cmd) {
        // Sent as is, so the solver's error columns match the source; an adapter whose solver lacks
        // declare-const would send the declare-fun it is sugar for (#196)
        return sendChange(StackChange.DECLARE_FUN, cmd);
    }

    /** @see org.smtlib.ISolver#declare_fun(ICommand.Ideclare_fun)  */
    @Override
    public IResponse declare_fun(Ideclare_fun cmd) {
        return sendChange(StackChange.DECLARE_FUN, cmd);
    }

    /** @see org.smtlib.ISolver#define_sort(ICommand.Idefine_sort)  */
    @Override
    public IResponse define_sort(Idefine_sort cmd){
        return sendChange(StackChange.DEFINE_SORT, cmd);
    }

    /** @see org.smtlib.ISolver#declare_sort(ICommand.Ideclare_sort)  */
    @Override
    public IResponse declare_sort(Ideclare_sort cmd) {
        return sendChange(StackChange.DECLARE_SORT, cmd);
    }

    /** @see org.smtlib.ISolver#declare_sort_parameter(ICommand.Ideclare_sort_parameter)  */
    @Override
    public IResponse declare_sort_parameter(Ideclare_sort_parameter cmd) {
        return sendChange(StackChange.DECLARE_SORT_PARAMETER, cmd);
    }

    /** @see org.smtlib.ISolver#set_option(IExpr.IKeyword,IExpr.IAttributeValue)
     *  The channel options are not sent: responses reach the user through jSMTLIB's own output,
     *  so it is jSMTLIB's output that they redirect. */
    @Override
    public IResponse set_option(IKeyword key, IAttributeValue value) {
        Utils.requireOptionValue(key, value);
        String option = key.value();
        if (Utils.REGULAR_OUTPUT_CHANNEL.equals(option)) {
            String name = value instanceof IStringLiteral s ? s.value() : Utils.STDOUT;
            try {
                smtConfig.log.setRegularOutputChannel(name);
            } catch (IOException e) {
                return smtConfig.responseFactory.error(value.pos(), "Failed to open regular output: " + e.getMessage());
            }
            options.put(option, value);
            return successOrEmpty(smtConfig);
        }
        if (Utils.DIAGNOSTIC_OUTPUT_CHANNEL.equals(option)) {
            String name = value instanceof IStringLiteral s ? s.value() : Utils.STDERR;
            try {
                smtConfig.log.setDiagnosticOutputChannel(name);
            } catch (IOException e) {
                return smtConfig.responseFactory.error(value.pos(), "Failed to open diagnostic output: " + e.getMessage());
            }
            options.put(option, value);
            return successOrEmpty(smtConfig);
        }
        return set_option_impl(key, value);
    }

    /** Override in subclasses to handle solver-specific options. Channel options are handled by set_option and never reach here.
     *  This default handles :print-success client-side (see {@link #checkPrintSuccess}):
     *  the solver process is always left with :print-success true at the wire level (see
     *  start()/sendCommand()) -- without that, we'd get no acknowledgment at all for other
     *  commands once a script turns it off -- so it is answered entirely client-side,
     *  matching the local smtConfig.nosuccess flag, and is never itself forwarded to the
     *  solver process. A subclass that overrides set_option_impl for other reasons (e.g.
     *  to also track option values locally) needs its own checkPrintSuccess call, same as
     *  it always has -- this default is only reached by a subclass that doesn't override
     *  set_option_impl at all. */
    protected IResponse set_option_impl(IKeyword key, IAttributeValue value) {
        IResponse r = checkPrintSuccess(smtConfig, key, value);
        if (r != null) return r;
        return sendCommand(smtConfig.commandFactory.set_option(key, value));
    }

    /** @see org.smtlib.ISolver#set_info(IExpr.IKeyword, IExpr.IAttributeValue)  */
    @Override
    public IResponse set_info(IKeyword key, IAttributeValue value){
        IResponse r = sendCommand(smtConfig.commandFactory.set_info(key, value));
        if (!r.isError()) smtConfig.noteSetInfo(key, value);
        return r;
    }

    // The get- commands are sent without checking their preconditions: a conforming solver reports
    // a disabled option or a wrong mode itself. An adapter whose solver answers instead overrides
    // the command to check first, in the modes where its solver answers, using the helpers below.

    /** Whether a check command has been sent since the solver was started or reset */
    private boolean checkMade = false;

    /** The kinds of command that change the assertion stack: each returns a conforming solver to
     *  assert mode, where the get- commands about the last check are errors (declare-const is
     *  declare-fun, declare-datatypes is declare-datatype, define-funs-rec is define-fun-rec), as
     *  does a set-logic that a solver accepts after a check (SMT-LIB makes that an error, but
     *  --relax may allow it) */
    public enum StackChange {
        /** declare-fun or declare-const */
        DECLARE_FUN,
        /** declare-sort */
        DECLARE_SORT,
        /** declare-sort-parameter */
        DECLARE_SORT_PARAMETER,
        /** declare-datatype or declare-datatypes */
        DECLARE_DATATYPE,
        /** define-fun or define-const */
        DEFINE_FUN,
        /** define-fun-rec or define-funs-rec */
        DEFINE_FUN_REC,
        /** define-sort */
        DEFINE_SORT,
        /** assert */
        ASSERT,
        /** push */
        PUSH,
        /** pop */
        POP,
        /** reset-assertions */
        RESET_ASSERTIONS,
        /** set-logic */
        SET_LOGIC
    }

    /** The kinds of command the solver accepted since the last check command, among those whose
     *  responses have been read */
    private final java.util.EnumSet<StackChange> changesSinceCheck = java.util.EnumSet.noneOf(StackChange.class);

    /** The pipelined commands that change the assertion stack sent since the last check command whose
     *  responses had not been read when they were recorded, with their kinds */
    private final List<Map.Entry<StackChange, Pending>> pendingChanges = new java.util.ArrayList<>();

    private void clearChanges() {
        changesSinceCheck.clear();
        pendingChanges.clear();
    }

    /** Sends a command that changes the assertion stack, recording it (see recordChange) */
    protected IResponse sendChange(StackChange kind, ICommand cmd) {
        return recordChange(kind, sendCommand(cmd));
    }

    /** Records the response to a command of the given kind that changes the assertion stack, and
     *  returns it. The command counts as a change only once its response is known not to be an
     *  error: a command the solver rejects changes nothing. */
    protected IResponse recordChange(StackChange kind, IResponse response) {
        IResponse r = response instanceof Pending p ? p.response() : response;
        if (r == null) pendingChanges.add(Map.entry(kind, (Pending)response));
        else if (!r.isError()) changesSinceCheck.add(kind);
        return response;
    }

    /** The kinds of command the solver has accepted since the last check command, after reading
     *  the responses to the pipelined commands */
    private java.util.Set<StackChange> acceptedChanges() {
        readPipelined(true);
        for (Map.Entry<StackChange, Pending> e : pendingChanges) {
            IResponse r = e.getValue().response();
            if (r != null && !r.isError()) changesSinceCheck.add(e.getKey());
        }
        pendingChanges.clear();
        return changesSinceCheck;
    }

    /** The response to the most recent check command, or null if there is none or the solver has
     *  accepted a command that changes the assertion stack since (after reading the responses to
     *  the pipelined commands): sat or unknown in SMT-LIB's sat mode, unsat in its unsat mode */
    protected /*@Nullable*/ IResponse checkStatus() {
        return acceptedChanges().isEmpty() ? checkSatStatus : null;
    }

    /** Whether the most recent check command was answered sat or unknown, with the assertion stack
     *  unchanged since: SMT-LIB's sat mode (false once the whole-run time limit has ended the solver) */
    protected boolean inSatMode() {
        if (endedByTimeLimit) return false;
        IResponse status = checkStatus();
        return smtConfig.responseFactory.sat() == status || smtConfig.responseFactory.unknown() == status;
    }

    /** Whether the most recent check command was answered unsat, with the assertion stack unchanged
     *  since: SMT-LIB's unsat mode (false once the whole-run time limit has ended the solver) */
    protected boolean inUnsatMode() {
        if (endedByTimeLimit) return false;
        return smtConfig.responseFactory.unsat() == checkStatus();
    }

    /** Returns an error response if, since a check command, the solver has accepted a command of one of
     *  the given kinds (after which the solver wrongly keeps answering the get- commands about that
     *  check, which SMT-LIB's assert mode makes errors), else null */
    protected /*@Nullable*/ IResponse requireNoChangeSinceCheck(String commandName, java.util.Set<StackChange> answeredAfter) {
        if (endedByTimeLimit) return null;
        if (checkMade && !java.util.Collections.disjoint(acceptedChanges(), answeredAfter)) {
            return smtConfig.responseFactory.error("The " + commandName
                    + " command is not valid once the assertion stack has changed since the last check command");
        }
        return null;
    }

    /** Returns an error response if the given option has not been enabled (per
     *  {@link #get_option(IKeyword)}), else null. */
    protected /*@Nullable*/ IResponse requireOptionEnabled(String commandName, String option) {
        IResponse value;
        ownQueries++;
        try {
            value = get_option(smtConfig.exprFactory.keyword(option));
        } finally {
            ownQueries--;
        }
        // If asking failed (e.g. the solver has exited), report that rather than claim the option is off
        if (value != null && value.isError()) return value;
        if (smtConfig.responseFactory.timeout() == value) return value; // the solver's whole-run limit ended it
        if (!Content.is(value, Utils.TRUE)) {
            return smtConfig.responseFactory.error("The " + commandName + " command is only valid if " + option + " has been enabled");
        }
        return null;
    }

    /** Returns an error response unless {@link #checkStatus()} is sat or unknown, else null. */
    protected /*@Nullable*/ IResponse requireSatOrUnknown(String commandName) {
        IResponse status = checkStatus();
        if (smtConfig.responseFactory.sat() != status && smtConfig.responseFactory.unknown() != status) {
            return smtConfig.responseFactory.error("The " + commandName + " command is only valid immediately after check-sat returned sat or unknown");
        }
        return null;
    }

    /** Returns an error response unless {@link #checkStatus()} is unsat, else null. */
    protected /*@Nullable*/ IResponse requireUnsat(String commandName, String afterWhat) {
        if (smtConfig.responseFactory.unsat() != checkStatus()) {
            return smtConfig.responseFactory.error("The " + commandName + " command is only valid immediately after " + afterWhat + " returned unsat");
        }
        return null;
    }

    /** True if the given raw response text is a flat outcome (empty/success/unsupported/an
     *  {@code (error ...)} s-expression) rather than a structured list — used by the
     *  get_assertions/get_value/get_assignment/get_unsat_core/get_unsat_assumptions
     *  defaults below to decide whether to delegate to {@link #parseResponse(String)} or
     *  reparse the response as the structured list they actually expect. */
    protected boolean isFlatResponse(String response) {
        String r = response.trim();
        return r.isEmpty() || r.equals("success") || r.equals("unsupported") || r.startsWith("(error");
    }

    /** @see org.smtlib.ISolver#get_assertions() */
    @Override
    public IResponse get_assertions(){
        String response = null;
        try {
            // A single read may not capture a multi-line response, so keep reading
            // (paren-balance tracked across all reads so far) until it's complete.
            String sent = translate(smtConfig.commandFactory.get_assertions());
            StringBuilder sb = new StringBuilder();
            readPipelined(true);
            sendScriptText(false, sent, "\n");
            int parens = 0;
            // Tracks whether the scan is currently inside a double-quoted string literal,
            // carried across reads (a string can in principle straddle a chunk boundary),
            // so that a '(' or ')' inside a string-sort term value doesn't desync the
            // balance count -- same in-string tracking SolverProcess.endsWith() already
            // does for exactly the same reason, just applied incrementally per chunk here
            // instead of rescanning the whole buffer from the start each time.
            boolean inString = false;
            do {
                String s = solverProcess.listen();
                for (int p = 0; p < s.length(); p++) {
                    char c = s.charAt(p);
                    if (c == '"') inString = !inString;
                    else if (!inString) {
                        if (c == '(') parens++;
                        else if (c == ')') parens--;
                    }
                }
                sb.append(s.replace('\n',' ').replace("\r",""));
            } while (parens > 0);
            logSolverDiagnostics();
            response = sb.toString();
            if (isFlatResponse(response)) return checkShape(Shape.VALUE, sent, response, checkImmediateExit(parseResponse(response)));
            List<IExpr> exprs = new Parser(smtConfig, new org.smtlib.impl.Pos.Source(response, null)).parseAssertionList();
            return smtConfig.responseFactory.get_assertions_response(exprs);
        } catch (IOException e) {
            return sendFailure("Error writing to solver:", e);
        } catch (IVisitor.VisitorException e) {
            Utils.jacocoNeverExecuted(); // a command built here prints without error
            return smtConfig.responseFactory.error("Error writing to solver: " + e);
        } catch (IParser.ParserException e) {
            return smtConfig.responseFactory.error("Unexpected output from the solver: " + response);
        }
    }

    /** Sends the raw command's text unchanged, without translation or checking, and returns the parsed
     *  reply (#173). Overridden to answer unsupported by an adapter whose solver does not read SMT-LIB. */
    public IResponse raw(org.smtlib.ext.Iraw cmd) {
        return sendCommand(cmd);
    }

    /** @see org.smtlib.ISolver#get_proof()*/
    @Override
    public IResponse get_proof(){
        return proofResponse(sendCommand(smtConfig.commandFactory.get_proof()));
    }

    /** Wraps a parsed get-proof answer as an IProofResponse; anything else (an error,
     *  unsupported) is returned unchanged. */
    protected IResponse proofResponse(IResponse r) {
        return r instanceof org.smtlib.sexpr.ISexpr
                ? smtConfig.responseFactory.get_proof_response((org.smtlib.sexpr.ISexpr)r) : r;
    }

    /** @see org.smtlib.ISolver#get_model()*/
    @Override
    public IResponse get_model(){
        return modelResponse(sendCommand(smtConfig.commandFactory.get_model()));
    }

    /** The get-model response r, without the leading symbol {@code model} if it has one: z3 4.3 to 4.7
     *  and yices2 2.6.5 (with --smt2-model-format) answer {@code (model (define-fun ...) ...)}, where
     *  SMT-LIB has the plain list {@code ((define-fun ...) ...)}. A conforming response, whose elements
     *  are all lists, is unchanged. */
    protected IResponse modelResponse(IResponse r) {
        if (r instanceof org.smtlib.sexpr.ISexpr.ISeq seq && !seq.sexprs().isEmpty()
                && seq.sexprs().get(0) instanceof ISymbol s && s.value().equals("model")) {
            return new org.smtlib.sexpr.Sexpr.Seq(new java.util.ArrayList<>(seq.sexprs().subList(1, seq.sexprs().size())));
        }
        return r;
    }

    /** The elements of a get-unsat-core reply that belong in the unsat core (all of them); an adapter whose
     *  solver's reply holds others filters them out */
    protected List<IExpr> unsatCoreElements(List<IExpr> reply) {
        return reply;
    }

    /** The elements of a get-unsat-assumptions reply that belong in the response (all of them); an adapter
     *  whose solver's reply holds others filters them out */
    protected List<IExpr> unsatAssumptionsElements(List<IExpr> reply) {
        return reply;
    }

    /** @see org.smtlib.ISolver#get_unsat_assumptions()*/
    @Override
    public IResponse get_unsat_assumptions(){
        if (endedByTimeLimit) return smtConfig.responseFactory.timeout();
        String response = null;
        try {
            readPipelined(true);
            String sent = translate(smtConfig.commandFactory.get_unsat_assumptions());
            response = sendScriptText(true, sent, "\n");
            IResponse timedOut = timeLimitResponse(response);
            if (timedOut != null) return timedOut;
            if (isFlatResponse(response)) return checkShape(Shape.VALUE, sent, response, checkImmediateExit(parseResponse(response)));
            List<IExpr> assumptions = new Parser(smtConfig, new org.smtlib.impl.Pos.Source(response, null)).parseTermList();
            return smtConfig.responseFactory.get_unsat_assumptions_response(unsatAssumptionsElements(assumptions));
        } catch (IOException e) {
            return sendFailure("Error writing to solver:", e);
        } catch (IVisitor.VisitorException e) {
            Utils.jacocoNeverExecuted(); // a command built here prints without error
            return smtConfig.responseFactory.error("Error writing to solver: " + e);
        } catch (IParser.ParserException e) {
            return smtConfig.responseFactory.error("Unexpected output from the solver: " + response);
        }
    }

    /** @see org.smtlib.ISolver#get_unsat_core()*/
    @Override
    public IResponse get_unsat_core(){
        if (endedByTimeLimit) return smtConfig.responseFactory.timeout();
        String response = null;
        try {
            readPipelined(true);
            String sent = translate(smtConfig.commandFactory.get_unsat_core());
            response = sendScriptText(true, sent, "\n");
            IResponse timedOut = timeLimitResponse(response);
            if (timedOut != null) return timedOut;
            if (isFlatResponse(response)) return checkShape(Shape.VALUE, sent, response, checkImmediateExit(parseResponse(response)));
            List<IExpr> elements = new Parser(smtConfig, new org.smtlib.impl.Pos.Source(response, null)).parseTermList();
            List<ISymbol> names = new java.util.ArrayList<>();
            for (IExpr e : unsatCoreElements(elements)) {
                if (!(e instanceof ISymbol name)) return smtConfig.responseFactory.error("Unexpected output from the solver: " + response);
                names.add(name);
            }
            return smtConfig.responseFactory.get_unsat_core_response(names);
        } catch (IOException e) {
            return sendFailure("Error writing to solver:", e);
        } catch (IVisitor.VisitorException e) {
            Utils.jacocoNeverExecuted(); // a command built here prints without error
            return smtConfig.responseFactory.error("Error writing to solver: " + e);
        } catch (IParser.ParserException e) {
            return smtConfig.responseFactory.error("Unexpected output from the solver: " + response);
        }
    }

    /** @see org.smtlib.ISolver#get_value(IExpr... )*/
    @Override
    public IResponse get_value(IExpr... terms){
        if (terms.length == 0) return noTerms();
        if (endedByTimeLimit) return smtConfig.responseFactory.timeout();
        String response = null;
        try {
            readPipelined(true);
            String sent = translate(smtConfig.commandFactory.get_value(java.util.Arrays.asList(terms)));
            response = sendScriptText(true, sent, "\n");
            IResponse timedOut = timeLimitResponse(response);
            if (timedOut != null) return timedOut;
            if (isFlatResponse(response)) return checkShape(Shape.VALUE, sent, response, checkImmediateExit(parseResponse(response)));
            List<IResponse.IPair<IExpr,IExpr>> values = new Parser(smtConfig, new org.smtlib.impl.Pos.Source(response, null)).parseValueList();
            return smtConfig.responseFactory.get_value_response(values);
        } catch (IOException e) {
            return sendFailure("Error writing to solver:", e);
        } catch (IVisitor.VisitorException e) {
            return smtConfig.responseFactory.error("Error writing to solver: " + e);
        } catch (IParser.ParserException e) {
            return smtConfig.responseFactory.error("Unexpected output from the solver: " + response);
        }
    }

    /** @see org.smtlib.ISolver#get_assignment()*/
    @Override
    public IResponse get_assignment(){
        if (endedByTimeLimit) return smtConfig.responseFactory.timeout();
        String response = null;
        try {
            readPipelined(true);
            String sent = translate(smtConfig.commandFactory.get_assignment());
            response = sendScriptText(true, sent, "\n");
            IResponse timedOut = timeLimitResponse(response);
            if (timedOut != null) return timedOut;
            if (isFlatResponse(response)) return checkShape(Shape.VALUE, sent, response, checkImmediateExit(parseResponse(response)));
            List<IResponse.IPair<ISymbol,Boolean>> assignments = new Parser(smtConfig, new org.smtlib.impl.Pos.Source(response, null)).parseAssignmentList();
            return smtConfig.responseFactory.get_assignment_response(assignments);
        } catch (IOException e) {
            return sendFailure("Error writing to solver:", e);
        } catch (IVisitor.VisitorException e) {
            Utils.jacocoNeverExecuted(); // a command built here prints without error
            return smtConfig.responseFactory.error("Error writing to solver: " + e);
        } catch (IParser.ParserException e) {
            return smtConfig.responseFactory.error("Unexpected output from the solver: " + response);
        }
    }

    /** @see org.smtlib.ISolver#get_option(IExpr.IKeyword)*/
    @Override
    public IResponse get_option(IKeyword option){
        // :print-success is answered client-side (see set_option()); the solver process
        // itself is always left at :print-success true, so asking it directly would
        // always report true regardless of the script's own nosuccess state.
        if (Content.same(option, printSuccess)) return smtConfig.nosuccess ? Utils.FALSE : Utils.TRUE;
        // :regular-output-channel and :diagnostic-output-channel are likewise answered
        // client-side once set (see set_option()): that method only redirects jSMTLIB's own
        // log streams and never forwards the command to the solver process, so forwarding
        // get-option to the solver here would just report the solver's own unchanged
        // default forever, regardless of what the script actually set. Before any
        // set-option, fall through and ask the solver (or let it error) so its own default
        // is used, matching pre-set-option behavior for every other option.
        String opt = option.value();
        if (Utils.REGULAR_OUTPUT_CHANNEL.equals(opt) || Utils.DIAGNOSTIC_OUTPUT_CHANNEL.equals(opt)) {
            IAttributeValue cached = options.get(opt);
            if (cached != null) return cached;
        }
        return sendCommand(smtConfig.commandFactory.get_option(option));
    }

    /** @see org.smtlib.ISolver#get_info(IExpr.IKeyword)*/
    @Override
    public IResponse get_info(IKeyword option){
        return sendCommand(smtConfig.commandFactory.get_info(option), false, true);
    }

    /** @see org.smtlib.ISolver#smt()*/
    @Override
    public Configuration smt() {
        return smtConfig;
    }

    /** @see org.smtlib.ISolver#checkSatStatus()*/
    @Override
    public IResponse checkSatStatus() {
        return checkStatus();
    }


    @Override
    public IResponse declare_datatype(Ideclare_datatype cmd) {
        return sendChange(StackChange.DECLARE_DATATYPE, cmd);
    }


    @Override
    public IResponse declare_datatypes(Ideclare_datatypes cmd) {
        return sendChange(StackChange.DECLARE_DATATYPE, cmd);
    }
}
