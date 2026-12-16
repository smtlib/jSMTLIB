package org.smtlib.lsp;

import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import org.smtlib.Utils;
import org.smtlib.IResponse;
import org.smtlib.Log;
import org.smtlib.SMT;

import java.io.OutputStream;
import java.io.PrintStream;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/**
 * The server's configuration: jSMTLIB command-line arguments, from three layers joined in order and read as
 * one command line (see USERGUIDE.md): the server's own command line, the client's
 * initializationOptions.args, and the client setting jsmtlib.args.
 */
public final class ServerConfiguration {

    /** A configuration that jSMTLIB or the server does not accept */
    public static final class ConfigurationException extends Exception {
        private static final long serialVersionUID = 1L;

        public ConfigurationException(String message) {
            super(message);
        }
    }

    private static final String CAPTURED = "the server captures all output for the editor";
    private static final String OWN = "it is an option of the server itself, not configuration";

    /** Options that have no meaning in the server, with the reason */
    private static final Map<String, String> REJECTED = Map.of(
            "--text", "the document being edited is the input",
            "--out", CAPTURED,
            "--diag", CAPTURED,
            "--help", OWN,
            "-h", OWN,
            "--version", OWN);

    private volatile List<String> launchArgs = List.of();
    private volatile List<String> initArgs = List.of();
    private volatile List<String> settingsArgs = List.of();

    public synchronized void setLaunchArgs(List<String> args) throws ConfigurationException {
        check(join(args, initArgs, settingsArgs));
        launchArgs = List.copyOf(args);
    }

    public synchronized void setInitArgs(List<String> args) throws ConfigurationException {
        check(join(launchArgs, args, settingsArgs));
        initArgs = List.copyOf(args);
    }

    public synchronized void setSettingsArgs(List<String> args) throws ConfigurationException {
        check(join(launchArgs, initArgs, args));
        settingsArgs = List.copyOf(args);
    }

    /**
     * The options the server accepts (jSMTLIB's options but those it rejects), each with its names, kind
     * of value, whether it may be repeated, argument placeholder, description, and value in the effective
     * configuration (null if unset): for jsmtlib.describeOptions, from which an editor can build a
     * settings page and write it back as an argument list
     */
    public List<java.util.Map<String, Object>> describeOptions() {
        SMT smt = new SMT();
        try {
            configure(smt, args(List.of()), null);
        } catch (ConfigurationException e) {
            Utils.jacocoNeverExecuted();   // the configuration was checked when it was set
            // not reached: the configuration was checked when set; the values are then the defaults
        }
        List<java.util.Map<String, Object>> list = new ArrayList<>();
        for (SMT.Option o : SMT.options()) {
            if (REJECTED.containsKey(o.name())) continue;
            java.util.Map<String, Object> m = new java.util.LinkedHashMap<>();
            m.put("name", o.name());
            m.put("shortName", o.shortName());
            m.put("kind", o.kind().name().toLowerCase(java.util.Locale.ROOT));
            m.put("repeatable", o.repeatable());
            m.put("argument", o.argSpec());
            m.put("description", String.join(" ", o.description()));
            m.put("value", o.valueIn(smt.smtConfig));
            list.add(m);
        }
        return list;
    }

    /** The solver the effective configuration names (for display) */
    public String solverName() {
        SMT smt = new SMT();
        try {
            configure(smt, args(List.of()), null);
        } catch (ConfigurationException e) {
            Utils.jacocoNeverExecuted();   // the configuration was checked when it was set
            return "solver";   // not reached: the configuration was checked when set
        }
        return smt.smtConfig.solvername;
    }

    /** The effective arguments, followed by the given extra ones */
    public List<String> args(List<String> extra) {
        return join(launchArgs, initArgs, settingsArgs, extra);
    }

    @SafeVarargs
    private static List<String> join(List<String>... layers) {
        List<String> all = new ArrayList<>();
        for (List<String> l : layers) all.addAll(l);
        return all;
    }

    /** Throws if the arguments are not an acceptable configuration */
    public static void check(List<String> args) throws ConfigurationException {
        configure(new SMT(), args, null);
    }

    /**
     * Applies the arguments to the given SMT object as its command line, with all its output captured: the
     * text output is discarded and log messages go only to the given listener (none if null). Throws if
     * the arguments are not acceptable.
     */
    public static void configure(SMT smt, List<String> args, Log.IListener listener) throws ConfigurationException {
        for (String a : args) {
            String reason = REJECTED.get(a);
            if (reason != null) {
                throw new ConfigurationException("The " + a + " option cannot be used in the language server: " + reason);
            }
        }
        SMT.Configuration c = smt.smtConfig;
        PrintStream sink = new PrintStream(OutputStream.nullOutputStream());
        c.stdout = sink;
        c.stderr = sink;
        c.log.setChannels(sink, sink);
        c.log.clearListeners();
        FirstError errors = new FirstError();
        c.log.addListener(errors);
        int r = smt.processCommandLine(args.toArray(String[]::new), c);
        c.log.removeListener(errors);
        if (r != 0) {
            throw new ConfigurationException(errors.first != null ? errors.first
                    : "Invalid jSMTLIB options: " + String.join(" ", args));
        }
        if (c.files != null && !c.files.isEmpty()) {
            throw new ConfigurationException("File arguments cannot be used in the language server"
                    + " (the document being edited is the input): " + String.join(" ", c.files));
        }
        // a line that begins a command ends a command left unclosed while typing (#263)
        c.recoverAtCommandStart = true;
        if (listener != null) c.log.addListener(listener);
    }

    /**
     * The argument list in a JSON configuration value: an object with an "args" array of strings, possibly
     * inside a "jsmtlib" member (the form of workspace settings). Returns null if there is none.
     */
    public static List<String> argsFrom(Object json) throws ConfigurationException {
        if (!(json instanceof JsonObject obj)) return null;
        if (obj.get("jsmtlib") instanceof JsonObject section) obj = section;
        JsonElement a = obj.get("args");
        if (a == null || a.isJsonNull()) return null;
        if (!(a instanceof JsonArray array)) {
            throw new ConfigurationException("jsmtlib.args must be an array of strings: " + a);
        }
        List<String> args = new ArrayList<>();
        for (JsonElement e : array) {
            if (!e.isJsonPrimitive() || !e.getAsJsonPrimitive().isString()) {
                throw new ConfigurationException("jsmtlib.args must be an array of strings: " + a);
            }
            args.add(e.getAsString());
        }
        return args;
    }

    /**
     * The most sessions to keep, from a JSON configuration value: its "maxSessions" member (perhaps inside
     * a "jsmtlib" member); null if there is none
     */
    public static Integer maxSessionsFrom(Object json) throws ConfigurationException {
        if (!(json instanceof JsonObject obj)) return null;
        if (obj.get("jsmtlib") instanceof JsonObject section) obj = section;
        JsonElement m = obj.get("maxSessions");
        if (m == null || m.isJsonNull()) return null;
        try {
            if (m.isJsonPrimitive() && m.getAsJsonPrimitive().isNumber()) {
                double d = m.getAsDouble();
                if (d >= 0 && d == Math.rint(d) && d <= Integer.MAX_VALUE) return (int) d;
            }
        } catch (NumberFormatException e) {
            Utils.jacocoNeverExecuted();   // a JSON number reads as a double
            // reported below
        }
        throw new ConfigurationException("jsmtlib.maxSessions must be a non-negative integer: " + m);
    }

    /** Keeps the first error message logged */
    private static final class FirstError extends LogAdapter {
        String first;

        @Override
        public void logError(String msg) {
            Utils.jacocoNeverExecuted();   // option errors are reported as error responses (the overload below)
            if (first == null) first = msg;
        }

        @Override
        public void logError(IResponse.IError result) {
            if (first == null) first = result.errorMsg();
        }
    }
}
