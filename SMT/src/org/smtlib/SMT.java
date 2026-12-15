/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.io.*;
import java.lang.reflect.Constructor;
import java.lang.reflect.InvocationTargetException;
import java.net.URL;
import java.security.CodeSource;
import java.util.*;

import org.smtlib.IExpr.IKeyword;
import org.smtlib.IParser.AbortInputException;
import org.smtlib.IParser.ParserException;

//import checkers.javari.quals.Mutable; NonNull

/** This is the main class for the SMT-LIB tool. 
 * The tool is invoked as a command-line tool by running main within org.smtlib.SMT.
 * The tool can also be invoked programmatically by calling exec() in a new instance of
 * the SMT class, created with the default constructor.  Separate instances of SMT objects
 * can be run independently and in parallel.  They are thread-safe (though they all may write
 * to the same standard and error output streams).
 * <P>
 * To extend this tool, e.g. to use it with other factory objects for a different implementation,
 * or to add configuration options:
 * <UL>
 * <LI> Create subclasses of SMT, SMT.Configuration
 * <LI> The SMT' should set a new object of type SMT.Configuration' in its constructor
 * <LI> SMT' can override parseCommandLine, help, usage
 * <LI> Create a new main method; the new main should also instantiate the derived SMT and call exec on it 
 * <LI> SMT.Configuration' can have new options added; it can also instantiate different object factories
 * <LI> SMT.Configuration' can also instantiate a derived Utils or Log object
 * </UL>
 * Known rough edges in the above: parseCommandLine, help, and usage are not easy to
 * extend as-is, and replacing the SymbolTable or SolverProcess, or introducing
 * interfaces for Log/Utils, isn't supported by any of the extension points above.
 */
public class SMT {
    /** Creates an SMT application object with a default configuration */
    public SMT() {}

//    public SMT() {
//        this(Utils.SMTLIB_VERSION_CURRENT);
//    }
//    
//    public SMT(String version) {
//        Configuration.smtlib = version;
//    }

    /** Marker interface for configuration objects; reserved for future extension. */
    static public interface IConfiguration {}

    /** The configuration object holds the values of all of the current options (e.g. command-line
     * settings); it also holds factory objects that are used to create objects for the particular
     * concrete syntax being used; it also holds a few internal state values
     */
    static public class Configuration implements Cloneable, IConfiguration {
        /* If you want to add an option to the configuration:
         * - add a field here
         * - edit the copy constructor
         * - edit processCommand to be able to set the value from the commandline
         * - edit the help/usage messages
         * - in the plugin, edit Preferences:
         *         add a key
         *         add a preference object
         *         add a preference widget to the right PrferenceWidget array
         *         edit extractOptions
         */

        // javac's this-escape lint: 'this' goes to the factories, Printer and Utils before a subclass of
        // Configuration is initialized. Not a problem: they only store it, calling none of its methods (#201
        // moved Utils' version checks to where options are used). Configuration stays open to subclassing
        // (e.g. to override readProperties).
        /** Creates a default configuration, initialized from org.smtlib.impl */
        @SuppressWarnings("this-escape")
        public Configuration() {
            // Initialize all the factories to use the concrete implementations in
            // the app package
            // TODO - this hard-codes the concrete syntax to be the syntax defined in
            // package org.smtlib.impl ; we should generalize this, allowing the package
            // to be specified on the command-line and the appropriate initFactories
            // method called by reflection
            org.smtlib.impl.Factory.initFactories(this);
            org.smtlib.sexpr.Factory.initFactories(this);
        }

        /** Makes an independent copy of the configuration: a shallow, reference-copying
         *  field-for-field clone (via {@code super.clone()}) is not enough on its own, since
         *  several fields are mutable containers or hold a back-reference to this
         *  Configuration -- left reference-copied, mutating one of those through the clone
         *  would silently mutate the original too, contradicting this class's own "Separate
         *  instances of SMT objects can be run independently and in parallel" design goal
         *  (see the class Javadoc). commands/reservedWords/reservedWordsNotCommands/utils/log
         *  are each given their own fresh copy below for exactly this reason. The clone's log
         *  has its own channels but delivers to the original's listeners (see Log.listenLike). */
        public Configuration clone() throws CloneNotSupportedException {
            Configuration c = (Configuration)super.clone();
            //c.commandExtensionPrefixes = Array.copy(commandExtensionPrefixes);
            c.commands = new HashMap<String,Class<? extends ICommand>>();
            c.commands.putAll(commands);
            c.log = new Log(c);
            c.log.setChannels(log.getOut(), log.getDiag());
            c.log.listenLike(log);
            c.reservedWords = new HashSet<String>();
            c.reservedWords.addAll(reservedWords);
            c.reservedWordsNotCommands = new HashSet<String>();
            c.reservedWordsNotCommands.addAll(reservedWordsNotCommands);
            c.reservedSince = new HashMap<String,SMTLIB>(reservedSince);
            c.utils = new Utils(c);
            return c;
        }

        /** A list of reserved words that are not commands */
        public Set<String> reservedWordsNotCommands = new HashSet<String>();

        /** A list of all reserved words */
        public Set<String> reservedWords = new HashSet<String>();

        /** The version in which a reserved word became reserved, for those not reserved in V2.0 */
        public Map<String,SMTLIB> reservedSince = new HashMap<String,SMTLIB>();

        /** True if the word is reserved in the configured SMT-LIB version; with --relax, command names are not */
        public boolean isReservedWord(String word) {
            if (!(relax ? reservedWordsNotCommands : reservedWords).contains(word)) return false;
            SMTLIB since = reservedSince.get(word);
            return since == null || atLeastVersion(since);
        }

        /** True if the string, as the value of a symbol (without enclosing bars), is a legal symbol in the
         *  configured SMT-LIB version: not a reserved word (|let| is the same symbol as let), without | or \,
         *  and of printable and white-space characters only, those beyond ASCII only from V2.5 on */
        public boolean isOKSymbol(String value) {
            if (isReservedWord(value)) return false;
            for (int i = 0; i < value.length(); i++) {
                char c = value.charAt(i);
                if (c == '|' || c == '\\' || !isOKChar(c)) return false;
            }
            return true;
        }

        /** True if the string (including the colon) is a legal keyword: a colon followed by a simple symbol,
         *  that is, letters, digits and the characters {@code ~!@$%^&*_-+=<>.?/}, not starting with a digit
         *  and not a reserved word. The standard's example :56 contradicts this (#185). */
        public boolean isOKKeyword(String value) {
            return org.smtlib.impl.SMTExpr.Keyword.isSimpleKeyword(value) && !isReservedWord(value.substring(1));
        }

        /** True if the string, as the (unescaped) value of a string literal, is legal in the configured
         *  SMT-LIB version: printable and white-space characters only, those beyond ASCII only from V2.5 on */
        public boolean isOKString(String value) {
            for (int i = 0; i < value.length(); i++) {
                if (!isOKChar(value.charAt(i))) return false;
            }
            return true;
        }

        /** True if c is a printable or white-space character, or one beyond ASCII from V2.5 on */
        private boolean isOKChar(char c) {
            if ((c >= ' ' && c <= '~') || c == '\t' || c == '\n' || c == '\r') return true;
            return c >= 128 && atLeastVersion(SMTLIB.V25);
        }

        /** The version of SMT-LIB to be supported; null means the default (most recent version) */
        public /*@Nullable*/ SMTLIB smtlib = null;
        /** Enumeration of the supported SMT-LIB versions, in declaration order from oldest to newest. */
        public static enum SMTLIB {
            /** SMT-LIB version 2.0. */
            V20("V2.0"),
            /** SMT-LIB version 2.5. */
            V25("V2.5"),
            /** SMT-LIB version 2.6. */
            V26("V2.6"),
            /** SMT-LIB version 2.7. */
            V27("V2.7");
            /** The canonical string identifier for this version (e.g. {@code "V2.6"}). */
            public String id;
            private SMTLIB(String id) { this.id = id; }
            @Override public String toString() { return id; }
            /** Returns the SMTLIB constant whose id equals the given string, or null if none matches. */
            public static SMTLIB find(String id) { for (SMTLIB e: SMTLIB.values()) { if (e.id.equals(id)) return e; } return null; }
        }

        /** After a solver accepts {@code (set-info :smt-lib-version v)}: makes v the configured version; an unknown
         *  version is warned about and the newest is used. Other set-info attributes change nothing. */
        public void noteSetInfo(IKeyword key, IAttributeValue value) {
            if (!Content.same(Utils.SMTLIB_VERSION, key) || !(value instanceof IExpr.IDecimal)) return;
            String v = value.toString();
            smtlib = SMTLIB.find("V" + v);
            if (smtlib == null) {
                SMTLIB[] all = SMTLIB.values();
                log.logWarning(value.pos(), "SMT-LIB version " + v + " is not one jSMTLIB knows; using " + all[all.length-1]);
            }
        }

        /** Returns the configured version, defaulting to the highest declared version when smtlib is null or unrecognized. */
        private SMTLIB currentVersion() {
            SMTLIB[] values = SMTLIB.values();
            SMTLIB latest = values[values.length - 1];
            return smtlib == null ? latest : smtlib;
        }

        /** Returns true if the configured version equals the given version. */
        public boolean isVersion(SMTLIB version) {
            return currentVersion() == version;
        }

        /** Returns true if the configured version is at least the given version.
         *  Uses enum declaration order: V20 &lt; V25 &lt; V26 &lt; V27. */
        public boolean atLeastVersion(SMTLIB version) {
            return version.ordinal() <= currentVersion().ordinal();
        }

        /** True to emit diagnostic output through the SMT-LIB diagnostic channel */
        public int verbose = 0;

        /** The soft, per-query timeout, in seconds (fractional allowed), set via -t/--timeout;
         *  &lt;=0 means no timeout. See {@link #timeoutTotal} for the whole-run counterpart.
         *  jSMTLIB expresses both values in seconds regardless of solver; each solver adapter
         *  translates them into whatever unit, flag, and scope (per-query vs. whole-run) that
         *  solver's own binary actually supports -- see the per-adapter comments where
         *  timeout/timeoutTotal are read. */
        public double timeout = -1; // seconds, <=0 means infinity

        /** The whole-run (solver-process-lifetime) timeout, in seconds (fractional allowed),
         *  set via -T/--timeout-total; &lt;=0 means no timeout. See {@link #timeout} for the
         *  per-query counterpart and the general unit/translation note there. */
        public double timeoutTotal = -1; // seconds, <=0 means infinity

        /** This field is set from the command-line and sets the initial state of the :print-success option
         * within a solver. */
        public boolean nosuccess = false;

        /** If true, command processing in a solver aborts on the first error
         */
        public boolean abort = false;

        /** True if the application is to echo commands as it executes them; only applies in interactiveMode mode */
        public boolean echo = false;

        /** How --print prints the input, which it parses and type-checks without a solver process,
         *  printing each command in place of its response */
        public enum PrintMode {
            /** canonical, by the default printer: single spacing, one command per line, no comments */ PRETTY,
            /** exactly as in the source: all white space and comments */ ALL,
            /** from the source, single-spaced, with comments */ COMMENTS,
            /** from the source, single-spaced, without comments */ NOTRIVIA;

            /** The mode's command-line word */
            public String word() { return name().toLowerCase(java.util.Locale.ROOT); }
        }

        /** The --print mode, or null if commands are executed */
        public /*@Nullable*/ PrintMode print = null;

        /** The line width for --print comments and notrivia; 0 means unlimited */
        public int printWidth = org.smtlib.sexpr.SourcePrinter.DEFAULT_WIDTH;

        /** The indentation step for --print comments and notrivia */
        public int printIndent = org.smtlib.sexpr.SourcePrinter.DEFAULT_INDENT;

        /** If true, commands are sent to the solver without waiting for each response where that is
         *  possible (AbstractSolver.sendPipelined), and the responses are read as they arrive: by the
         *  command-line tool for file or --text input (--pipeline), and by IScript.execute
         *  (AbstractSolver.executePipelined) */
        public boolean pipeline = false;

        /** If true, each command is checked as the test solver checks it -- TypeChecker.validate, then a
         *  test solver run alongside (TypecheckShadow) -- before it goes to a real solver (--typecheck);
         *  the test solver's commands are always checked (#264) */
        public boolean typecheck = false;

        /** Whether commands for the given solver are checked by TypeChecker.validate before they are sent */
        public boolean validates(ISolver solver) {
            return typecheck || solver instanceof org.smtlib.solvers.Solver_test;
        }

        /** The solver to use */
        /*@Nullable*/ public String solvername = null;

        /** The path to the executable for the solver to use */
        /*@Nullable*/ public String executable = null;

        /** The file to which to write the communication, for debugging or reference; null means default */
        /*@Nullable*/ public String logfile = null;

        /** The files of SMT-LIB commands to process; if null or empty then the standard input is used.
         *  Each file is processed separately, with its own solver, starting from the command-line settings. */
        /*@Nullable*/ public List<String> files = new LinkedList<String>();

        /** A string containing the SMT-LIB commands to use; if null the given file is used; if non-null
         * this text is used instead of the content of the file.
         * A typical use is when the SMT text is generated rather than read.
         */
        /*@Nullable*/ public String text = null;

        /** If true, then the position of an error or warning is not shown */
        public boolean noshow = false;

        /** If non-zero, a seed to pass to the solver to initialize its random number generator (--seed, non-negative) */
        public int seed = 0;

        /** The arguments of --set-option (a keyword and a value), in command-line order */
        public List<String> setOptionTexts = new ArrayList<>();

        /** --set-option's arguments as set-option commands, parsed once the command line is read; sent to the
         *  solver at start and after each (reset) (see {@link #applySetOptions}) */
        public List<ICommand.Iset_option> setOptions = new ArrayList<>();

        /** Sends the --set-option options to the solver, in order; returns an error naming the first one it
         *  rejects, else null. One it does not support is reported on the diagnostic output. */
        public /*@Nullable*/ IResponse applySetOptions(ISolver solver) {
            for (int k = 0; k < setOptions.size(); k++) {
                IResponse r = setOptions.get(k).execute(solver);
                if (responseFactory.unsupported() == r) {
                    log.logDiag("#" + solvername + " does not support --set-option '" + setOptionTexts.get(k) + "'");
                } else if (r.isError()) {
                    return responseFactory.error("The solver rejected --set-option '" + setOptionTexts.get(k) + "': "
                            + ((IResponse.IError)r).errorMsg());
                }
            }
            return null;
        }

        /** If non-null, the file name (or 'stdout'/'stderr') to use for regular output. */
        /*@Nullable*/ public String out = null;
        /** If non-null, the file name (or 'stdout'/'stderr') to use for diagnostic output. */
        /*@Nullable*/ public String diag = null;

        // javac's this-escape lint: Log's constructor only stores 'this', so a subclass's state is not read early
        /** The log to use for regular, error, and diagnostic output */
        @SuppressWarnings("this-escape")
        public /*@NonNull*/ Log log = new Log(this);

        /** Properties loaded from the jsmtlib.properties file(s); see {@link #readProperties()}. */
        public Properties props;

        /** The PrintStream that "stdout" resolves to for this instance.
         *  Defaults to System.out; in-process callers (e.g. JUnit tests) set this
         *  to a per-test stream so that set_option(:regular-output-channel "stdout")
         *  does not escape the capture. */
        public /*@NonNull*/ java.io.PrintStream stdout = System.out;

        /** The PrintStream that "stderr" resolves to for this instance.
         *  Defaults to System.err; in-process callers (e.g. JUnit tests) set this
         *  to a per-test stream so that set_option(:diagnostic-output-channel "stderr")
         *  does not escape the capture. */
        public /*@NonNull*/ java.io.PrintStream stderr = System.err;

        /** The utils object to use for utility methods; set by the constructor (Factory.initFactories) */
        public /*@NonNull*/ Utils utils;

        /** When true, allows some convenience relaxations of the SMTLIB standard; when
         *  false, the standard is strictly enforced.
         */
        public boolean relax = false;

        /** Whether a command that fails still defines the :named labels in it, as SMT-LIB 4.1.6's
         *  reading of a command as a sequence of label definitions implies and most solvers do. False:
         *  a failed command leaves the state unchanged, so it can be corrected and resubmitted (#246).
         *  Applied by {@link SymbolTable#endCommandScope}. */
        public boolean failedCommandDefinesLabels = false;

        /** When true, a solver's raw response text is scrubbed of known non-deterministic
         *  content (elapsed-time figures, memory usage) before being parsed, replacing each
         *  with a fixed placeholder (e.g. TIME, VALUE) so that otherwise-identical output is
         *  byte-for-byte reproducible across runs and machines. Off by default -- this is a
         *  testing aid, not a normal end-user option. Currently applied only within
         *  {@link AbstractSolver#get_info(IExpr.IKeyword)}, the one place this instability
         *  has actually been observed (cvc5's :all-statistics response, and :memory/
         *  :max-memory figures on several solvers). */
        public boolean testing = false;

        /** An array of fully-qualified class name prefixes; a command name (with hyphen
         * replaced by underscore) is appended to the prefix to obtain a fully-qualified class name that
         * implements the command.
         */
        public String[] commandExtensionPrefixes = { "org.smtlib.command.C_","org.smtlib.ext.C_"};
        /** The prefixes used for command classes when {@code relax} is off: standard commands only. */
        public String[] strictCommandExtensionPrefixes = { "org.smtlib.command.C_" };

        /** The path on which to find logic and theory definitions */
        public /*@Nullable*/ String logicPath = null;

        /** The prompt to use when needing new input from the user in an interactive mode. */
        public /*@NonNull*/ String prompt = "> ";
        /** The prompt to use when in the middle of a command */
        public /*@NonNull*/ String prompt2 = "...> ";

        /** The factory to use to create ISort objects */
        public ISort.IFactory sortFactory;
        /** The factory to use to create IResponse objects */
        public IResponse.IFactory responseFactory;
        /** The factory to use to create IExpr objects */
        public IExpr.IFactory exprFactory;
        /** The factory to use to create ICommand objects */
        public ICommand.IFactory commandFactory;
        /** The factory to use to create IParser, IPos, ISource objects */
        public IParser.IFactory smtFactory;

        /** The default printer used to convert AST objects to strings for output. */
        public /*@LazyNonNull*/IPrinter defaultPrinter = null;

        /** Initial capacity in characters for the input reader's internal buffer. */
        public int initialInputBufferSize = 1000000;

        /** Maps a command name to the class implementing the command: the commands a user of the
         *  library registers (see the User Guide on adding a command), and those the default
         *  commandFinder has already found. The default commandFinder consults it first, with or
         *  without --relax. */
        public Map<String,Class<? extends ICommand>> commands = new HashMap<String,Class<? extends ICommand>>();
        /** Returns the class implementing the command of a given name, or null if there is none.
         * The default looks first in the commands map above; otherwise it replaces each - in the
         * name by _ and appends the result to each element of commandExtensionPrefixes (with
         * --relax) or of strictCommandExtensionPrefixes (without), using the first such class that
         * exists, which it adds to the commands map. Because that map is kept, a command found
         * with --relax is found later without it: a command meant only for --relax checks relax
         * in its own parse method, as those of org.smtlib.ext do.
         */
        public /*@Nullable*/ ICommand.IFinder commandFinder = new ICommand.IFinder() {
            @Override
            public Class<? extends ICommand> findCommand(String name) {
                Class<? extends ICommand> clazz = commands.get(name);
                if (clazz != null) return clazz;
                for (String prefix: relax ? commandExtensionPrefixes : strictCommandExtensionPrefixes ) {
                    String className = prefix + name.replace('-','_');
                    try {
                        Class<?> clazzz = Class.forName(className);
                        if (clazzz == null) { // This won't happen - exception is thrown instead
                            Utils.jacocoNeverExecuted(); continue;
                        }
                        if (!ICommand.class.isAssignableFrom(clazzz)) { // Check that the returned class is an ICommand -- implementation bug if it is not
                            Utils.jacocoNeverExecuted(); // This branch only occurs if there is a bug in writing a derived command class.
                            log.logDiag("Command " + className + " is supposed to inherit from " + ICommand.class);
                            continue;
                        }
                        @SuppressWarnings("unchecked")
                        Class<? extends ICommand> cl = (Class<? extends ICommand>)clazzz; // Check for this - implementation may be wrong
                        commands.put(name, cl);
                        return cl;
                    } catch (ClassNotFoundException e) {
                        continue;
                    }
                }
                return null;
            }
        };


        // These should not be set by the user - they hold internal state - they are public because
        // they need to be seen in other packages of this tool


        /** This variable records whether we are reading from standard input,
         * in which case the input text is usually already present.  
         * If this field is true, then we prompt when we need additional
         * input and we do not need to echo back an invalid command.
         */
        public boolean interactive = false;

        /** Encodes an aspect of current parser state so that we know what kind of prompt to use. */
        public boolean topLevel = true;

        /** If true, the parser gives each node of a parsed command its own tokens and child nodes, and
         *  keeps input that does not parse in an ErrorCommand, so the input can be reprinted exactly
         *  (sexpr.SourcePrinter, #92); each token's leading white space and comments are kept either way.
         *  Off by default, as it costs memory; the command-line tool sets it for --print */
        public boolean sourceTokens = false;

        /** If true (the LSP sets it), a line inside a command that begins with '(' and a command name
         *  starts a new command, and the unfinished command is reported as not closed (#263). Not
         *  SMT-LIB's reading, in which (check-sat) is also a term, so off by default. */
        public boolean recoverAtCommandStart = false;

        /** Reports a properties file that exists but could not be read; reading goes on without it */
        private void reportPropertiesError(String path, Exception e) {
            String reason = String.valueOf(e.getMessage());
            // A FileNotFoundException's message starts with the file's (platform-separator) path
            if (reason.replace('\\', '/').startsWith(path)) reason = reason.substring(path.length()).trim();
            log.logDiag("Error reading properties file " + path + ": " + reason);
        }

        /** Reads and returns the properties file for the application, merging in this order
         *  (each later source overriding matching keys from earlier ones):
         *  1. The Utils.PROPS_FILE resource embedded inside the jar this code is actually
         *     running from, identified via this class's own code source rather than a hardcoded
         *     jar filename -- so it works no matter what that jar is actually named (a renamed
         *     release artifact, a fat/shaded jar, a fork's build). If not running from a jar at
         *     all (e.g. exploded .class files on the classpath, as in a debugger or test run),
         *     falls back to a plain classpath resource lookup instead. See issue #35.
         *  2. A Utils.PROPS_FILE file that is a sibling of that same jar -- again identified via
         *     the code source, not a hardcoded filename -- letting a deployment override the
         *     jar's own bundled defaults without repackaging it.
         *  3. Utils.PROPS_FILE in the user's home directory.
         *  4. Utils.PROPS_FILE in the current working directory.
         */
        public Properties readProperties() {
            Properties p = new Properties();
            File f;

            // Identify the jar (or classes directory) this code is actually running from.
            // getCodeSource().getLocation() is the standard JDK idiom for this; wrapped
            // defensively since a SecurityManager or an unusual classloader could leave it null
            // or throw, in which case both jar-relative lookups below are simply skipped.
            File codeSourceFile = null;
            try {
                CodeSource cs = Configuration.class.getProtectionDomain().getCodeSource();
                if (cs != null && cs.getLocation() != null) {
                    codeSourceFile = new File(cs.getLocation().toURI());
                }
            } catch (Exception e) {
                // codeSourceFile stays null; both steps below degrade to their fallbacks.
            }
            boolean runningFromJar = codeSourceFile != null && codeSourceFile.isFile();

            // (1) The properties resource embedded inside this specific jar.
            boolean loadedFromOwnJar = false;
            if (runningFromJar) {
                try {
                    URL jarEntryUrl = java.net.URI.create("jar:" + codeSourceFile.toURI().toURL() + "!/" + Utils.PROPS_FILE).toURL();
                    // Must use url.openStream(), not new File(url.getFile()), because jar: URLs
                    // are not valid filesystem paths and FileReader would throw FileNotFoundException.
                    try (Reader rdr = new InputStreamReader(jarEntryUrl.openStream())) {
                        if (verbose > 0) log.logDiag("#reading properties (own jar) from " + jarEntryUrl);
                        p.load(rdr);
                        loadedFromOwnJar = true;
                    }
                } catch (IOException|IllegalArgumentException e) {
                    // No such entry in this jar -- nothing to load from this source.
                }
            }
            if (!loadedFromOwnJar) {
                // Not running from a jar (or it has no embedded properties resource): fall back
                // to a generic classpath resource lookup, which still finds it if it's present
                // as a loose classpath resource (e.g. exploded .class files during development).
                URL url = ClassLoader.getSystemResource(Utils.PROPS_FILE);
                if (url != null) {
                    try (Reader rdr = new InputStreamReader(url.openStream())) {
                        if (verbose > 0) log.logDiag("#reading properties (class path) from " + url);
                        p.load(rdr);
                    } catch (IOException|IllegalArgumentException e) {
                        reportPropertiesError(url.toString(), e);
                    }
                }
            }

            // (2) A properties file that is a sibling of that same jar, whatever it is named.
            if (runningFromJar) {
                f = new File(codeSourceFile.getParentFile(), Utils.PROPS_FILE);
                if (f.isFile()) {
                    try (FileReader rdr = new FileReader(f);) {
                        // f.toString() renders with the platform's native separator (backslash on
                        // Windows), but this diagnostic is compared verbatim against a golden file
                        // that always uses forward slashes (see ScriptTests/runscript's $INSTALL
                        // substitution) -- normalize so the message matches on every platform.
                        if (verbose > 0) log.logDiag("#reading properties (jar sibling) from " + f.getPath().replace('\\', '/'));
                        p.load(rdr);
                    } catch (IOException|IllegalArgumentException e) {
                        reportPropertiesError(f.getPath().replace('\\', '/'), e);
                    }
                }
            }
            // Find and read file from user's home directory
            String home = System.getProperty("user.home");
            f = new File(home,Utils.PROPS_FILE);
            if (f.isFile()) {
                try (FileReader rdr = new FileReader(f);) {
                    if (verbose > 0) log.logDiag("#reading properties (user home) from " + f.getPath().replace('\\', '/'));
                    p.load(rdr);
                } catch (IOException|IllegalArgumentException e) {
                    reportPropertiesError(f.getPath().replace('\\', '/'), e);
                }
            }
            // Find and read file in current working directory
            f = new File(Utils.PROPS_FILE);
            if (f.isFile()) {
                try (FileReader rdr = new FileReader(f);) {
                    if (verbose > 0) log.logDiag("#reading properties (current dir) from " + f.getPath().replace('\\', '/'));
                    p.load(rdr);
                } catch (IOException|IllegalArgumentException e) {
                    reportPropertiesError(f.getPath().replace('\\', '/'), e);
                }
            }
            return p;
        }

        /** Resolves the given solver name and executable to a concrete {@link ISolver} adapter
         *  instance, applying the same name/executable/adapter resolution jsmtlib.properties
         *  supports as {@link SMT#startSolver} -- platform-specific {@code .adapter}/{@code .exec}
         *  overrides checked before their bare counterparts, the {@code Solver_<name>} naming
         *  convention, the z3-specific {@code Solver_z3_recent} fallback for an unrecognized
         *  z3 variant, the generic {@code Solver_smt} fallback, the {@code "test"} pseudo-solver
         *  special case, and {@code %exec%} command-array placeholder substitution -- but, unlike
         *  {@code startSolver}, this method does not start the solver and does not do any
         *  CLI-flavored {@code error()}/{@code usage()} reporting: any resolution or construction
         *  failure is reported as a thrown {@link ISolver.CreationException} instead, leaving it
         *  to the caller to start the returned solver (via {@link ISolver#start()}) and decide how
         *  to report a creation failure. If {@link #props} has not been set, the jsmtlib.properties
         *  files are read into it first, as the CLI does.
         * @param solvername the name of the solver to use
         * @param executable the executable path, or null to resolve one from jsmtlib.properties
         *        or (absent any properties entry) from the solver name itself
         * @return a constructed, not-yet-started ISolver adapter instance
         * @throws ISolver.CreationException if the adapter class or its constructor cannot be
         *         resolved, or construction otherwise fails
         */
        public ISolver createSolver(/*@NonNull*/ String solvername, /*@Nullable*/ String executable) throws ISolver.CreationException {
            if (props == null) props = readProperties();
            SolverResolver.Resolution r = SolverResolver.resolve(props, solvername, executable,
                    SMT.platformName(), System.getenv("SMT_SOLVER_DIR"), SolverResolver::forName);
            Class<?> adapterClass = r.adapterClass();
            String adapterClassName = r.adapterClassName();
            String[] command = r.command();
            executable = r.executable();

            try {
                Constructor<?> constructor;
                ISolver solver;
                if (command == null) {
                    constructor = adapterClass.getConstructor(SMT.Configuration.class,String.class);
                    solver = (ISolver)(constructor.newInstance(this,executable));
                } else {
                    constructor = adapterClass.getConstructor(SMT.Configuration.class,command.getClass());
                    solver = (ISolver)(constructor.newInstance(this,command));
                }
                return solver;
            } catch (NoSuchMethodException e) {
                throw new ISolver.CreationException("Could not find an appropriate constructor in " + adapterClassName + ": " + e, e);
            } catch (IllegalAccessException e) {
                throw new ISolver.CreationException("The adapter class " + adapterClassName + " or its constructor is not accessible: " + e, e);
            } catch (InstantiationException e) {
                throw new ISolver.CreationException("Could not create an instance of a " + adapterClassName + ": " + e, e);
            } catch (InvocationTargetException e) {
                e.printStackTrace(log.getDiag());
                throw new ISolver.CreationException("Could not invoke the constructor of " + adapterClassName + ": " + e, e);
            }
        }

    }

    /** The set of configuration settings for this instance of the SMT object */
    public Configuration smtConfig = new Configuration();

    /** The main method of the SMT application */
    public static void main(String[] args) {
        SMT smt = new SMT();
        //if (smt.smtConfig.verbose != 0) smt.smtConfig.log.logDiag("#Start main");
        int exitValue = 1;
        try {
            exitValue = smt.exec(args);
        } catch (Throwable t) {
            System.err.println("jSMTLIB: unexpected error: " + t);
            exitValue = 2;
        } finally {
            smt.cleanup();
        }
        System.exit(exitValue);
    }

    /** The method that does all the execution for the main method, here made a non-static method, so that
     * multiple SMT operations can be proceeding independently.
     * @param args the command-line arguments
     * @return the exit code to return to the command-line: 0 if every command succeeded
     * (or for --help and --version); 1 for a command-line error, a solver that could not be
     * started, an input file not found, or any command that reported an error; 2 if input
     * could not be read or processing failed outright (an I/O or parser exception, stack
     * overflow, out of memory). Over several files, the highest code wins.
     */
    public int exec(String[] args) {
        //if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Start exec");
        int ret = processCommandLine(args,smtConfig);
        if (ret == -1) return 0; // help or version
        if (ret != 0) return ret;
        ret = exec();
        return ret;
    }

    /** The SMT-LIB version when exec() began, before any script set one; restored for each file and at each reset */
    private /*@Nullable*/ SMT.Configuration.SMTLIB smtlibAtStart = null;

    /** The last check-sat status seen during execution; null if no check-sat has been executed yet. */
    public /*@Nullable*/ IResponse checkSatStatus = null;

    /** Executes, presuming all options (e.g. from the command-line) are set in the configuration object */
    public int exec() {
        smtlibAtStart = smtConfig.smtlib;
        try {
            int retcode = 0;
            IParser p;
            ISource src;
            if (smtConfig.text != null) {
                // If 'text' is set, use it as the input
                smtConfig.interactive = false;
                Reader rdr = new StringReader(smtConfig.text);
                if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Start parsing text input");
                // In the case of text input, the file name, if specified, is used just as an
                // indicator of where the text came from. The name is not used to open or read
                // from the file. This is used particularly when called from the plug-in; in that
                // case the text is the edited but unsaved text of a file and the file name is
                // the name of the edited file, so that any error messages can be directed back
                // to the correct editor.
                src = smtConfig.smtFactory.createSource(new CharSequenceReader(rdr,100000,0,2),
                        (smtConfig.files == null || smtConfig.files.isEmpty())? null : smtConfig.files.get(0)); // FIXME - use factory (#207)
                p = smtConfig.smtFactory.createParser(smtConfig,src);
                pipelineInput = true;
                return doParser(p);

            } else if (smtConfig.files == null || smtConfig.files.isEmpty()) {
                // No files listed - use standard input
                smtConfig.interactive = true;
                warnPipelineIgnored("interactive standard input");
                Reader rdr = new BufferedReader(new InputStreamReader(watchForCtrlX(System.in)));
                if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Start parsing standard input");
                CharSequenceReader csr = new CharSequenceReader(rdr,100000,0,2);
                csr.prompter = new Prompter(smtConfig);
                src = smtConfig.smtFactory.createSource(csr, null);
                p = smtConfig.smtFactory.createParser(smtConfig,src);
                return doParser(p);

            } else {
                // Otherwise, iterate over all the files
                smtConfig.interactive = false;
                boolean stdinRead = false;
                // the settings a file's set-option or set-info may change, restored for each file
                boolean nosuccess = smtConfig.nosuccess;
                PrintStream out = smtConfig.log.getOut(), diag = smtConfig.log.getDiag();
                for (String file: smtConfig.files) {
                    smtConfig.nosuccess = nosuccess;
                    smtConfig.log.setChannels(out, diag);
                    smtConfig.smtlib = smtlibAtStart;
                    try {
                        // "-" reads standard input as a file (#138); only its first mention reads anything
                        boolean stdin = file.equals("-");
                        if (stdin) {
                            if (stdinRead) continue;
                            stdinRead = true;
                            file = "<stdin>";
                        }
                        Reader rdr = new BufferedReader(stdin ? new InputStreamReader(watchForCtrlX(System.in)) : new FileReader(file));
                        CharSequenceReader csr = new CharSequenceReader(rdr,100000,0,2);
                        src = smtConfig.smtFactory.createSource(csr, file);
                        p = smtConfig.smtFactory.createParser(smtConfig,src);
                        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Starting file " + file);
                        pipelineInput = true;
                        int e;
                        try {
                            e = doParser(p);
                        } finally {
                            // standard input stays open
                            if (!stdin) {
                                try { rdr.close(); } catch (IOException ex) { /* nothing to recover */ }
                            }
                        }
                        // Exit code 2 (an unrecoverable/internal failure) always survives a
                        // later file's lesser code -- once set, no subsequent file's result
                        // (0 or 1) is allowed to downgrade it back.
                        if (e != 0 && retcode != 2) retcode = e;
                    } catch (FileNotFoundException e) {
                        smtConfig.log.logError("Could not find file: " + file + " Exception: " + e);
                        if (retcode != 2) retcode = 1;
                    }
                }
                return retcode;
            }
        } finally {
            pipelineInput = false;
            if (!keepSolverRunning) cleanup();
        }
    }

    /** Warns, with --pipeline, that it does not apply to the given input */
    private void warnPipelineIgnored(String input) {
        if (smtConfig.pipeline) {
            smtConfig.log.logWarning(null, "--pipeline applies only to files (including - for standard input)"
                    + " and --text input; it is ignored for " + input);
        }
    }

    /** Whether the input being processed may be pipelined (with --pipeline): file and --text input,
     *  not interactive standard input, whose client needs each command's response at once */
    protected boolean pipelineInput = false;


    /** The solver while it executes a command, else null */
    private volatile /*@Nullable*/ ISolver executing = null;

    /** Ctrl-X typed on standard input while a command is executing interrupts it, after printing the
     *  main thread's stack (useful if something loops); then the next command is read. At other times
     *  the character is passed on, and the lexer reports it as an invalid character. Returns standard
     *  input with the Ctrl-X watched for. */
    private InputStream watchForCtrlX(InputStream in) {
        PipedInputStream pin = new PipedInputStream(1 << 16);
        PipedOutputStream pout;
        try {
            pout = new PipedOutputStream(pin);
        } catch (IOException e) {
            return in;
        }
        Thread main = Thread.currentThread();
        Thread t = new Thread(() -> {
            try (pout) {
                int c;
                while ((c = in.read()) != -1) {
                    ISolver s = executing;
                    if (c == '\030' && s != null) {
                        interruptCommand(main, s);
                        continue;
                    }
                    pout.write(c);
                    if (in.available() == 0) pout.flush();
                }
            } catch (IOException e) {
                // end of input as far as the parser is concerned
            }
        }, "jSMTLIB standard input");
        t.setDaemon(true);
        t.start();
        return pin;
    }

    private void interruptCommand(Thread main, ISolver s) {
        PrintStream err = System.err;
        err.println("Ctrl-X: interrupting the command; the main thread is at");
        for (StackTraceElement f: main.getStackTrace()) err.println("    at " + f);
        err.flush();
        if (s instanceof AbstractSolver a) a.interrupt();
    }

    /** The solver currently in use, or null if none. */
    protected /*@Nullable*/ ISolver solver = null;

    /** With --typecheck and a real solver, the test solver that checks each command first */
    private /*@Nullable*/ TypecheckShadow typecheckShadow = null;

    /** Forcibly stops the active solver, if any. Safe to call when no solver is running. */
    public void cleanup() {
        if (solver != null) {
            try { 
                solver.forceExit();
            } catch (Throwable ignored) {
            }
            solver = null;
        }
    }

    /** The response from the most recently executed command; used to export results in interactive mode. */
    public IResponse lastResponse = null;

    /** If true, exec() leaves its solver running at the end of the input (unless the input exited it),
     *  for {@link #submit}; {@link #cleanup()} ends it (#224) */
    public boolean keepSolverRunning = false;

    /**
     * Runs the commands of the text on the solver that exec() kept running (see {@link #keepSolverRunning}),
     * as script commands are run and reported, and returns an exit code with exec()'s meaning. The commands
     * stop at the first error (a parse or validation error, or an error the solver returns), and the solver
     * keeps running unless it ended itself. Reports an error and returns 1 if no solver is running.
     */
    public int submit(String text) {
        if (!hasRunningSolver()) return 1;
        ISource src = smtConfig.smtFactory.createSource(new CharSequenceReader(new StringReader(text), 100000, 0, 2), null);
        return runCommands(new ParsedCommands(smtConfig.smtFactory.createParser(smtConfig, src)), false);
    }

    /** As {@link #submit(String)}, for commands already built (by the command factory or a parser); if one
     *  is null, reports an error and runs none */
    public int submit(ICommand... commands) {
        if (!hasRunningSolver()) return 1;
        if (commands == null || java.util.Arrays.asList(commands).contains(null)) {
            error("A command to submit is null");
            return 1;
        }
        return runCommands(new GivenCommands(commands), false);
    }

    /** Whether exec() kept a solver running for submit; reports an error if not */
    private boolean hasRunningSolver() {
        if (solver == null) {
            error("There is no solver to submit to: set keepSolverRunning before exec() to keep it running");
            return false;
        }
        smtConfig.interactive = false;
        return true;
    }

    /** The commands runCommands executes, with what it needs to know of how they were read */
    private interface CommandSource {
        /** The next command (an ICommand.Ierror for input that did not parse), or null at the end of input;
         *  it is read without looking ahead past it */
        /*@Nullable*/ ICommand next() throws IOException, ParserException;
        /** Whether the command just returned had a syntax error */
        boolean hasError();
        /** The error for a command not run */
        IResponse lastError();
        /** Skips the rest of the current input line (interactive --abort) */
        void abortLine() throws IOException;
        /** At the end of input, the white space after the last command or comment; else empty */
        String endText() throws IOException, ParserException;
    }

    /** The commands a parser reads; a comment on its own line is a C_comment, which is forwarded to the
     *  solver and echoed (#42) */
    private final class ParsedCommands implements CommandSource {
        private final IParser p;
        ParsedCommands(IParser p) {
            this.p = p;
        }
        @Override public ICommand next() throws IOException, ParserException {
            return p.parseCommand();
        }
        @Override public boolean hasError() {
            return p.commandHasError();
        }
        @Override public IResponse lastError() {
            return p.lastError();
        }
        @Override public void abortLine() throws IOException {
            p.abortLine();
        }
        @Override public String endText() throws IOException, ParserException {
            if (!p.isEOD()) return "";
            org.smtlib.sexpr.ILexToken t = p.peekToken();
            return t.leadingTrivia() + t.sourceText();
        }
    }

    /** Commands already built, none null: none has a syntax error */
    private static final class GivenCommands implements CommandSource {
        private final ICommand[] commands;
        private int next = 0;
        GivenCommands(ICommand[] commands) {
            this.commands = commands;
        }
        @Override public ICommand next() {
            return next < commands.length ? commands[next++] : null;
        }
        @Override public boolean hasError() {
            return false;
        }
        @Override public IResponse lastError() {
            return null;
        }
        @Override public void abortLine() {
        }
        @Override public String endText() {
            return "";
        }
    }

    /** Called for a command that is not executed: one that did not parse (as the ErrorCommand holding
     *  the input read for it), had a syntax error, or failed validation. Does nothing here; the language
     *  server declares the name of a failed declaration from it (#262). */
    protected void commandFailed(ICommand failed) {
    }

    /** Executes the parser's commands with a newly started solver, which is ended before returning
     *  unless {@link #keepSolverRunning} is set */
    protected int doParser(IParser p) {
        if (solver != null) {
            solver.exit();
            solver = null;
        }
        solver = startSolver(smtConfig, smtConfig.solvername, smtConfig.executable);
        if (solver == null) return 1;
        typecheckShadow = TypecheckShadow.forSolver(smtConfig, solver);
        return runCommands(new ParsedCommands(p), true);
    }

    /** Executes the commands on the solver, at the start of a script or continuing one; the
     *  solver is then ended, unless keepSolverRunning is set and the commands did not exit it */
    private int runCommands(CommandSource p, boolean atStart) {
        // Commands submitted to a running solver stop at the first error, the solver kept running
        boolean haltOnError = !atStart;
        boolean abortMode = smtConfig.abort || haltOnError;
        int retcode = 0;
        // :smt-lib-version may only be set as the first command of a script, or immediately
        // after a reset (which conceptually returns to the state right after start, though
        // the standard does not explicitly address this case) -- tracked here rather than in
        // the solver itself, since this is about script structure, not solver state, and
        // applies uniformly regardless of which solver backend is in use.
        boolean smtlibVersionAllowed = atStart;
        boolean scriptExited = false;
        // With --pipeline, the solver that sends commands without waiting; their responses are
        // printed, in order, as they are read (see Log.hold)
        AbstractSolver pipeliner = smtConfig.pipeline && pipelineInput && solver instanceof AbstractSolver as ? as : null;
        pipelineFailed = false;
        pipelineAborted = false;
        try {
            IResponse result = null;
            ICommand command = null;
            while (!(command instanceof ICommand.Iexit)) {
                try {
                    command = p.next();
                    if (command == null) break;
                    // Input that did not parse: the parser has reported it; --print prints it
                    if (command instanceof ICommand.Ierror) {
                        if (smtConfig.print != null) printCommand(command);
                        retcode = 1;
                        commandFailed(command);
                        if (abortMode) {
                            if (!smtConfig.interactive) {
                                if (!haltOnError) smtConfig.log.logDiag("Aborting because of a parsing error");
                                break;
                            }
                            p.abortLine();
                        }
                        result = p.lastError();
                        continue;
                    }
                    // A command with a (recovered) syntax error is not run, as in a session
                    if (p.hasError()) {
                        retcode = 1;
                        commandFailed(command);
                        if (abortMode) {
                            if (!smtConfig.interactive) {
                                if (!haltOnError) smtConfig.log.logDiag("Aborting because of a parsing error");
                                break;
                            }
                            p.abortLine();
                        }
                        result = p.lastError();
                        continue;
                    }

                    {
                        java.util.List<IResponse> validationErrors = smtConfig.validates(solver)
                            ? TypeChecker.validate(smtConfig, command) : java.util.List.of();
                        if (!validationErrors.isEmpty()) {
                            retcode = 1;
                            IResponse.IError eresult = (IResponse.IError)validationErrors.get(0);
                            smtConfig.log.logError(eresult);
                            commandFailed(command);
                            command = null;
                            if (abortMode) {
                                if (!smtConfig.interactive) {
                                    if (!haltOnError) smtConfig.log.logDiag("Aborting because of a validation error");
                                    break;
                                }
                                p.abortLine();
                            }
                            continue;
                        }
                    }

                    if (smtConfig.echo || smtConfig.verbose != 0) {
                        String echoed = smtConfig.echo ? smtConfig.defaultPrinter.toString(command) : command.toString();
                        // a comment's text ends with its line break
                        if (command instanceof ICommand.Icomment) echoed = echoed.stripTrailing();
                        smtConfig.log.logDiag(smtConfig.echo ? echoed : "#Command to execute: " + echoed);
                    }
                    boolean isSmtlibVersionInfo = command instanceof ICommand.Iset_info
                            && Content.same(Utils.SMTLIB_VERSION, ((ICommand.Iset_info) command).infoflag());
                    if (isSmtlibVersionInfo && !smtlibVersionAllowed) {
                        result = smtConfig.responseFactory.error(
                            command.pos(),
                            "The :smt-lib-version attribute may only be set as the first command of a script, or immediately after a reset command");
                    } else {
                        try {
                            solver.setSourceLine(Utils.sourceLine(command));
                            IResponse.IError refused = typecheckShadow == null ? null : typecheckShadow.check(command);
                            if (refused != null) {
                                result = refused;
                            } else if (pipeliner != null && pipeliner.pipelines(command) && !isSmtlibVersionInfo) {
                                result = pipeliner.sendPipelined(command);
                            } else {
                                // A comment has no response; anything else may depend on earlier ones
                                if (pipeliner != null && !(command instanceof ICommand.Icomment)) {
                                    if (readPipelined(pipeliner, true)) break;
                                    if (pipelineFailed) retcode = 1;
                                }
                                executing = solver;
                                try {
                                    result = solver.execute(command);
                                } finally {
                                    executing = null;
                                }
                            }
                        } catch (UnsupportedOperationException e) {
                            result = smtConfig.responseFactory.error(
                                command.pos(),
                                "The " + smtConfig.solvername + " solver does not support this operation: " + e.getMessage());
                        }
                    }
                    // A leading comment must not count as "using up" the first-command slot --
                    // it's not a real script command, just carried along so it can be
                    // forwarded to the solver (see issue #42).
                    // result is not null here or below: no ICommand.execute() returns null.
                    if (!(command instanceof ICommand.Icomment)) {
                        smtlibVersionAllowed = (command instanceof ICommand.Ireset)
                                || (isSmtlibVersionInfo && !result.isError());
                    }
                    if (result instanceof AbstractSolver.Pending pending) {
                        holdResponse(command, pending);
                        if (readPipelined(pipeliner, false)) break;
                        if (pipelineFailed) retcode = 1;
                        continue;
                    }
                    if (smtConfig.print != null && !result.isError()) {
                        printCommand(command);
                    } else if (report(command, result)) {
                        if (smtConfig.print != null && smtConfig.print != Configuration.PrintMode.PRETTY) {
                            sourcePrinter().skip(command);
                        }
                        retcode = 1;
                        if (abortMode) {
                            if (!smtConfig.interactive) {
                                if (!haltOnError) smtConfig.log.logDiag("Aborting because of a type-checking error");
                                break;
                            }
                            p.abortLine();
                        }
                    }
                    lastResponse = result;
                } catch (AbortInputException e) {
                    // nothing throws it at present (#268)
                    Utils.jacocoNeverExecuted();
                    smtConfig.topLevel = true;
                    if (abortMode) {
                        if (!smtConfig.interactive) {
                            if (!haltOnError) smtConfig.log.logDiag("Aborting because of a lexical error");
                            break;
                        }
                        p.abortLine();
                    }
                }
            }
            scriptExited = command instanceof ICommand.Iexit;
            if (smtConfig.print != null && !scriptExited) printEnd(p.endText());
            finishPipelined(pipeliner);
            checkSatStatus = solver.checkSatStatus();
        } catch (IOException e) {
            error("IOException reading input: " + e);
            retcode = 2;
        } catch (ParserException e) {
            error("ParserException reading input: " + e);
            retcode = 2;
        } catch (StackOverflowError e) {
            error("Stack overflow while processing input");
            retcode = 2;
        } catch (OutOfMemoryError e) {
            error("Out of memory while processing input");
            retcode = 2;
        }
        finishPipelined(pipeliner);
        if (pipeliner != null && pipeliner.outOfStep()) pipelineFailed = true;
        if (pipelineFailed && retcode == 0) retcode = 1;
        if (!keepSolverRunning || scriptExited) {
            solver.forceExit();  // Just in case the solver was not explicitly exited
            solver = null;
        }
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Exiting program");
        return retcode;
    }

    /** With --print, prints the command as the mode says: canonically, or from its source by one printer for the
     *  whole script */
    private void printCommand(ICommand command) {
        if (smtConfig.print == Configuration.PrintMode.PRETTY) {
            if (command instanceof ICommand.Icomment) return; // no comments
            // input that did not parse has no canonical form: it is printed from its tokens, on one line
            smtConfig.log.logOut(command instanceof ICommand.Ierror
                    ? org.smtlib.sexpr.SourcePrinter.write(smtConfig, command, org.smtlib.sexpr.SourcePrinter.Trivia.NOTRIVIA, 0)
                    : smtConfig.defaultPrinter.toString(command).stripTrailing());
            return;
        }
        try {
            sourcePrinter().print(command);
        } catch (IVisitor.VisitorException e) {
            throw new InternalException("Failed to print a command: " + e.getMessage());
        }
        flushPrinted();
    }

    /** With --print, prints the text after the last command as the mode keeps it */
    private void printEnd(String text) {
        if (smtConfig.print == Configuration.PrintMode.PRETTY) return;
        try {
            sourcePrinter().printEnd(text);
        } catch (IVisitor.VisitorException e) {
            throw new InternalException("Failed to print the end of the script: " + e.getMessage());
        }
        flushPrinted();
    }

    /** With --print from the source, the printer and what it has printed but not yet logged */
    private /*@Nullable*/ org.smtlib.sexpr.SourcePrinter printer;
    private final StringWriter printed = new StringWriter();

    private org.smtlib.sexpr.SourcePrinter sourcePrinter() {
        if (printer == null) {
            org.smtlib.sexpr.SourcePrinter.Trivia trivia = switch (smtConfig.print) {
                case ALL -> org.smtlib.sexpr.SourcePrinter.Trivia.ALL;
                case COMMENTS -> org.smtlib.sexpr.SourcePrinter.Trivia.COMMENTS;
                default -> org.smtlib.sexpr.SourcePrinter.Trivia.NOTRIVIA;
            };
            printer = new org.smtlib.sexpr.SourcePrinter(smtConfig, printed, true, trivia, smtConfig.printWidth,
                    smtConfig.printIndent);
        }
        return printer;
    }

    private void flushPrinted() {
        smtConfig.log.logOutNoln(printed.toString());
        printed.getBuffer().setLength(0);
    }

    /** Prints a command's response: an error with its location, 'success' unless suppressed, or
     *  any other non-empty response; returns whether it is an error. Every response printed during
     *  {@link #exec()} passes through here, pipelined or not, so an embedder (the language server)
     *  can override it to learn which command each response belongs to. */
    protected boolean report(ICommand command, IResponse result) {
        if (result.isError()) {
            IResponse.IError eresult = (IResponse.IError)result;
            if (eresult.pos() == null && command != null) {
                // This is in case we omitted setting the position when the error
                // was generated - we set it to the whole command.  However, we ought
                // to root out all such omissions and correct them where possible.
                eresult.setPos(command.pos());
            }
            smtConfig.log.logError(eresult);
            return true;
        } else if (result.isSuccess()) {
            if (!smtConfig.nosuccess) smtConfig.log.logOut(result);
        } else if (!result.isEmpty()) {
            smtConfig.log.logOut(result);
        }
        return false;
    }

    /** Set when a pipelined command's response, printed once read, is an error */
    private boolean pipelineFailed = false;

    /** Set when, with --abort, a pipelined command's response is an error: the run stops there */
    private boolean pipelineAborted = false;

    /** Holds the place in the output of a pipelined command's response, which is printed (as
     *  {@link #report} prints a response) once it has been read */
    private void holdResponse(ICommand command, AbstractSolver.Pending pending) {
        smtConfig.log.hold(new Log.IPendingOutput() {
            @Override public boolean isReady() { return pending.isReady(); }
            @Override public void print() {
                IResponse result = pending.response();
                if (pipelineAborted) return;
                if (report(command, result)) {
                    pipelineFailed = true;
                    if (smtConfig.abort) {
                        smtConfig.log.logDiag("Aborting because of a type-checking error");
                        smtConfig.log.discardHeld();
                        pipelineAborted = true;
                        return;
                    }
                }
                lastResponse = result;
            }
        });
    }

    /** Reads the responses to pipelined commands that have arrived (with wait, all of them) and
     *  prints what is ready; returns whether the run is aborted */
    private boolean readPipelined(/*@Nullable*/ AbstractSolver pipeliner, boolean wait) {
        if (pipeliner == null) return false;
        pipeliner.readPipelined(wait);
        smtConfig.log.flush();
        return pipelineAborted;
    }

    /** At the end of the input, waits for and prints the remaining pipelined responses, unless the
     *  run was aborted */
    private void finishPipelined(/*@Nullable*/ AbstractSolver pipeliner) {
        if (pipeliner != null && !pipelineAborted) pipeliner.finishPipelined();
        smtConfig.log.flush();
        smtConfig.log.discardHeld();
    }

    /** Keeps the first error message logged (used while parsing --set-option arguments) */
    private static class ErrorCapture implements Log.IListener {
        /*@Nullable*/ String first = null;
        @Override public void logOut(String msg) {}
        @Override public void logOutNoln(String msg) {}
        @Override public void logOut(IResponse result) {}
        @Override public void logError(String msg) { if (first == null) first = msg; }
        @Override public void logError(IResponse.IError result) { if (first == null) first = result.errorMsg(); }
        @Override public void logDiag(String msg) {}
        @Override public void indent(String chars) {}
    }

    /** Parses the command line, setting options in {@code options}; returns 0 to go on, -1 after --help or
     *  --version (nothing more to do), 1 on an error. */
    public int processCommandLine(String[] args, SMT.Configuration options) {
        //smtConfig.log.logDiag("#Start processing command-line");
        // Handle smtConfig
        int i = 0;
        while (i < args.length) {
            String s = args[i++];
            if ("--solver".equals(s) || "-s".equals(s)) {
                if (i >= args.length) {
                    error("The --solver option expects an argument");
                    usage();
                    return 1;
                }
                options.solvername = args[i++];
                if (blankArgument(options.solvername, "--solver")) return 1;

            } else if ("--exec".equals(s) || "-e".equals(s)) {
                if (i >= args.length) {
                    error("The --exec option expects an argument");
                    usage();
                    return 1;
                }
                options.executable = args[i++];
                if (blankArgument(options.executable, "--exec")) return 1;

            } else if ("--logics".equals(s) || "-L".equals(s)) {
                if (i >= args.length) {
                    error("The --logics option expects an argument");
                    usage();
                    return 1;
                }
                options.logicPath = args[i++];
                if (blankArgument(options.logicPath, "--logics")) return 1;
                options.logicPath = options.logicPath.trim();

            } else if ("--diag".equals(s)) {
                if (i >= args.length) {
                    error("The --diag option expects an argument");
                    usage();
                    return 1;
                }
                options.diag = args[i++];
                if (blankArgument(options.diag, "--diag")) return 1;

            } else if ("--out".equals(s)) {
                if (i >= args.length) {
                    error("The --out option expects an argument");
                    usage();
                    return 1;
                }
                options.out = args[i++];
                if (blankArgument(options.out, "--out")) return 1;

            } else if ("--text".equals(s)) {
                if (i >= args.length) {
                    error("The --text option expects an argument");
                    usage();
                    return 1;
                }
                options.text = args[i++];

            } else if ("-v".equals(s)) {
                options.verbose = 1;
            } else if ("--verbose".equals(s)) {
                if (i >= args.length) {
                    error("The --verbose option expects an integer argument");
                    usage();
                    return 1;
                }
                try {
                    options.verbose = Integer.valueOf(args[i++]);
                } catch (NumberFormatException e) {
                    error("The --verbose option expects an integer argument");
                    usage();
                    return 1;
                }
                if (options.verbose < 0) {
                    error("The argument to --verbose must be non-negative");
                    usage();
                    return 1;
                }

            } else if ("--help".equals(s) || "-h".equals(s)) {
                help();
                return -1;
            } else if ("--version".equals(s)) {
                smtConfig.log.getOut().println(Version.version());
                return -1;
            } else if ("--echo".equals(s)) {
                options.echo = true;
            } else if ("--print".equals(s)) {
                options.print = Configuration.PrintMode.PRETTY;
                // the settings are optional, so a following argument is taken as them only if it looks like them
                if (i < args.length && isPrintSettings(args[i])) {
                    String msg = setPrintSettings(options, args[i++]);
                    if (msg != null) {
                        error(msg);
                        usage();
                        return 1;
                    }
                }
            } else if ("--nosuccess".equals(s) || "-q".equals(s)) {
                options.nosuccess = true;
            } else if ("--abort".equals(s)) {
                options.abort = true;
            } else if ("--pipeline".equals(s)) {
                options.pipeline = true;
            } else if ("--no-pipeline".equals(s)) {
                options.pipeline = false;
            } else if ("--typecheck".equals(s)) {
                options.typecheck = true;
            } else if ("--no-typecheck".equals(s)) {
                options.typecheck = false;
            } else if ("--relax".equals(s) || "-r".equals(s)) {
                options.relax = true;
            } else if ("--testing".equals(s)) {
                options.testing = true;
            } else if ("--noshow".equals(s)) {
                options.noshow = true;
            } else if ("--timeout".equals(s) || "-t".equals(s)) {
                if (i >= args.length) {
                    error("The --timeout option expects a numeric argument, in seconds");
                    usage();
                    return 1;
                }
                String a = args[i];
                try {
                    options.timeout = Double.parseDouble(a);
                    i++;
                } catch (NumberFormatException e) {
                    error("The --timeout option expects a numeric value, in seconds: " + a);
                    usage();
                    return 1;
                }
            } else if ("--timeout-total".equals(s) || "-T".equals(s)) {
                if (i >= args.length) {
                    error("The --timeout-total option expects a numeric argument, in seconds");
                    usage();
                    return 1;
                }
                String a = args[i];
                try {
                    options.timeoutTotal = Double.parseDouble(a);
                    i++;
                } catch (NumberFormatException e) {
                    error("The --timeout-total option expects a numeric value, in seconds: " + a);
                    usage();
                    return 1;
                }
            } else if ("--set-option".equals(s)) {
                if (i >= args.length) {
                    error("The --set-option option expects an argument: a keyword and a value");
                    usage();
                    return 1;
                }
                options.setOptionTexts.add(args[i++]);
            } else if ("--seed".equals(s)) {
                options.seed = 0;
                if (i >= args.length) {
                    error("The --seed option expects an argument");
                    usage();
                    return 1;
                }
                String a = args[i];
                try {
                    options.seed = Integer.parseInt(a);
                    if (options.seed < 0) throw new NumberFormatException();
                    i++;
                } catch (NumberFormatException e) {
                    error("The --seed option expects a non-negative integer value: " + a);
                    usage();
                    return 1;
                }
            } else if (s.startsWith("-") && !s.equals("-")) { // "-" is standard input, as a file
                error("Unknown option: " + s);
                usage();
                return 1;
            } else {
                if (options.files == null) options.files = new LinkedList<String>();
                options.files.add(s);
            }
        }

        // --out/--diag must be applied before readProperties() below: that call's own
        // verbose "#reading properties ..." diagnostics go out through smtConfig.log
        // immediately as they happen, so if it ran first, they'd always land on whatever
        // channel was in effect before this command line was even parsed (e.g. the real
        // System.out/System.err in a genuine CLI run) rather than a channel this same
        // command line just asked to redirect to.
        if (options.out != null) {
            try {
                options.log.setRegularOutputChannel(options.out);
            } catch (java.io.IOException e) {
                options.log.logOut("Failed to open output stream on " + options.out);
            }
        }
        if (options.diag != null) {
            try {
                options.log.setDiagnosticOutputChannel(options.diag);
            } catch (java.io.IOException e) {
                options.log.logOut("Failed to open output stream on " + options.diag);
            }
        }

        // Only read properties if the caller hasn't already supplied some (e.g. FileTests'
        // init() pre-populates this via readPropertiesAndAddDefaults(), including test-only
        // fallback entries that a second, unconditional read here would otherwise silently
        // discard). A real CLI invocation always starts with props == null, so this is a
        // no-op there -- same read, same position relative to --out/--diag/--verbose above.
        if (options.props == null) options.props = options.readProperties();

        if (options.logicPath == null) options.logicPath = trimToNull(options.props.getProperty(Utils.PROPS_LOGIC_PATH));

        // Parsed now, under the command line's other settings (e.g. --smtlib), as set-option commands would be
        options.setOptions.clear();
        for (String text: options.setOptionTexts) {
            String reason = null;
            ICommand c = null;
            // the parser's error, about text the user did not write, becomes the reason in one message
            List<Log.IListener> saved = new ArrayList<>(options.log.listeners);
            ErrorCapture capture = new ErrorCapture();
            options.log.listeners.clear();
            options.log.addListener(capture);
            try {
                IParser p = options.smtFactory.createParser(options, options.smtFactory.createSource("(set-option " + text + ")", null));
                c = p.parseCommand();
                if (c != null && !p.isEOD()) c = null;
            } catch (IOException | ParserException e) {
                reason = e.getMessage();
            } finally {
                options.log.listeners.clear();
                options.log.listeners.addAll(saved);
            }
            if (!(c instanceof ICommand.Iset_option so)) {
                if (reason == null) reason = capture.first;
                error("The --set-option option expects a keyword and a value: " + text + (reason == null ? "" : " (" + reason + ")"));
                usage();
                return 1;
            }
            options.setOptions.add(so);
        }

        if (options.print != null) {
            options.sourceTokens = true;
            // type-checked by the test solver, which needs no process
            options.solvername = Utils.TEST_SOLVER;
            options.executable = null;
            options.pipeline = false;
        }
        if (options.solvername == null) {
            if (options.executable != null) {
                error("If you specify an executable, you must also specify a solver");
                usage();
                return 1;
            }
            String p = options.props.getProperty(Utils.PROPS_DEFAULT_SOLVER);
            if (p == null || p.isEmpty()) p = Utils.TEST_SOLVER;
            options.solvername = p;
        }
        return 0;
    }

    /**
     * Resolves the path of a solver executable, whether from the properties (.exec or the solver name)
     * or supplied by the caller:
     * <ul>
     * <li>null, or an absolute path: returned unchanged;</li>
     * <li>a relative path with a directory part (e.g. {@code ../bin/z3}): relative to the current
     *     directory, as a shell would take it; returned as an absolute path;</li>
     * <li>a simple file name (e.g. {@code z3-5.1.0}): {@code solverDir/name} if that file exists (on
     *     Windows, also as {@code name.exe}); else the name unchanged if it is found on the PATH, so that
     *     the process launch finds it there; else {@code solverDir/name} (so an error names the
     *     expected file), or the name unchanged if there is no solverDir.</li>
     * </ul>
     * Pass {@code System.getenv("SMT_SOLVER_DIR")} as solverDir in production; pass a literal in tests.
     */
    public static /*@Nullable*/ String resolveExecutablePath(/*@Nullable*/ String exec, /*@Nullable*/ String solverDir) {
        if (exec == null || new File(exec).isAbsolute()) return exec;
        boolean simpleName = exec.indexOf('/') < 0 && exec.indexOf(File.separatorChar) < 0;
        if (!simpleName) return new File(exec).getAbsolutePath();
        boolean haveDir = solverDir != null && !solverDir.isEmpty();
        if (haveDir && isExecutableFile(new File(solverDir, exec))) return solverDir + "/" + exec;
        String path = System.getenv("PATH");
        if (path != null) {
            for (String d: path.split(File.pathSeparator)) {
                if (!d.isEmpty() && isExecutableFile(new File(d, exec))) return exec;
            }
        }
        return haveDir ? solverDir + "/" + exec : exec;
    }

    /** Whether f is an existing file (or, on Windows, f.exe is), as a process launch would find it */
    private static boolean isExecutableFile(File f) {
        return f.isFile() || (platformName().equals("windows") && new File(f.getPath() + ".exe").isFile());
    }

    /** Resolves the executable path {@link #startSolver} would use for the given solver
     *  name (absent an explicit caller-supplied override -- startSolver's own executable
     *  parameter takes precedence there, which this standalone method has no equivalent
     *  of), without instantiating an adapter or starting anything -- lets a caller check
     *  whether the file actually exists before committing to run tests against it (see
     *  the test harness's LogicTests#solversFromEnv, which filters the solver list against
     *  this up front so a missing binary is one WARNING line instead of a wall of
     *  per-file failures). Mirrors the same
     *  .exec.&lt;platform&gt; / .exec / bare-name-as-executable resolution order startSolver
     *  itself uses for that case, but intentionally not reused *by* startSolver: unlike
     *  this method, startSolver still needs a real executable value even for a solver
     *  configured via .command (to populate command[0]), where existence-checking a
     *  single array element in isolation wouldn't be meaningful -- the two methods'
     *  correct behavior genuinely diverges on that case, not just their implementation.
     *  <p>
     *  Returns null for the "test" pseudo-solver (no executable at all -- pure Java) and
     *  for a solver configured via a multi-argument .command property, both treated as
     *  "don't existence-check this one" by the caller. */
    /*@Nullable*/
    public String resolveExecutableForSolver(/*@NonNull*/ String solvername) {
        if (solvername.equals(Utils.TEST_SOLVER)) return null;
        if (smtConfig.props != null) {
            String commandString = smtConfig.props.getProperty(Utils.PROPS_SOLVER_PREFIX + solvername + Utils.PROPS_COMMAND_SUFFIX);
            if (commandString != null && !commandString.isEmpty()) return null;
        }
        String executable = SolverResolver.configuredExecutable(smtConfig.props, solvername, platformName());
        if (executable == null) {
            // No jsmtlib.properties entry for this solver name at all: same fallback
            // startSolver uses -- treat the solver name itself as the executable.
            executable = solvername;
        }
        String resolved = resolveExecutablePath(executable, System.getenv("SMT_SOLVER_DIR"));
        // None of the properties' .exec values (or the bare-solvername fallback above)
        // include a ".exe" suffix -- the real Windows binaries are named e.g.
        // "z3-4.3.2.exe", but ProcessBuilder/CreateProcess resolves that suffix
        // automatically when actually launching a bare "z3-4.3.2", so startSolver's own
        // resolution (which only ever launches, never checks existence) never needed to
        // add it. This method's caller does a literal File.isFile() existence check,
        // which gets none of that OS-level resolution -- without this, every solver on
        // Windows was being reported as missing (confirmed in CI: all real solvers
        // showed "not found", silently leaving only the "test" pseudo-solver running).
        if (resolved != null && platformName().equals("windows") && !resolved.toLowerCase().endsWith(".exe")
                && !new File(resolved).isFile()) {
            resolved = resolved + ".exe";
        }
        return resolved;
    }

    /** "windows", "macos", or "linux" -- matches the PLATFORM values computed by the bash
     *  setup script, so a single naming convention (platform-suffixed property keys,
     *  golden files, skip markers) works the same whether driven from Java or from shell. */
    static String platformName() {
        String os = System.getProperty("os.name","").toLowerCase();
        if (os.contains("win")) return "windows";
        if (os.contains("mac")) return "macos";
        return "linux";
    }

    /** Starts the solver with the given name and executable, preset according to the given configuration.
     * If executable is null, the path is resolved from jsmtlib.properties -- the
     * org.smtlib.solver_&lt;name&gt;.exec.&lt;platform&gt; entry, then org.smtlib.solver_&lt;name&gt;.exec,
     * then the solver name itself. A simple file name is looked for in $SMT_SOLVER_DIR (else on the PATH);
     * a relative path with a directory part is relative to the current directory
     * (see {@link SMT.Configuration#createSolver} and {@link #resolveExecutablePath}).
     * <p>
     * This is a thin, CLI-flavored wrapper around {@link SMT.Configuration#createSolver}: it resolves
     * and constructs the adapter by delegating there, translating a thrown {@link ISolver.CreationException}
     * into this method's own {@code error()}/{@code usage()}/{@code null}-return contract (preserved here
     * unchanged for backward compatibility with the CLI's own {@code --solver} flag handling and its
     * tests), then itself starts the constructed solver and applies the same response-checking this
     * method has always done.
     * @param smtConfig the configuration object to use for solver settings
     * @param solvername the name of the solver to use
     * @param executable the executable path
     * @return the ISolver object, or null if errors happened
     */
    /*@Nullable*/
    public ISolver startSolver(SMT.Configuration smtConfig, /*@NonNull*/String solvername, /*@Nullable*/String executable) {
        /*@NonNull*/ ISolver solver;
        try {
            solver = smtConfig.createSolver(solvername, executable);
        } catch (ISolver.CreationException e) {
            error(e.getMessage());
            usage();
            return null;
        }
        solverCreated(solver);

        try {
            //if (smtConfig.verbose != 0) smtConfig.log.logDiag("#SMT START " + solver);
            IResponse res = solver.start();
            //if (smtConfig.verbose != 0) smtConfig.log.logDiag("#SMT RES " + res);
            if (res.isError()) {
                error(solvername + " failed to start: " + ((IResponse.IError)res).errorMsg());
                return null;
            }
        } catch (SolverProcess.ProverException e) {
            error("Problem in starting or running " + solvername + ": " + e.getMessage());
            return null;
        }
        return solver;
    }

    /** Called by {@link #startSolver} with the solver it created, before starting it, so that a subclass can
     *  stop a start that never finishes (with {@link ISolver#forceExit}) */
    protected void solverCreated(ISolver solver) {
    }

    /** Helper function to log a command-line error */
    protected void error(String msg) {
        smtConfig.log.logError(smtConfig.responseFactory.error(msg));
    }

    /** Reports a null (from the API), empty or whitespace-only argument to the given option as a
     *  command-line error; returns whether it was one */
    private boolean blankArgument(/*@Nullable*/ String value, String option) {
        if (value != null && !value.isBlank()) return false;
        error("The " + option + " option expects a non-empty argument");
        usage();
        return true;
    }

    /** Trims the given string and returns null if the result is empty, or if the argument
     *  itself was null -- used to normalize an optional, externally-supplied value (a
     *  command-line argument or a properties-file entry) to a single "absent" representation,
     *  rather than leaving a blank/whitespace-only string that would otherwise pass an
     *  {@code != null} check as if it were a real value. */
    private static /*@Nullable*/ String trimToNull(/*@Nullable*/ String s) {
        if (s == null) return null;
        s = s.trim();
        return s.isEmpty() ? null : s;
    }

    /** The kinds of value a command-line option takes */
    public enum OptionKind {
        /** no value: the option is present or not */ FLAG,
        /** a non-negative integer */ INTEGER,
        /** a number, perhaps fractional */ NUMBER,
        /** any text */ STRING,
        /** a file or directory */ PATH,
        /** a solver name */ SOLVER,
        /** an SMT-LIB option: a keyword and a value */ SMTLIB_OPTION,
        /** a file name, or stdout or stderr */ CHANNEL,
        /** optional settings: comma-separated words and name=value items, as its argument lists */ SETTINGS
    }

    /**
     * A command-line option: its long name and, if any, short name; the kind of value it takes; whether it
     * may be repeated; the argument placeholder that --help prints; how to read its value from a
     * configuration (see {@link #valueIn}); and the description lines that --help prints. The single source
     * for {@link SMT#usage()}, {@link SMT#help()} and any program that presents the options, such as an
     * editor's settings page.
     */
    public record Option(String name, /*@Nullable*/ String shortName, OptionKind kind, boolean repeatable,
            /*@Nullable*/ String argSpec, java.util.function.Function<Configuration, Object> reader,
            List<String> description) {

        /**
         * The option's value in the configuration: a Boolean for a flag, an Integer, a Double, a String,
         * or for a repeatable option the list of its arguments in order; null if it is not set, and for
         * --help and --version, which are actions rather than settings
         */
        public /*@Nullable*/ Object valueIn(Configuration c) {
            return reader.apply(c);
        }
    }

    private static final List<Option> OPTIONS = List.of(
        new Option("--help", "-h", OptionKind.FLAG, false, null, c -> null,
                List.of("prints this help message and exits")),
        new Option("--version", null, OptionKind.FLAG, false, null, c -> null,
                List.of("prints the version of this application and exits")),
        new Option("--verbose", null, OptionKind.INTEGER, false, "<int>", c -> c.verbose,
                List.of("enables verbose mode, so more stuff is printed",
                "-v (with no argument) is shorthand for --verbose 1")),
        new Option("--solver", "-s", OptionKind.SOLVER, false, "<solvername>", c -> c.solvername,
                List.of("indicates the SMT solver to use (or 'test')",
                "The name of the adaptor class is \"org.smtlib.solvers.Solver_\" + <name>")),
        new Option("--exec", "-e", OptionKind.PATH, false, "<path>", c -> c.executable,
                List.of("indicates the SMT solver executable to use",
                "The argument is the pathname of the executable for the named solver")),
        new Option("--logics", "-L", OptionKind.PATH, false, "<path>", c -> c.logicPath,
                List.of("the directory containing SMT-LIB logic and theory definitions",
                "(default is to use the internal, built-in definitions)")),
        new Option("--out", null, OptionKind.CHANNEL, false, "<filename or 'stdout' or 'stderr'>", c -> c.out,
                List.of("where to send normal and error output")),
        new Option("--diag", null, OptionKind.CHANNEL, false, "<filename or 'stdout' or 'stderr'>", c -> c.diag,
                List.of("where to send verbose (diagnostic) output")),
        new Option("--text", null, OptionKind.STRING, false, "<string>", c -> c.text,
                List.of("text to process (ignoring file input)")),
        new Option("--timeout", "-t", OptionKind.NUMBER, false, "<seconds>", c -> c.timeout > 0 ? c.timeout : null,
                List.of("soft per-query timeout, always given here in seconds (fractional values allowed)",
                "each solver adapter converts this value to whatever unit and flag that solver actually uses",
                "(e.g. milliseconds instead of seconds), and, for a solver with no per-query option at all,",
                "applies it as a best-effort whole-run limit instead")),
        new Option("--timeout-total", "-T", OptionKind.NUMBER, false, "<seconds>", c -> c.timeoutTotal > 0 ? c.timeoutTotal : null,
                List.of("timeout for the solver's whole run (its process lifetime), also always given here in seconds",
                "likewise converted to each solver's own unit/flag, or, if that solver has no whole-run option,",
                "applied as a best-effort per-query limit instead")),
        new Option("--set-option", null, OptionKind.SMTLIB_OPTION, true, "\"<keyword> <value>\"", c -> List.copyOf(c.setOptionTexts),
                List.of("an SMT-LIB option, set at start and after each (reset), e.g. --set-option ':produce-models true';",
                "may be repeated")),
        new Option("--seed", null, OptionKind.INTEGER, false, "<int>", c -> c.seed != 0 ? c.seed : null,
                List.of("seed for the solver's random number generator, if it has one (0, the default, sets none)")),
        new Option("--echo", null, OptionKind.FLAG, false, null, c -> c.echo,
                List.of("if enabled, commands are echoed to diagnostic output when successfully parsed")),
        new Option("--print", null, OptionKind.SETTINGS, false, "[pretty|all|comments|notrivia][,width=N][,indent=N]",
                c -> c.print == null ? null : c.print.word() + (c.printWidth == org.smtlib.sexpr.SourcePrinter.DEFAULT_WIDTH ? "" : ",width=" + c.printWidth)
                        + (c.printIndent == org.smtlib.sexpr.SourcePrinter.DEFAULT_INDENT ? "" : ",indent=" + c.printIndent),
                List.of("if enabled, commands are printed, not executed:",
                "each is type-checked and printed in place of its response, or reported if it has a type error;",
                "input that does not parse is reported, then printed;",
                "no solver is started (--solver, --exec and --pipeline are ignored);",
                "pretty (the default): canonical, one command per line, no comments; all: exactly as in the source;",
                "comments: from the source, single-spaced, with comments; notrivia: likewise, without comments;",
                "width (default 120, 0 for unlimited) and indent (default 2) apply to comments and notrivia")),
        new Option("--abort", null, OptionKind.FLAG, false, null, c -> c.abort,
                List.of("if enabled, an error causes immediate exit (on interactive standard input, the rest of its line is skipped)")),
        new Option("--pipeline", null, OptionKind.FLAG, false, null, c -> c.pipeline,
                List.of("if enabled, commands in file (including -) or --text input are sent to the solver without",
                "waiting for each response where possible; the output is the same")),
        new Option("--no-pipeline", null, OptionKind.FLAG, false, null, c -> !c.pipeline,
                List.of("each command waits for its response before the next is sent (the default)")),
        new Option("--typecheck", null, OptionKind.FLAG, false, null, c -> c.typecheck,
                List.of("if enabled, jSMTLIB checks each command as the test solver does (well-formedness for the chosen",
                "SMT-LIB version, and sorts) before a real solver gets it; a command it rejects is reported and not sent")),
        new Option("--no-typecheck", null, OptionKind.FLAG, false, null, c -> !c.typecheck,
                List.of("commands go to a real solver unchecked, and it reports their errors (the default)")),
        new Option("--noshow", null, OptionKind.FLAG, false, null, c -> c.noshow,
                List.of("if enabled, the location of an error or warning is not shown")),
        new Option("--nosuccess", "-q", OptionKind.FLAG, false, null, c -> c.nosuccess,
                List.of("if enabled, 'success' responses are suppressed")),
        new Option("--relax", "-r", OptionKind.FLAG, false, null, c -> c.relax,
                List.of("if enabled, extensions to strict SMT-LIB are permitted")),
        new Option("--testing", null, OptionKind.FLAG, false, null, c -> c.testing,
                List.of("if enabled, non-deterministic content in a solver's get-info response",
                "(elapsed-time, memory usage) is replaced by a fixed placeholder, for reproducible test output"))
    );

    /** The command-line options, in the order --help lists them */
    public static List<Option> options() {
        return OPTIONS;
    }

    /** Whether the argument is --print's settings: one of its items is a mode or a width or indent setting */
    private static boolean isPrintSettings(String arg) {
        for (String item : arg.split(",", -1)) {
            if (item.startsWith("width=") || item.startsWith("indent=")) return true;
            for (Configuration.PrintMode m : Configuration.PrintMode.values()) {
                if (m.word().equals(item)) return true;
            }
        }
        return false;
    }

    /** Sets the configuration from --print's settings; returns an error message, or null if they are valid */
    private static /*@Nullable*/ String setPrintSettings(Configuration options, String arg) {
        boolean mode = false;
        boolean width = false;
        boolean indent = false;
        for (String item : arg.split(",", -1)) {
            Configuration.PrintMode m = null;
            for (Configuration.PrintMode pm : Configuration.PrintMode.values()) {
                if (pm.word().equals(item)) m = pm;
            }
            if (m != null) {
                if (mode) return "The --print option has more than one mode: " + arg;
                mode = true;
                options.print = m;
            } else if (item.startsWith("width=") || item.startsWith("indent=")) {
                boolean isWidth = item.startsWith("width=");
                String name = isWidth ? "width" : "indent";
                if (isWidth ? width : indent) return "The --print option sets " + name + " more than once: " + arg;
                int n;
                try {
                    n = Integer.parseInt(item.substring(name.length() + 1));
                } catch (NumberFormatException e) {
                    n = -1;
                }
                if (n < 0) return "The --print " + name + " must be a non-negative integer: " + item;
                if (isWidth) {
                    width = true;
                    options.printWidth = n;
                } else {
                    indent = true;
                    options.printIndent = n;
                }
            } else {
                return "Unknown --print setting '" + item + "' in " + arg;
            }
        }
        return null;
    }

    /** Prints a summary of the command-line arguments */
    public void usage() {
        java.io.PrintStream out = smtConfig.log.getOut();
        out.println("Usage: java org.smtlib.SMT [args] [file]");
        for (Option o : OPTIONS) {
            StringBuilder sb = new StringBuilder("       ").append(o.name());
            if (o.shortName() != null) sb.append(" [").append(o.shortName()).append("]");
            if (o.argSpec() != null) sb.append(" ").append(o.argSpec());
            out.println(sb);
        }
        out.println("       -v is shorthand for --verbose 1");
    }

    /** Prints a verbose message about command line arguments */
    public void help() {
        java.io.PrintStream out = smtConfig.log.getOut();
        out.println("The main routine of this Java executable is org.smtlib.SMT,");
        out.println("    but the jar file is an executable jar file, and can be run");
        out.println("    using the command: java -jar jSMTLIB.jar ");
        out.println("The command-line arguments are typical options and files.");
        out.println("If no files are present, commands are read from standard input");
        out.println("    until the end of input (control-D in a Unix terminal).");
        out.println("If files are listed on the command-line they are processed");
        out.println("    after all options are read and in the order the files are listed.");
        out.println("A file named - is standard input, read as a file: no prompts, and pipelined");
        out.println("    with --pipeline; only its first mention reads anything.");
        out.println("Option names have a long version, beginning with --");
        out.println("    and an abbreviated version, beginning with a single -.");
        out.println("The recognized options are these:");
        for (Option o : OPTIONS) {
            StringBuilder sb = new StringBuilder("    ");
            if (o.shortName() != null) sb.append(o.shortName()).append(", ");
            sb.append(o.name());
            if (o.argSpec() != null) sb.append(" ").append(o.argSpec());
            sb.append(" : ").append(o.description().get(0));
            out.println(sb);
            for (int i = 1; i < o.description().size(); i++) {
                out.println("        " + o.description().get(i));
            }
        }
        out.println("This software is Copyright 2010-2027 by David R. Cok. The accompanying LICENSE ");
        out.println("    file describes the conditions under which it may be used.");
    }

    /** This class is used to turn internal bugs that we do not want to try
     * to recover into exceptions that can be reported */
    public static class InternalException extends RuntimeException {
        private static final long serialVersionUID = 1L;

        /** Creates an exception with the given message. */
        public InternalException(String msg) {
            super(msg);
        }
    }

    /** This class is a prompter used when more data is needed from a data source */
    public static class Prompter implements CharSequenceInfinite.IPrompter {
        /** The configuration whose settings determine the prompt. */
        public SMT.Configuration smtConfig;

        /** Creates a prompter object - the object knows how to prompt for input based on current settings and state */
        public Prompter(SMT.Configuration smtConfig) { this.smtConfig = smtConfig; }

        /** Prints out the prompt (with no new-line), if a prompt is wanted */
        @Override
        public void prompt() {
            if (smtConfig.interactive) {
                String p = smtConfig.topLevel ? smtConfig.prompt : smtConfig.prompt2;
                smtConfig.log.logOutNoln(p);
                smtConfig.log.indent(p);
            }
        }
    }

}
