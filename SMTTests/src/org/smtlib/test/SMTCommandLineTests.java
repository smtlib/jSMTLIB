package org.smtlib.test;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.nio.file.Files;
import java.util.Properties;
import java.util.concurrent.TimeUnit;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.IParser;
import org.smtlib.ISolver;
import org.smtlib.SMT;

/**
 * Tests command-line error handling in SMT.exec(String[]).
 * Each test captures stdout (where both error responses and usage text are written)
 * and asserts both the non-zero return code and the expected error phrase.
 *
 * Error messages are formatted as SMT-LIB responses: (error "...").
 * usage() output follows immediately on the same stream.
 * <p>
 * JUnit rather than .tst or .scr (#145): these check exit codes and missing option arguments, which a
 * .tst cannot express, write temporary logic files, and override the protected doParser; as .scr
 * tests, at a JVM per run, they would be much slower.
 */
public class SMTCommandLineTests {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    private SMT smt;
    private ByteArrayOutputStream outBuf;
    private PrintStream outPs;

    @Before
    public void setUp() {
        smt = new SMT();
        outBuf = new ByteArrayOutputStream();
        outPs = new PrintStream(outBuf);
        smt.smtConfig.log.setChannels(outPs, outPs);
    }

    @After
    public void tearDown() {
        if (smt != null) smt.cleanup();
    }

    private int run(String... args) {
        int ret = smt.exec(args);
        outPs.flush();
        return ret;
    }

    private String output() {
        return outBuf.toString();
    }

    private void assertError(int ret, String expectedPhrase) {
        Assert.assertNotEquals("Expected non-zero return code", 0, ret);
        Assert.assertTrue(
            "Expected phrase not found in output.\nExpected: " + expectedPhrase
                + "\nActual output:\n" + output(),
            output().contains(expectedPhrase));
    }

    // -----------------------------------------------------------------------
    // Missing argument for each option
    // -----------------------------------------------------------------------

    @Test public void solverMissingArg() {
        assertError(run("--solver"), "The --solver option expects an argument");
    }

    @Test public void execMissingArg() {
        assertError(run("--exec"), "The --exec option expects an argument");
    }

    @Test public void logicsMissingArg() {
        assertError(run("--logics"), "The --logics option expects an argument");
    }

    @Test public void logicsNullArg() {
        // Programmatic API: a null argument is an error, as an empty one is
        int ret = run("-L", null, "--solver", "test", "--text", "(exit)");
        Assert.assertEquals(1, ret);
        assertError(ret, "The --logics option expects a non-empty argument");
    }

    @Test public void logicsEmptyArg() {
        int ret = run("-L", "", "--solver", "test", "--text", "(exit)");
        Assert.assertEquals(1, ret);
        assertError(ret, "The --logics option expects a non-empty argument");
    }

    @Test public void logicsFromClasspath() {
        // When org.smtlib.logic_path is absent from properties, getProperty returns null,
        // options.logicPath stays null, and the logicFinder falls back to ClassLoader resource
        // lookup — the .smt2 files are packaged at the root of jSMTLIB.jar.
        SMT smtNoLogicPath = new SMT();
        smtNoLogicPath.smtConfig = new SMT.Configuration() {
            @Override public Properties readProperties() { return new Properties(); }
        };
        smtNoLogicPath.smtConfig.log.setChannels(outPs, smtNoLogicPath.smtConfig.log.getDiag());
        int ret = smtNoLogicPath.exec(new String[]{
            "--solver", "test", "--text", "(set-logic QF_UF)(exit)"});
        outPs.flush();
        Assert.assertEquals("Expected success loading logic from classpath", 0, ret);
        Assert.assertFalse("Expected no error", output().contains("(error"));
    }

    // Helper: write a minimal logic file in dir.
    // Pass null for version to omit :smt-lib-version; null for theories to omit :theories.
    private void writeTempLogic(File dir, String name, String version, String theories) throws Exception {
        try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(dir, name + ".smt2"))) {
            pw.println("(logic " + name);
            if (version != null)  pw.println(" :smt-lib-version " + version);
            if (theories != null) pw.println(" :theories (" + theories + ")");
            pw.println(" :language \"test\"");
            pw.println(")");
        }
    }

    // Helper: write a minimal theory file in dir.
    // Pass null for version to omit :smt-lib-version.
    private void writeTempTheory(File dir, String name, String version) throws Exception {
        try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(dir, name + ".smt2"))) {
            pw.println("(theory " + name);
            if (version != null) pw.println(" :smt-lib-version " + version);
            pw.println(" :sorts ()");
            pw.println(" :funs ()");
            pw.println(" :definition \"test theory\"");
            pw.println(")");
        }
    }

    // Helper: delete all .smt2 files in dir and the dir itself
    private void cleanTmpDir(File dir) {
        File[] files = dir.listFiles();
        if (files != null) for (File f : files) f.delete();
        dir.delete();
    }

    @Test public void logicVersionNotDecimal() throws Exception {
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "BADVER", "\"2.6\"", ""); // string literal, not decimal
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic BADVER)"),
                "is not a decimal number");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void logicVersionUnknown() throws Exception {
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "FUTVER", "9.9", ""); // decimal but not a known version
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic FUTVER)"),
                "unrecognized SMT-LIB version");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void logicNameMismatch() throws Exception {
        // Logic file declares a different name than the filename
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(tmpDir, "MYLOGIC.smt2"))) {
                pw.println("(logic WRONGNAME :smt-lib-version 2.7 :theories () :language \"test\")");
            }
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic MYLOGIC)"),
                "declares logic name 'WRONGNAME'");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void logicParseError() throws Exception {
        // Malformed logic file — parser should report an error
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(tmpDir, "BADPARSE.smt2"))) {
                pw.println("(logic BADPARSE :smt-lib-version 2.7 :theories ( UNCLOSED");
            }
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic BADPARSE)"),
                "Failed to parse the logic file for BADPARSE: ");
            // the message, without the Java exception class
            Assert.assertFalse(output(), output().contains("ParserException"));
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void theoryVersionNotDecimal() throws Exception {
        // Theory file has a non-decimal :smt-lib-version
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "TLOGIC", "2.7", "BADTHVER");
            writeTempTheory(tmpDir, "BADTHVER", "\"2.6\""); // string, not decimal
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic TLOGIC)"),
                "is not a decimal number");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void theoryVersionUnknown() throws Exception {
        // Theory file has a decimal :smt-lib-version that is not a known version
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "TLOGIC2", "2.7", "FUTTHVER");
            writeTempTheory(tmpDir, "FUTTHVER", "9.9"); // unrecognized version
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic TLOGIC2)"),
                "unrecognized SMT-LIB version");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void theoryNameMismatch() throws Exception {
        // Theory file declares a different name than the filename
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "TLOGIC3", "2.7", "MYTHEO");
            writeTempTheory(tmpDir, "MYTHEO", "2.7"); // theory file says "MYTHEO" — correct
            // Overwrite with wrong internal name
            try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(tmpDir, "MYTHEO.smt2"))) {
                pw.println("(theory WRONGTHEO :smt-lib-version 2.7 :sorts () :funs () :definition \"t\")");
            }
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic TLOGIC3)"),
                "declares theory name 'WRONGTHEO'");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void theoryParseError() throws Exception {
        // Malformed theory file
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "TLOGIC4", "2.7", "BADTHPARSE");
            try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(tmpDir, "BADTHPARSE.smt2"))) {
                pw.println("(theory BADTHPARSE :smt-lib-version 2.7 :sorts ( UNCLOSED");
            }
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic TLOGIC4)"),
                "Failed to");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void logicMissingVersionAttr() throws Exception {
        // Logic file with no :smt-lib-version → loadLogic(ILogic,...) errors (checkVersion skips null)
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "NOVER", null, "");
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic NOVER)"),
                "is missing the :smt-lib-version attribute");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void logicMissingTheoriesAttr() throws Exception {
        // Logic file with no :theories attribute → loadLogic(ILogic,...) errors on null/non-seq value
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "NOTHEO", "2.7", null);
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic NOTHEO)"),
                "Expected a list of theories");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void theoryMissingVersionAttr() throws Exception {
        // Theory file with no :smt-lib-version → loadTheory(ITheory,...) errors (checkVersion skips null)
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "NOTHVER", "2.7", "MISSINGVER");
            writeTempTheory(tmpDir, "MISSINGVER", null);
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic NOTHVER)"),
                "is missing the :smt-lib-version attribute");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void logicTheoryNotFound() throws Exception {
        // Logic file lists a theory that does not exist on path or classpath
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "MISSINGT", "2.7", "NOSUCHTHEORY");
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic MISSINGT)"),
                "No logic file found for NOSUCHTHEORY");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void allLogicTheoryNotFound() throws Exception {
        // ALL finds its theories by another path (the versioned copy, if any)
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "ALL", "2.7", "NOSUCHTHEORY");
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic ALL)"),
                "No logic file found for NOSUCHTHEORY");
        } finally { cleanTmpDir(tmpDir); }
    }

    /** Loads logic L, whose one theory T has the given attributes between its version and definition,
     *  and checks that the expected error is reported */
    private void assertTheoryError(String attributes, String expectedPhrase) throws Exception {
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "L", "2.7", "T");
            try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(tmpDir, "T.smt2"))) {
                pw.println("(theory T :smt-lib-version 2.7 " + attributes + " :definition \"t\")");
            }
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic L)"),
                expectedPhrase);
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void theorySortsNotAList() throws Exception {
        assertTheoryError(":sorts S :funs ()", "The list of sorts in theory T is ill-formed: S");
    }

    @Test public void theorySortAttributeNotKeyword() throws Exception {
        assertTheoryError(":sorts ((S 0 x)) :funs ()", "Ill-formed attribute in the declaration of sort S: x");
    }

    @Test public void theoryEmptyFunDecl() throws Exception {
        assertTheoryError(":funs (())", "Ill-formed function declaration in theory T: ()");
    }

    @Test public void theoryFunSortNotASort() throws Exception {
        assertTheoryError(":funs ((f 1))", "Unknown sort given: 1");
    }

    @Test public void theoryParFunMissingDecl() throws Exception {
        assertTheoryError(":funs ((par (A)))", "Ill-formed par function declaration in theory T: (par (A))");
    }

    @Test public void theoryParFunNameNotSymbol() throws Exception {
        assertTheoryError(":funs ((par (A) (1 A)))", "Ill-formed par function declaration in theory T: (par (A) (1 A))");
    }

    @Test public void theoryParFunParameterNotSymbol() throws Exception {
        assertTheoryError(":funs ((par (1) (f A)))", "Ill-formed parameter in theory T: 1");
    }

    @Test public void theoryParFunDuplicateParameter() throws Exception {
        assertTheoryError(":funs ((par (A A) (f A)))", "Duplicate parameter A in theory T");
    }

    @Test public void theoryParFunNoResultSort() throws Exception {
        assertTheoryError(":funs ((par (A) (f :left-assoc)))",
            "Ill-formed par function declaration in theory T (expected at least a result sort)");
    }

    @Test public void logicWrongFirstKeyword() throws Exception {
        // Logic file starts with wrong keyword instead of "logic"
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(tmpDir, "BADKW.smt2"))) {
                pw.println("(badkeyword BADKW :smt-lib-version 2.7 :theories () :language \"test\")");
            }
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic BADKW)"),
                "should have the keyword 'logic'");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void logicExtraContentAfterClose() throws Exception {
        // Logic file has trailing content after the closing paren
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(tmpDir, "EXTRAL.smt2"))) {
                pw.println("(logic EXTRAL :smt-lib-version 2.7 :theories () :language \"test\") extra");
            }
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic EXTRAL)"),
                "Expected the end of file after the right parenthesis");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void theoryWrongFirstKeyword() throws Exception {
        // Theory file starts with wrong keyword instead of "theory"
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "TLOGIC5", "2.7", "BADTHKW");
            try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(tmpDir, "BADTHKW.smt2"))) {
                pw.println("(badkeyword BADTHKW :smt-lib-version 2.7 :sorts () :funs () :definition \"t\")");
            }
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic TLOGIC5)"),
                "should have the keyword 'theory'");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void theoryExtraContentAfterClose() throws Exception {
        // Theory file has trailing content after the closing paren
        File tmpDir = Files.createTempDirectory("smtlogics").toFile();
        try {
            writeTempLogic(tmpDir, "TLOGIC6", "2.7", "EXTRATH");
            try (java.io.PrintWriter pw = new java.io.PrintWriter(new File(tmpDir, "EXTRATH.smt2"))) {
                pw.println("(theory EXTRATH :smt-lib-version 2.7 :sorts () :funs () :definition \"t\") extra");
            }
            assertError(run("-L", tmpDir.getAbsolutePath(),
                            "--solver", "test", "--text", "(set-logic TLOGIC6)"),
                "Expected the end of file after the right parenthesis");
        } finally { cleanTmpDir(tmpDir); }
    }

    @Test public void diagMissingArg() {
        assertError(run("--diag"), "The --diag option expects an argument");
    }

    @Test public void outMissingArg() {
        assertError(run("--out"), "The --out option expects an argument");
    }

    @Test public void portRemoved() {
        // #139: the --port server mode was removed
        assertError(run("--port", "8080"), "Unknown option: --port");
    }

    @Test public void textMissingArg() {
        assertError(run("--text"), "The --text option expects an argument");
    }

    @Test public void verboseMissingArg() {
        assertError(run("--verbose"), "The --verbose option expects an integer argument");
    }

    @Test public void seedMissingArg() {
        assertError(run("--seed"), "The --seed option expects an argument");
    }

    @Test public void timeoutMissingArg() {
        assertError(run("--timeout"), "The --timeout option expects a numeric argument, in seconds");
    }

    @Test public void timeoutTotalMissingArg() {
        assertError(run("--timeout-total"), "The --timeout-total option expects a numeric argument, in seconds");
    }

    @Test public void setOptionMissingArg() {
        assertError(run("--set-option"), "The --set-option option expects an argument: a keyword and a value");
    }

    // -----------------------------------------------------------------------
    // Bad argument values
    // -----------------------------------------------------------------------

    @Test public void verboseNonInteger() {
        assertError(run("--verbose", "fast"), "The --verbose option expects an integer argument");
    }

    @Test public void verboseNegative() {
        assertError(run("--verbose", "-1"), "The argument to --verbose must be non-negative");
    }

    @Test public void seedNonInteger() {
        assertError(run("--seed", "fast"), "The --seed option expects a non-negative integer value: fast");
    }

    @Test public void seedNegative() {
        assertError(run("--seed", "-1"), "The --seed option expects a non-negative integer value: -1");
    }

    @Test public void timeoutNonNumeric() {
        assertError(run("--timeout", "fast"), "The --timeout option expects a numeric value, in seconds: fast");
    }

    @Test public void timeoutTotalNonNumeric() {
        assertError(run("--timeout-total", "fast"), "The --timeout-total option expects a numeric value, in seconds: fast");
    }

    // -----------------------------------------------------------------------
    // Unknown option
    // -----------------------------------------------------------------------

    @Test public void unknownOption() {
        assertError(run("--nosuchoption"), "Unknown option: --nosuchoption");
    }

    // -----------------------------------------------------------------------
    // Conflicting or incompatible options
    // -----------------------------------------------------------------------

    @Test public void execWithoutSolver() {
        assertError(run("--exec", "/some/path"),
            "If you specify an executable, you must also specify a solver");
    }

    @Test public void adapterMissingArg() {
        assertError(run("--adapter"), "The --adapter option expects an argument");
    }

    @Test public void adapterWithoutSolver() {
        assertError(run("--adapter", "Solver_test", "--text", "(exit)"),
            "If you specify an adapter, you must also specify a solver");
    }

    /** #260 item 32: a solver jsmtlib.properties does not know runs by naming its adapter */
    @Test public void adapterRunsAnUnlistedSolver() {
        int ret = run("--solver", "brandnew-1.0", "--adapter", "Solver_test", "--text",
                "(set-logic QF_UF)(declare-fun p () Bool)(assert p)(check-sat)");
        Assert.assertEquals(output(), 0, ret);
        Assert.assertFalse(output(), output().contains("error"));
    }

    /** #259 rule 6: --exec or --adapter with no --solver belongs to the default solver */
    @Test public void execAndAdapterBelongToTheDefaultSolver() {
        Properties p = new Properties();
        p.setProperty("org.smtlib.default-solver", "brandnew-1.0");
        smt.smtConfig.props = p;
        int ret = run("--adapter", "Solver_test", "--text", "(set-logic QF_UF)(check-sat)");
        Assert.assertEquals(output(), 0, ret);
        Assert.assertEquals("brandnew-1.0", smt.smtConfig.solvername);
    }

    // -----------------------------------------------------------------------
    // Runtime errors triggered after command-line parsing
    // -----------------------------------------------------------------------

    @Test public void fileNotFound() {
        assertError(run("--solver", "test", "/nonexistent/path/no_such_file.smt2"),
            "Could not find file");
    }

    @Test public void solverNoExecutable() {
        // "nosuchsolver" has no Solver_nosuchsolver class and no properties entry, so
        // startSolver defaults to treating the solver name itself as the executable
        // (resolved against SMT_SOLVER_DIR) -- which then fails to launch since no such
        // program exists. Match on a path-independent substring of the failure.
        assertError(run("--solver", "nosuchsolver", "--text", "(exit)"),
            "nosuchsolver failed to start");
    }

    // -----------------------------------------------------------------------
    // Short-form aliases (-s, -e, -L) for options that require an argument
    // -----------------------------------------------------------------------

    @Test public void solverShortFormMissingArg() {
        assertError(run("-s"), "The --solver option expects an argument");
    }

    @Test public void execShortFormMissingArg() {
        assertError(run("-e"), "The --exec option expects an argument");
    }

    @Test public void logicsShortFormMissingArg() {
        assertError(run("-L"), "The --logics option expects an argument");
    }

    @Test public void timeoutShortFormMissingArg() {
        assertError(run("-t"), "The --timeout option expects a numeric argument, in seconds");
    }

    @Test public void timeoutTotalShortFormMissingArg() {
        assertError(run("-T"), "The --timeout-total option expects a numeric argument, in seconds");
    }

    // -----------------------------------------------------------------------
    // --help and --version: return 0 (exec maps processCommandLine's -1 to 0)
    // but must produce output on the log stream
    // -----------------------------------------------------------------------

    @Test public void helpOption() {
        int ret = run("--help");
        outPs.flush();
        Assert.assertEquals(0, ret);
        Assert.assertTrue("Expected usage text in --help output", output().contains("--solver"));
    }

    @Test public void helpShortForm() {
        int ret = run("-h");
        outPs.flush();
        Assert.assertEquals(0, ret);
        Assert.assertTrue("Expected usage text in -h output", output().contains("--solver"));
    }

    @Test public void versionOption() {
        int ret = run("--version");
        outPs.flush();
        Assert.assertEquals(0, ret);
        Assert.assertFalse("Expected version string in --version output", output().trim().isEmpty());
    }

    // -----------------------------------------------------------------------
    // --out / --diag with an unwritable path: IOException is caught and logged,
    // but processCommandLine does NOT return early -- execution continues.
    // Return code comes from the subsequent exec() call, not the file-open failure.
    // -----------------------------------------------------------------------

    @Test public void outBadPath() {
        // processCommandLine logs the error but continues; test solver runs cleanly.
        int ret = run("--out", "/nonexistent/dir/file.txt",
                      "--solver", "test", "--text", "(exit)");
        outPs.flush();
        Assert.assertTrue("Expected open-failure message in output",
            output().contains("Failed to open output stream on /nonexistent/dir/file.txt"));
    }

    @Test public void diagBadPath() {
        int ret = run("--diag", "/nonexistent/dir/file.txt",
                      "--solver", "test", "--text", "(exit)");
        outPs.flush();
        Assert.assertTrue("Expected open-failure message in output",
            output().contains("Failed to open output stream on /nonexistent/dir/file.txt"));
    }

    @Test public void outValidPath() throws Exception {
        File tmp = File.createTempFile("smtout", ".txt");
        tmp.deleteOnExit();
        // --out redirects log.out to the file; "success" from set-logic goes there, not to outPs
        int ret = run("--out", tmp.getAbsolutePath(),
                      "--solver", "test", "--text", "(set-logic QF_UF)");
        outPs.flush();
        Assert.assertEquals("Expected success with valid --out path", 0, ret);
        Assert.assertFalse("Expected no open-failure with valid --out path",
            output().contains("Failed to open output stream"));
        String fileContent = new String(Files.readAllBytes(tmp.toPath()));
        Assert.assertTrue("Expected 'success' written to --out file", fileContent.contains("success"));
    }

    @Test public void diagValidPath() throws Exception {
        File tmp = File.createTempFile("smtdiag", ".txt");
        tmp.deleteOnExit();
        // --diag redirects log.diag; --verbose 1 ensures diagnostic lines are emitted
        int ret = run("--diag", tmp.getAbsolutePath(), "--verbose", "1",
                      "--solver", "test", "--text", "(exit)");
        outPs.flush();
        Assert.assertEquals("Expected success with valid --diag path", 0, ret);
        Assert.assertFalse("Expected no open-failure with valid --diag path",
            output().contains("Failed to open output stream"));
        Assert.assertTrue("Expected diagnostic output written to --diag file", tmp.length() > 0);
    }

    // -----------------------------------------------------------------------
    // --seed with a valid value: should be accepted without error
    // -----------------------------------------------------------------------

    @Test public void seedValid() {
        int ret = run("--seed", "42", "--solver", "test", "--text", "(exit)");
        outPs.flush();
        Assert.assertEquals("Expected success with valid seed", 0, ret);
        Assert.assertFalse("Expected no error in output", output().contains("(error"));
    }

    // -----------------------------------------------------------------------
    // --timeout/-t and --timeout-total/-T with a valid value: accepted without error,
    // and stored in smtConfig in seconds (fractional allowed) exactly as given on the
    // command line -- per-solver unit/flag translation happens later, in each adapter's
    // own constructor, not here.
    // -----------------------------------------------------------------------

    @Test public void timeoutValid() {
        int ret = run("--timeout", "2.5", "--solver", "test", "--text", "(exit)");
        outPs.flush();
        Assert.assertEquals("Expected success with valid --timeout", 0, ret);
        Assert.assertFalse("Expected no error in output", output().contains("(error"));
        Assert.assertEquals(2.5, smt.smtConfig.timeout, 0.0);
    }

    @Test public void timeoutTotalValid() {
        int ret = run("-T", "10", "--solver", "test", "--text", "(exit)");
        outPs.flush();
        Assert.assertEquals("Expected success with valid --timeout-total", 0, ret);
        Assert.assertFalse("Expected no error in output", output().contains("(error"));
        Assert.assertEquals(10.0, smt.smtConfig.timeoutTotal, 0.0);
    }

    // -----------------------------------------------------------------------
    // --nosuccess / -q: suppress 'success' responses
    // -----------------------------------------------------------------------

    @Test public void nosuccess() {
        int ret = run("--nosuccess", "--solver", "test", "--text", "(set-logic QF_UF)");
        outPs.flush();
        Assert.assertEquals(0, ret);
        Assert.assertFalse("Expected 'success' to be suppressed by --nosuccess",
            output().contains("success"));
    }

    @Test public void nosuccessShortForm() {
        int ret = run("-q", "--solver", "test", "--text", "(set-logic QF_UF)");
        outPs.flush();
        Assert.assertEquals(0, ret);
        Assert.assertFalse("Expected 'success' to be suppressed by -q",
            output().contains("success"));
    }

    // -----------------------------------------------------------------------
    // Issue #26: documented command-line short aliases.
    // -r now aliases --relax (fixed in code -- the parsing loop never checked for it
    // before). -v and -e were never actually broken in the way usage() implied; the
    // usage() text was misleading instead, and has been corrected: -v is shorthand for
    // --verbose 1 (a bare flag, consuming no argument), and -e remains --exec's alias (a
    // following path argument), not --echo's (which has no short form of its own).
    // -----------------------------------------------------------------------

    @Test public void relaxShortFormEnablesRelax() {
        // (what) is a non-standard, relax-only command.
        int ret = run("-r", "--solver", "test", "--text", "(set-logic QF_UF)\n(what)");
        Assert.assertEquals(0, ret);
        Assert.assertFalse("expected -r to enable relax, like --relax: " + output(),
            output().contains("Unknown command"));
    }

    @Test public void withoutRelaxNonStandardCommandIsRejected() {
        // Sanity check for relaxShortFormEnablesRelax(): without -r/--relax, (what) is rejected.
        run("--solver", "test", "--text", "(set-logic QF_UF)\n(what)");
        Assert.assertTrue("expected 'what' to be rejected without relax: " + output(),
            output().contains("Unknown command"));
    }

    @Test public void verboseShortFormDoesNotConsumeAFollowingToken() {
        // -v is a bare flag (shorthand for --verbose 1); a following token is a file
        // argument, not consumed as a verbosity level.
        run("-v", "3");
        Assert.assertTrue("expected -v to not consume the following token as an integer "
                + "argument: " + output(), output().contains("Could not find file: 3"));
    }

    @Test public void execShortFormDoesNotEnableEcho() {
        // -e remains --exec's alias (a following path argument), not --echo's.
        run("-e", "/nonexistent/solverbinary", "--solver", "test", "--text", "(check-sat)");
        int count = output().split("\\(check-sat\\)", -1).length - 1;
        Assert.assertEquals("expected -e to not behave like --echo: " + output(), 1, count);
    }

    @Test public void echoLongFormDoesEnableEcho() {
        // Sanity check for execShortFormDoesNotEnableEcho(): --echo (long form) does echo.
        run("--echo", "--solver", "test", "--text", "(check-sat)");
        int count = output().split("\\(check-sat\\)", -1).length - 1;
        Assert.assertTrue("expected --echo to echo the command: " + output(), count >= 2);
    }

    // -----------------------------------------------------------------------
    // cleanup() with an active solver.
    //
    // doParser() always calls solver.forceExit() + solver = null before returning,
    // so tearDown()'s cleanup() always finds solver == null.  To cover the
    // if (solver != null) branch we inject a live solver via reflection.
    // -----------------------------------------------------------------------

    @Test public void cleanupWithActiveSolver() throws Exception {
        SMT s = new SMT();
        s.smtConfig.props = s.smtConfig.readProperties();
        ISolver solver = s.startSolver(s.smtConfig, "test", null);
        Assert.assertNotNull("startSolver should succeed for 'test'", solver);

        Field f = SMT.class.getDeclaredField("solver");
        f.setAccessible(true);
        f.set(s, solver);

        s.cleanup();

        Assert.assertNull("cleanup() should null the solver field", f.get(s));
    }

    // -----------------------------------------------------------------------
    // Multiple input files on the command line.
    //
    // exec()'s per-file loop is "for each file, run doParser(); if its return code is
    // non-zero, overwrite retcode with it" -- so the final exit code is the *most recent*
    // non-zero per-file code, not the first, not a worst-of-all-files combination, and a
    // later success does not reset an earlier failure back to 0. No prior test exercised
    // more than one input file at a time, so these pin that behavior down directly.
    // -----------------------------------------------------------------------

    private File writeTempSmt2(String content) throws Exception {
        File f = File.createTempFile("smtmulti", ".smt2");
        f.deleteOnExit();
        try (java.io.PrintWriter pw = new java.io.PrintWriter(f)) {
            pw.println(content);
        }
        return f;
    }

    @Test public void multipleFilesAllSucceed() throws Exception {
        File a = writeTempSmt2("(set-logic QF_UF)(exit)");
        File b = writeTempSmt2("(set-logic QF_LIA)(exit)");
        int ret = run("--solver", "test", a.getAbsolutePath(), b.getAbsolutePath());
        Assert.assertEquals("expected 0 when every file succeeds", 0, ret);
        Assert.assertFalse("expected no error in output", output().contains("(error"));
    }

    @Test public void multipleFilesAllError() throws Exception {
        // A type error (retcode 1 via the per-command result.isError() path) and a
        // malformed/unbalanced script (retcode 1 via the command == null parse-error path)
        // -- deliberately two different ways of reaching the same code, not the same bug hit twice.
        File a = writeTempSmt2("(set-logic QF_LIA)(declare-fun x () Bool)(assert (> x 0))");
        File b = writeTempSmt2("(set-logic QF_UF");
        int ret = run("--solver", "test", a.getAbsolutePath(), b.getAbsolutePath());
        Assert.assertEquals("expected 1 when every file errors", 1, ret);
    }

    @Test public void secondFileErrorAfterFirstFileSucceeds() throws Exception {
        File a = writeTempSmt2("(set-logic QF_UF)(exit)");
        File b = writeTempSmt2("(set-logic QF_LIA)(declare-fun x () Bool)(assert (> x 0))");
        int ret = run("--solver", "test", a.getAbsolutePath(), b.getAbsolutePath());
        Assert.assertEquals("expected the second file's error code to surface", 1, ret);
    }

    @Test public void firstFileErrorSurvivesALaterSucceedingFile() throws Exception {
        // Confirms retcode is not reset to 0 by a later file's success: exec() only ever
        // overwrites it when a file's own code is non-zero ("if (e != 0) retcode = e;").
        File a = writeTempSmt2("(set-logic QF_LIA)(declare-fun x () Bool)(assert (> x 0))");
        File b = writeTempSmt2("(set-logic QF_UF)(exit)");
        int ret = run("--solver", "test", a.getAbsolutePath(), b.getAbsolutePath());
        Assert.assertEquals("expected the first file's error code to survive a later success", 1, ret);
    }

    // -----------------------------------------------------------------------
    // Exit code 2 (an unrecoverable/internal failure) must survive being followed by a
    // later file's lesser code (0 or 1), unlike the ordinary "last non-zero wins" rule
    // above. No SMT-LIB input was found that reaches doParser's own IOException/
    // ParserException/StackOverflowError/OutOfMemoryError catches -- Parser.java's own
    // internal recovery (its blanket catch(Exception) in parseCommand(), and its
    // StackOverflowError/OutOfMemoryError-to-ParserException conversion around each
    // reflectively-invoked command parse) absorbs all of those into an ordinary
    // (error ...) response first, i.e. exit code 1. (Confirmed directly: a 200,000-deep
    // nested expression genuinely overflows the stack, but still exits 1, not 2.) So these
    // tests drive the aggregation logic directly via a doParser() override rather than
    // trying to manufacture a real crash.
    // -----------------------------------------------------------------------

    @Test public void exitCode2SurvivesALaterLesserFile() throws Exception {
        File a = writeTempSmt2("(exit)");
        File b = writeTempSmt2("(exit)");
        SMT s = new SMT() {
            private int call = 0;
            @Override protected int doParser(IParser p) {
                call++;
                return call == 1 ? 2 : 1;
            }
        };
        s.smtConfig.log.setChannels(outPs, outPs);
        int ret = s.exec(new String[]{"--solver", "test", a.getAbsolutePath(), b.getAbsolutePath()});
        s.cleanup();
        Assert.assertEquals("expected exit code 2 to survive a later file's lesser code", 2, ret);
    }

    @Test public void exitCode2SurvivesEvenWhenItIsTheLastFile() throws Exception {
        File a = writeTempSmt2("(exit)");
        File b = writeTempSmt2("(exit)");
        SMT s = new SMT() {
            private int call = 0;
            @Override protected int doParser(IParser p) {
                call++;
                return call == 1 ? 1 : 2;
            }
        };
        s.smtConfig.log.setChannels(outPs, outPs);
        int ret = s.exec(new String[]{"--solver", "test", a.getAbsolutePath(), b.getAbsolutePath()});
        s.cleanup();
        Assert.assertEquals("expected exit code 2 as the final file's own result to still be 2", 2, ret);
    }

    @Test public void exitCode2SurvivesAMissingSecondFile() throws Exception {
        File a = writeTempSmt2("(exit)");
        SMT s = new SMT() {
            @Override protected int doParser(IParser p) { return 2; }
        };
        s.smtConfig.log.setChannels(outPs, outPs);
        int ret = s.exec(new String[]{"--solver", "test", a.getAbsolutePath(),
            "/nonexistent/definitely-missing-" + System.nanoTime() + ".smt2"});
        s.cleanup();
        Assert.assertEquals("expected exit code 2 to survive a later missing-file error", 2, ret);
    }
}
