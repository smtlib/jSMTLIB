package org.smtlib.test;

import java.util.Properties;
import java.util.Set;
import java.util.function.Function;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.ISolver;
import org.smtlib.SMT;
import org.smtlib.SolverResolver;
import org.smtlib.SolverResolver.Resolution;

/** The solver resolution rules of {@link SolverResolver} (#123), against made-up properties, a
 *  made-up class lookup and a solver directory that does not exist: no solver is needed. */
public class SolverResolverTests {

    private static final String P = "org.smtlib.solver_";
    private static final String DIR = "/no/such/solver/dir";

    /** A class lookup that knows only the given class names (any class stands in for them) */
    private static Function<String, Class<?>> known(String... names) {
        Set<String> set = Set.of(names);
        return n -> set.contains(n) ? Object.class : null;
    }

    private static Properties props(String... keyValues) {
        Properties p = new Properties();
        for (int i = 0; i < keyValues.length; i += 2) p.setProperty(P + keyValues[i], keyValues[i + 1]);
        return p;
    }

    private static Resolution resolve(Properties props, String name, String exec, Function<String, Class<?>> lookup)
            throws ISolver.CreationException {
        return SolverResolver.resolve(props, name, exec, "linux", DIR, lookup);
    }

    @Test
    public void platformAdapterBeforePlainAdapter() throws Exception {
        Properties p = props("s.adapter.linux", "a.Linux", "s.adapter", "a.Plain");
        Assert.assertEquals("a.Linux", resolve(p, "s", null, known("a.Linux", "a.Plain")).adapterClassName());
        Assert.assertEquals("a.Plain", SolverResolver.resolve(p, "s", null, "macos", DIR, known("a.Linux", "a.Plain")).adapterClassName());
    }

    @Test
    public void missingConfiguredAdapterIsAnError() {
        // reported, not replaced by the naming convention's class
        try {
            resolve(props("s.adapter", "a.Missing"), "s", null, known("org.smtlib.solvers.Solver_s"));
            Assert.fail("expected a CreationException");
        } catch (ISolver.CreationException e) {
            Assert.assertTrue(e.getMessage(), e.getMessage().contains("a.Missing"));
            Assert.assertTrue(e.getMessage(), e.getMessage().contains("org.smtlib.solver_s.adapter"));
        }
    }

    /** An adapter class that SMT cannot access (it is not public) */
    static class Inaccessible {
        public Inaccessible(SMT.Configuration smtConfig, String executable) {}
    }

    @Test
    public void inaccessibleAdapterIsReported() {
        SMT.Configuration config = new SMT.Configuration();
        config.props = props("s.adapter", Inaccessible.class.getName());
        try {
            config.createSolver("s", null);
            Assert.fail("expected a CreationException");
        } catch (ISolver.CreationException e) {
            Assert.assertTrue(e.getMessage(), e.getMessage().startsWith("The adapter class " + Inaccessible.class.getName()
                    + " or its constructor is not accessible"));
        }
    }

    @Test
    public void namingConvention() throws Exception {
        String cls = "org.smtlib.solvers.Solver_cvc5_1_3_2";
        Assert.assertEquals(cls, resolve(null, "cvc5-1.3.2", null, known(cls)).adapterClassName());
    }

    /** #259: a version takes its family's adapter from the properties; z3 has no hard-coded fallback */
    @Test
    public void versionTakesItsFamilysAdapter() throws Exception {
        String cls = "org.smtlib.solvers.Solver_z3_recent";
        Assert.assertEquals(cls, resolve(props("z3.adapter", cls), "z3-9.9.9", null, known(cls)).adapterClassName());
        Assert.assertEquals("org.smtlib.solvers.Solver_smt", resolve(null, "z3-9.9.9", null, known(cls)).adapterClassName());
    }

    /** #259: a class at an intermediate level comes before a property at a less specific one */
    @Test
    public void intermediateLevelClassBeforeFamilyProperty() throws Exception {
        String series = "org.smtlib.solvers.Solver_z3_4_3";
        Resolution r = resolve(props("z3.adapter", "a.Family"), "z3-4.3.7", null, known(series, "a.Family"));
        Assert.assertEquals(series, r.adapterClassName());
    }

    /** #259: the command is inherited from a less specific level; the executable is not */
    @Test
    public void commandIsInheritedButNotTheExecutable() throws Exception {
        Resolution r = resolve(props("s.command", "java,-jar,%exec%", "s.exec", "s-1.0.jar"), "s-2.0", null, known());
        Assert.assertArrayEquals(new String[]{"java", "-jar", DIR + "/s-2.0"}, r.command());
    }

    @Test
    public void genericFallback() throws Exception {
        Resolution r = resolve(null, "newsolver", null, known());
        Assert.assertEquals("org.smtlib.solvers.Solver_smt", r.adapterClassName());
        Assert.assertEquals(org.smtlib.solvers.Solver_smt.class, r.adapterClass());
    }

    @Test
    public void testPseudoSolver() throws Exception {
        Resolution r = resolve(props("test.exec", "ignored"), "test", "given", known());
        Assert.assertEquals(org.smtlib.solvers.Solver_test.class, r.adapterClass());
        Assert.assertEquals("given", r.executable());
        Assert.assertNull(r.command());
    }

    @Test
    public void solverNameIsReported() throws Exception {
        Assert.assertEquals("cvc5-1.3.2", resolve(null, "cvc5-1.3.2", null, known()).solvername());
    }

    @Test
    public void emptyCommandIsAnError() {
        try {
            resolve(props("s.command", ",,"), "s", null, known());
            Assert.fail("expected a CreationException");
        } catch (ISolver.CreationException e) {
            Assert.assertTrue(e.getMessage(), e.getMessage().contains("has no content"));
        }
    }

    /** An empty or blank .command counts as none, as a blank .exec does */
    @Test
    public void emptyCommandCountsAsNone() throws Exception {
        for (String value : new String[]{"", "  "}) {
            Resolution r = resolve(props("s.command", value, "s.exec", "s-1.0"), "s", null, known());
            Assert.assertNull(r.command());
            Assert.assertEquals(DIR + "/s-1.0", r.executable());
            Assert.assertEquals(DIR + "/s", resolve(props("s.command", value), "s", null, known()).executable());
        }
    }

    @Test
    public void executableLookupOrder() throws Exception {
        Properties p = props("s.exec.linux", "s-linux", "s.exec", "s-plain");
        Assert.assertEquals(DIR + "/s-linux", resolve(p, "s", null, known()).executable());
        Assert.assertEquals(DIR + "/s-plain", SolverResolver.resolve(p, "s", null, "windows", DIR, known()).executable());
        // the caller's executable wins, and an absolute path is used as given ("/abs" is not
        // absolute on Windows, so make one that is everywhere)
        String abs = new java.io.File("abs-solver").getAbsolutePath();
        Assert.assertEquals(abs, resolve(p, "s", abs, known()).executable());
        // a blank .exec counts as none: the solver name is the executable
        Assert.assertEquals(DIR + "/s", resolve(props("s.exec", "  "), "s", null, known()).executable());
    }

    @Test
    public void execPlaceholderSubstitution() throws Exception {
        Resolution r = resolve(props("s.command", "java,-jar,%exec%,-q", "s.exec", "s.jar"), "s", null, known());
        Assert.assertArrayEquals(new String[]{"java", "-jar", DIR + "/s.jar", "-q"}, r.command());
    }

    @Test
    public void argv0Substitution() throws Exception {
        Resolution r = resolve(props("s.command", "s,--lang,smt2", "s.exec", "s-1.0"), "s", null, known());
        Assert.assertArrayEquals(new String[]{DIR + "/s-1.0", "--lang", "smt2"}, r.command());
    }

    @Test
    public void commandWithoutExecutableIsUnchanged() throws Exception {
        Resolution r = resolve(props("s.command", "s,--lang,smt2"), "s", null, known());
        Assert.assertArrayEquals(new String[]{"s", "--lang", "smt2"}, r.command());
        Assert.assertNull(r.executable());
    }

    /** A solver launched by a command, own or inherited (#259), has no executable to check for */
    @Test
    public void commandLaunchedSolverHasNoExecutableToCheck() {
        SMT smt = new SMT();
        smt.smtConfig.props = props("s.command", "java,-jar,%exec%", "s.exec", "s.jar");
        Assert.assertNull(smt.resolveExecutableForSolver("s"));
        Assert.assertNull(smt.resolveExecutableForSolver("s-2.0"));
    }

    @Test
    public void configuredExecutable() {
        Properties p = props("s.exec.linux", "s-linux", "s.exec", "s-plain", "b.exec", " ");
        Assert.assertEquals("s-linux", SolverResolver.configuredExecutable(p, "s", "linux"));
        Assert.assertEquals("s-plain", SolverResolver.configuredExecutable(p, "s", "macos"));
        Assert.assertNull(SolverResolver.configuredExecutable(p, "b", "linux"));
        Assert.assertNull(SolverResolver.configuredExecutable(null, "s", "linux"));
    }
}
