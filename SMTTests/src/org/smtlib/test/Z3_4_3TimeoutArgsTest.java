package org.smtlib.test;

import java.lang.reflect.Method;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.SMT;
import org.smtlib.solvers.Solver_z3_4_3;

/** z3-4.3's timeout flags take whole seconds: a fractional timeout rounds up, as in the other
 *  adapters, rather than truncating to 0, which z3 reads as no limit (#258). */
public class Z3_4_3TimeoutArgsTest {

    private static String[] args(double timeout, double timeoutTotal, boolean isWindows) throws Exception {
        SMT.Configuration config = new SMT.Configuration();
        config.timeout = timeout;
        config.timeoutTotal = timeoutTotal;
        Method m = Solver_z3_4_3.class.getDeclaredMethod("withTimeoutArgs", String[].class, SMT.Configuration.class, boolean.class);
        m.setAccessible(true);
        return (String[])m.invoke(null, new String[] { "z3" }, config, isWindows);
    }

    @Test
    public void fractionalTimeoutsRoundUp() throws Exception {
        Assert.assertArrayEquals(new String[] { "z3", "-t:1", "-T:3" }, args(0.5, 2.5, false));
        Assert.assertArrayEquals(new String[] { "z3", "/t:1", "/T:3" }, args(0.5, 2.5, true));
    }

    @Test
    public void wholeTimeoutsAreUnchanged() throws Exception {
        Assert.assertArrayEquals(new String[] { "z3", "-t:2", "-T:7" }, args(2, 7, false));
    }
}
