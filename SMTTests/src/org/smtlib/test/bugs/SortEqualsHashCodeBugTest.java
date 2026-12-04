package org.smtlib.test.bugs;

import java.util.Collections;
import java.util.concurrent.TimeUnit;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.Timeout;
import org.smtlib.IExpr.INumeral;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.ISort;
import org.smtlib.ISort.IAbbreviation;
import org.smtlib.ISort.IApplication;
import org.smtlib.ISort.IFamily;
import org.smtlib.SMT;

/**
 * A user-defined alias and its expansion are the same sort ({@code sameSort} expands abbreviations before
 * comparing), in both directions. Originally (#70) this pinned down that {@code Application.hashCode()}
 * mirrored the expanding {@code equals()}; since #187 node equality is identity, and the content comparison
 * is {@code sameSort}.
 * <p>
 * Built directly via the sort factory (an abbreviation "MyAlias" for a 0-ary family "Base"), rather than
 * through define-sort and a real parse.
 */
public class SortEqualsHashCodeBugTest {

    @Rule public Timeout timeout = new Timeout(1, TimeUnit.MINUTES);

    @Test
    public void aliasAndItsExpansionAreTheSameSort() throws Exception {
        SMT.Configuration config = new SMT.Configuration();
        ISymbol baseName = config.exprFactory.symbol("Base");
        INumeral zero = config.exprFactory.numeral(0L);

        // "Base": a plain 0-ary sort family (e.g. playing the role of a concrete sort like Int).
        IFamily baseFamily = config.sortFactory.createSortFamily(baseName, zero, null);
        IApplication baseApp = config.sortFactory.createSortExpression(baseName, new ISort[0]);
        baseApp.definition(baseFamily);

        // "MyAlias": a parameterless abbreviation for Base (as define-sort would create).
        ISymbol aliasName = config.exprFactory.symbol("MyAlias");
        IAbbreviation aliasAbbrev = config.sortFactory.createSortAbbreviation(
                aliasName, Collections.emptyList(), baseApp);
        IApplication aliasApp = config.sortFactory.createSortExpression(aliasName, new ISort[0]);
        aliasApp.definition(aliasAbbrev);

        Assert.assertTrue(baseApp.sameSort(aliasApp));
        Assert.assertTrue(aliasApp.sameSort(baseApp));
    }
}
