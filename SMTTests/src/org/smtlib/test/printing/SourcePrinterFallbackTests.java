package org.smtlib.test.printing;

import java.io.StringWriter;
import java.util.ArrayList;
import java.util.List;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.ICommand;
import org.smtlib.IExpr;
import org.smtlib.INode;
import org.smtlib.IResponse;
import org.smtlib.ISort;
import org.smtlib.IVisitor;
import org.smtlib.SMT;
import org.smtlib.ext.C_exec;
import org.smtlib.impl.Pos;
import org.smtlib.sexpr.Printer;
import org.smtlib.sexpr.Sexpr;
import org.smtlib.sexpr.SourcePrinter;

/** Nodes without source, which SourcePrinter prints as Printer does (#92) */
public class SourcePrinterFallbackTests {

    private final SMT.Configuration config = new SMT().smtConfig;
    private final IExpr.IFactory f = config.exprFactory;
    private final ISort.IFactory sf = config.sortFactory;
    private final IResponse.IFactory rf = config.responseFactory;

    private void check(INode n) {
        Assert.assertEquals(Printer.write(config, n), SourcePrinter.write(config, n));
    }

    /** Nodes of every kind that parseCommand does not give source to, built in code */
    @Test
    public void codeBuiltNodesPrintAsPrinterPrintsThem() throws Exception {
        IExpr.ISymbol x = f.symbol("x");
        IExpr.ISymbol p = f.symbol("p");
        ISort intSort = sf.createSortExpression(f.symbol("Int"));
        ISort boolSort = sf.createSortExpression(f.symbol("Bool"));
        ISort.IParameter param = sf.createSortParameter(f.symbol("T"));
        IExpr.IAttribute<?> attr = f.attribute(f.keyword(":note"), f.unquotedString("a b"));
        ICommand.IScript script = config.commandFactory.script(null, List.of(new org.smtlib.command.C_check_sat()));
        List<INode> nodes = new ArrayList<>(List.of(
                f.numeral(5), f.decimal("1.5"), f.binary("101"), f.hex("1F"), f.unquotedString("s"),
                f.keyword(":k"), f.error("bad"), f.sortDeclaration(x, f.numeral(1)),
                sf.createSortFamily(x, f.numeral(2), null), param,
                sf.createSortAbbreviation(x, List.of(param), sf.createSortExpression(f.symbol("Array"), param, intSort)),
                sf.createFcnSort(new ISort[] { intSort }, boolSort),
                f.logic(f.symbol("L"), List.of(attr)), f.theory(f.symbol("Th"), List.of(attr)),
                rf.success(), rf.error("msg"), rf.get_info_response(attr),
                rf.get_proof_response(new Sexpr.Seq(List.<org.smtlib.sexpr.ISexpr>of(f.symbol("a"), f.symbol("b")))),
                rf.get_value_response(List.of(rf.pair(x, f.numeral(3)))),
                rf.get_assignment_response(List.of(rf.pair(p, true))),
                rf.get_unsat_assumptions_response(List.of(p)),
                rf.get_unsat_core_response(List.of(p)),
                rf.get_assertions_response(List.of(x)),
                script, new C_exec(script)));
        for (INode n : nodes) check(n);
    }

    /** A code-built tree is laid out as parsed text is (#229) */
    @Test
    public void codeBuiltTreeIsLaidOut() throws Exception {
        IExpr conj = f.fcn(f.symbol("and"), f.symbol("alpha"), f.symbol("beta"), f.symbol("gamma"), f.symbol("delta"));
        ICommand c = new org.smtlib.command.C_assert(f.fcn(f.symbol("=>"), conj, f.symbol("epsilon")));
        String text = "(assert (=> (and alpha beta gamma delta) epsilon))";
        Assert.assertEquals(text, SourcePrinter.write(config, c, SourcePrinter.Trivia.NOTRIVIA, 0));
        String laidOut = SourcePrinter.write(config, c, SourcePrinter.Trivia.NOTRIVIA, 30);
        Assert.assertTrue(laidOut, laidOut.contains("\n"));
        Assert.assertEquals(SourcePrinter.format(config, text, SourcePrinter.Trivia.NOTRIVIA, 30, 2), laidOut + "\n");
    }

    /** A response that is not IPosable reaches Printer's fallback, which reports it */
    @Test
    public void undelegatedResponseIsReportedByBoth() {
        IResponse r = new IResponse() {
            @Override public boolean isOK() { return true; }
            @Override public boolean isError() { return false; }
            @Override public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
        };
        Assert.assertTrue(SourcePrinter.write(config, r).startsWith("(:error \"Undelegated IResponse"));
        check(r);
    }

    /** A command with no specific visit method that does not extend Command has no printed
     *  form; Printer's fallback reports it (#79) */
    @Test
    public void commandNotExtendingCommandIsReportedByBoth() {
        ICommand c = new ICommand() {
            @Override public String commandName() { return "foreign"; }
            @Override public org.smtlib.IPos pos() { return null; }
            @Override public void setPos(org.smtlib.IPos p) {}
            @Override public IResponse execute(org.smtlib.ISolver solver) { return rf.success(); }
            @Override public <T> T accept(IVisitor<T> v) throws IVisitor.VisitorException { return v.visit(this); }
        };
        Assert.assertTrue(Printer.write(config, c), Printer.write(config, c).startsWith("(:error \"No printed form for "));
        check(c);
    }

    /** A parsed leaf whose position is gone, or has no source, prints as Printer prints it */
    @Test
    public void leafWithoutSourcePrintsAsPrinterPrintsIt() throws Exception {
        SourceTokens.Parsed parsed = SourceTokens.parse(config, "(assert x)");
        IExpr x = ((ICommand.Iassert) parsed.commands().get(0)).expr();
        ((org.smtlib.IPos.IPosable) x).setPos(null);
        check(x);
        ((org.smtlib.IPos.IPosable) x).setPos(new Pos(0, 1, null));
        check(x);
        Assert.assertEquals("x", SourcePrinter.write(config, x));
    }

    @Test
    public void newPrinterAndToStringPrintSource() throws Exception {
        config.sourceTokens = true;
        SourceTokens.Parsed parsed = SourceTokens.parse(config, "(assert  (and x  y))");
        ICommand c = parsed.commands().get(0);
        SourcePrinter sp = new SourcePrinter(config, new StringWriter());
        StringWriter w = new StringWriter();
        Printer np = sp.newPrinter(w);
        Assert.assertTrue(np instanceof SourcePrinter);
        c.accept(np);
        Assert.assertEquals("(assert  (and x  y))", w.toString());
        Assert.assertEquals("(assert  (and x  y))", sp.toString(c));
    }
}
