import java.util.LinkedList;
import java.util.List;

import org.smtlib.*;
import org.smtlib.command.C_declare_fun;

/** An example of the jSMTLIB API: parsing, building and printing commands, and running a script on a solver. */
public class APIExample {

    /** Runs the example; the solver directory comes from the SMT_SOLVER_DIR environment variable. */
    public static void main(String... args) {
        SMT smt = new SMT();
        String solvers = System.getenv("SMT_SOLVER_DIR");
        if (solvers == null) {
            System.err.println("ERROR: SMT_SOLVER_DIR environment variable is not set");
            System.exit(1);
        }
        if (!new java.io.File(solvers).isDirectory()) {
            System.err.println("ERROR: SMT_SOLVER_DIR directory does not exist: " + solvers);
            System.exit(1);
        }
        // A bare name relative to SMT_SOLVER_DIR, not solvers + "/z3-5.1.0": createSolver()
        // itself resolves a relative executable against SMT_SOLVER_DIR (see
        // SMT.Configuration#createSolver / SMT#resolveExecutablePath), so pre-resolving it
        // here would get it resolved a second time, doubling the SMT_SOLVER_DIR prefix.
        String z3exec = "z3-5.1.0";
        
        
        try {
            // Parsing from a string
            IExpr.IFactory efactory = smt.smtConfig.exprFactory;
            ISource source = smt.smtConfig.smtFactory.createSource(new CharSequenceReader(new java.io.StringReader("(set-option :produce-models true)(set-logic QF_UF)(declare-fun p () Bool)")),null);
            IParser parser = smt.smtConfig.smtFactory.createParser(smt.smtConfig,source);
            ICommand command0 = parser.parseCommand();
            System.out.println(smt.smtConfig.defaultPrinter.toString(command0));
            ICommand command1 = parser.parseCommand();
            ICommand command2 = parser.parseCommand();
            if (!parser.isEOD()) {
                System.out.println("Expected parser to be at EOD");
            }
            
            // Parsing with an error
            source = smt.smtConfig.smtFactory.createSource(new CharSequenceReader(new java.io.StringReader("(assert )")),null);
            parser = smt.smtConfig.smtFactory.createParser(smt.smtConfig,source);
            ICommand c = parser.parseCommand();
            System.out.println(c instanceof ICommand.Ierror ? "BAD COMMAND" : "GOOD COMMAND");
            
            // Constructing ASTs directly
            IExpr.ISymbol p = efactory.symbol("p");
            IExpr notp = efactory.fcn(efactory.symbol("not"),p);
            IExpr and = efactory.fcn(efactory.symbol("and"),p,notp);
            ICommand command3 = smt.smtConfig.commandFactory.assertCommand(and);
            ICommand command4 = new org.smtlib.command.C_exit();
            
            // Printing an AST
            IPrinter printer = smt.smtConfig.defaultPrinter;
            System.out.println(printer.toString(and));
            System.out.println(printer.toString(command1));
            System.out.println(printer.toString(command3));
            
            // Assemble a script
            ICommand.IScript script = smt.smtConfig.commandFactory.script();
            script.add(command1);
            script.add(command2);
            script.add(command3);
            script.add(command4);
            
            // Execute the script
            ISolver solver = smt.smtConfig.createSolver("z3-5.1.0", z3exec);
            solver.start();
            IResponse response = script.execute(solver);
            System.out.println(printer.toString(response));

            // Type-checking a script
            IExpr.ISymbol q = efactory.symbol("q");
            script = smt.smtConfig.commandFactory.script();
            script.add(command1);
            script.add(command2);
            script.add(smt.smtConfig.commandFactory.assertCommand(q));
            script.add(command4);
            solver = smt.smtConfig.createSolver("z3-5.1.0", z3exec);
            solver.start();
            response = script.execute(solver);
            System.out.println(printer.toString(response));
            solver.forceExit(); // script stopped at error before exit command ran

            // Execute commands directly
            // THIS API WILL BE CHANGING
            ISort.IFactory sortfactory = smt.smtConfig.sortFactory;
            ISort boolsort = sortfactory.createSortExpression(efactory.symbol("Bool"));
            solver = smt.smtConfig.createSolver("z3-5.1.0", z3exec);
            solver.start();
            IResponse r = solver.set_logic(null,"QF_UF");
            r = solver.declare_fun(new C_declare_fun(p,new java.util.LinkedList<ISort>(),boolsort));
            r = solver.assertExpr(and);
            r = solver.check_sat();
            System.out.println(printer.toString(r));
            solver.exit(); // no exit command in this script
            // solver.start()?  solver.exit()????, restarting solver?
            // comment on toString directly on ASTs?t

            // typechecking?

            // Bit-vector and model example
            List<IExpr.IIndex> nums = new LinkedList<IExpr.IIndex>();
            nums.add(efactory.numeral(32)); // TODO - room for improvement in ease of use here...
            ISort bv32 = sortfactory.createSortExpression(efactory.id(efactory.symbol("BitVec"),nums));
            solver = smt.smtConfig.createSolver("z3-5.1.0", z3exec);
            solver.start();
            solver.set_option(efactory.keyword(":produce-models"),efactory.symbol("true"));
            r = solver.set_logic(null,"QF_BV");
            r = solver.declare_fun(new C_declare_fun(efactory.symbol("pb"),new java.util.LinkedList<ISort>(),bv32));
            r = solver.declare_fun(new C_declare_fun(efactory.symbol("pc"),new java.util.LinkedList<ISort>(),bv32));

            solver.push(1);
            r = solver.assertExpr(
                    efactory.fcn(efactory.symbol("="),efactory.symbol("pc"),efactory.fcn(efactory.symbol("bvnot"),efactory.symbol("pb"))));
            r = solver.check_sat();
            System.out.println(printer.toString(r));
            r = solver.get_value(efactory.symbol("pb"),efactory.symbol("pc"));
            System.out.println(printer.toString(r));
            
            r = solver.assertExpr(
                    efactory.fcn(efactory.symbol("="),efactory.symbol("pb"),efactory.binary("01001010010100101001010010100111")));
            r = solver.check_sat();
            System.out.println(printer.toString(r));
            r = solver.get_value(efactory.symbol("pb"),efactory.symbol("pc"));
            System.out.println(printer.toString(r));
            solver.pop(1);
            solver.exit();
            
            System.out.println("END");
            
        } catch (java.io.IOException e) {
            // Can happen if the ISource is reading from a file
        } catch (IParser.ParserException e) {
            System.out.println(e.getMessage());
        } catch (ISolver.CreationException e) {
            System.out.println(e.getMessage());
        }
    }
}
