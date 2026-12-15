/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib.solvers;

import java.util.*;

import org.smtlib.*;
import org.smtlib.ICommand.*;
import org.smtlib.IExpr.*;
import org.smtlib.impl.Response;

/** This class is a Solver implementation that simply type-checks formulae and checks that
 * commands are used correctly; it does not do any proving.
 */
public class Solver_test implements ISolver {

    @Override
    public String solverName() { return "test"; }

    /** A reference to the configuration used by this SMT instance. */
    protected SMT.Configuration smtConfig;

    /** Returns the reference to the configuration currently in use. */
    @Override
    public SMT.Configuration smt() { return smtConfig; }

    /** The symbol table used by this solver */
    protected SymbolTable symTable;

    /** The symbol table used by this solver: what it has declared and defined, for tools that
     *  inspect it (the what command, the LSP server) */
    public SymbolTable symbolTable() { return symTable; }

    /** The solver's assertion set stack, one frame per push level, top first. Once the logic
     *  is set it always has at least one frame: start() and reset() add the base frame and
     *  pop() cannot remove it. The base frame holds the assertions made outside any push.
     *  Declarations live in symTable, which has one more frame: each frame here pairs with
     *  the symTable frame of the same level (the base frame with its primary frame), and
     *  symTable's bottom, background frame holds the logic's symbols and the global
     *  declarations. */
    protected List<List<IExpr>> assertionSetStack = new LinkedList<List<IExpr>>();

    /** Internal state variable - set non-null once the logic is set. */
    protected String logicSet = null;

    /** Internal state variable - set to sat, unsat, unknown when check-sat is run
     * and then to null whenever an additional push, pop, assert, declare- or define-
     * command is executed.  This is used in checking those commands that depend on the
     * above set of conditions.
     */
    protected /*@Nullable*/IResponse checkSatStatus = null;

    /** The value of {@code smtConfig.nosuccess} when the solver started */
    protected boolean nosuccessAtStart;

    /** The SMT-LIB version when the solver started */
    protected SMT.Configuration./*@Nullable*/ SMTLIB smtlibAtStart;

    /** The output channels when the solver started */
    protected java.io.PrintStream outAtStart, diagAtStart;

    /** Applies the command-line settings that correspond to SMT-LIB options, at start and again after each
     *  (reset), as AbstractSolver.applyStartupSettings does: -q, --out, --diag, --seed and --set-option. Returns an
     *  error if a --set-option option is rejected, else null. */
    protected /*@Nullable*/ IResponse applyStartupSettings() {
        smtConfig.nosuccess = nosuccessAtStart;
        smtConfig.smtlib = smtlibAtStart;
        smtConfig.log.setChannels(outAtStart, diagAtStart);
        if (smtConfig.seed != 0) options.put(Utils.RANDOM_SEED, smtConfig.exprFactory.numeral(smtConfig.seed));
        return smtConfig.applySetOptions(this);
    }

    @Override
    public /*@Nullable*/IResponse checkSatStatus() { return checkSatStatus; }

    /** The current values of the options for this solver. */
    protected Map<String,IAttributeValue> options = new HashMap<String,IAttributeValue>();

    /** The values given by set-info, kept apart from options (#233) */
    protected Map<String,IAttributeValue> infos = new HashMap<String,IAttributeValue>();



    /** Constructor for an instance of this test solver class; the second argument is ignored - it is 
     * present just for uniformity with other solvers, for which that argument is a path to the relevant
     * executable.  This constructor is called by reflection, upon knowing the name of the solver ("test").
     * @param smtConfig a reference to the configuration instance in use
     * @param exec the executable for the solver, ignored for the case of this test solver
     */
    public Solver_test(SMT.Configuration smtConfig, String exec) {
        this.smtConfig = smtConfig;
        putDefaults(options, smtConfig.utils);
        this.symTable = new SymbolTable(smtConfig);
    }

    protected boolean isGlobal() {
        return smtConfig.utils.isOption(Utils.GLOBAL_DECLARATIONS) && Content.is(options.get(Utils.GLOBAL_DECLARATIONS), Utils.TRUE);
    }

    /** Puts the default option values in options, except for options a later SMT-LIB version introduced,
     *  whose defaults get_option gives only if the configured version has them (#201) */
    static void putDefaults(Map<String,IAttributeValue> options, Utils utils) {
        options.putAll(utils.defaults);
        // their defaults depend on the version, known only once a script sets it (see optionValue)
        options.keySet().removeAll(Utils.optionSince.keySet());
        options.keySet().removeAll(Utils.optionUntil.keySet());
    }

    /** The value of the option: as set, else its default if the configured version has it, else null */
    static /*@Nullable*/ IAttributeValue optionValue(Map<String,IAttributeValue> options, Utils utils, String option) {
        IAttributeValue value = options.get(option);
        return value != null || !utils.isOption(option) ? value : utils.defaults.get(option);
    }

    /** No process to start: overrides AbstractSolver.start() */
    @Override
    public IResponse start() {
        nosuccessAtStart = smtConfig.nosuccess;
        smtlibAtStart = smtConfig.smtlib;
        outAtStart = smtConfig.log.getOut();
        diagAtStart = smtConfig.log.getDiag();
        assertionSetStack.add(0,new LinkedList<IExpr>());
        IResponse r = applyStartupSettings();
        if (r != null) return r;
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#start " + solverName());
        return smtConfig.responseFactory.success();
    }

    @Override
    public IResponse reset() {
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#reset " + solverName());
        assertionSetStack.clear();
        assertionSetStack.add(0,new LinkedList<IExpr>());
        symTable.clear(false);
        logicSet = null;
        // Set all options and info to default values
        putDefaults(options, smtConfig.utils);
        infos.clear();
        checkSatStatus = null;
        IResponse r = applyStartupSettings();
        return r != null ? r : smtConfig.responseFactory.success();
    }

    @Override public void comment(String comment) {
        // No action
    }

    @Override
    public IResponse reset_assertions() {
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#reset-assertions");
        // Before set-logic there are no assertions to reset
        if (logicSet == null) return smtConfig.responseFactory.success();
        // Remove all pushed frames
        IResponse r = pop(assertionSetStack.size()-1);
        // Remove assertions, but not necessarily global declarations
        try {
            for (IExpr e: assertionSetStack.get(0)) TypeChecker.clearSorts(e);
        } catch (IVisitor.VisitorException e) {
            Utils.jacocoNeverExecuted(); // clearSorts does not throw
            // ignore - clearing sorts is best-effort hygiene, not correctness-critical
        }
        assertionSetStack.get(0).clear();
        if (!isGlobal()) {
            symTable.clear(true);
        }
        return r;
    }

    /** Whether exit (or forceExit) has been executed */
    private boolean exited = false;

    /** Once exited, every command but exit (and a comment) answers as a process-based solver's would; a
     *  set-info :smt-lib-version that is not the first command since start or reset is an error (#207) */
    @Override
    public IResponse execute(ICommand cmd) {
        if (exited && !(cmd instanceof Iexit) && !(cmd instanceof Icomment)) {
            return smtConfig.responseFactory.error(AbstractSolver.SOLVER_EXITED);
        }
        IResponse misplaced = AbstractSolver.misplacedVersion(smtConfig, cmd, smtlibVersionAllowed);
        IResponse r = misplaced != null ? misplaced : cmd.execute(this);
        smtlibVersionAllowed = AbstractSolver.versionAllowedAfter(cmd, r, smtlibVersionAllowed);
        return r;
    }

    /** Whether a set-info :smt-lib-version may be executed next (see AbstractSolver.versionAllowedAfter) */
    private boolean smtlibVersionAllowed = true;

    @Override
    public IResponse exit() {
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#exit " + solverName());
        exited = true;
        return smtConfig.responseFactory.success();
    }

    @Override
    public void forceExit() {
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#forceexit " + solverName());
        exited = true;
    }

    @Override
    public IResponse echo(IStringLiteral arg) {
        return arg;
    }

    @Override
    public IResponse assertExpr(IExpr expr) {
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#assert " + expr);
        if (logicSet == null) {
            return smtConfig.responseFactory.error("The logic must be set before an assert command is issued");
        }
        List<IResponse> errs = TypeChecker.checkAssertion(this.symTable,expr,isGlobal());
        if (errs != null && !errs.isEmpty()) {
            // The SMT-LIB response protocol accommodates only one response per command --
            // (error <string>) is a single object, not a list -- so at most one error message
            // can ever be returned here regardless of how many TypeChecker actually found.
            // Real solvers (z3, cvc5, yices2, SMTInterpol -- confirmed directly against each)
            // appear to fail-fast: they stop at the first problem encountered while
            // elaborating an asserted expression and never discover, let alone report, any
            // later ones in the same command. TypeChecker.checkAssertion(), by contrast,
            // does a full pass and can return multiple errors when several are present;
            // returning only errs.get(0) here matches that real-solver fail-fast behavior
            // rather than being a shortcut that should eventually return the rest -- there is
            // no wire format for "the rest" to be returned in.
            return errs.get(0);
        }
        assertionSetStack.get(0).add(expr);
        checkSatStatus = null;
        return smtConfig.responseFactory.success();
    }

    @Override
    public IResponse get_assertions() {
        if (logicSet == null) {
            return smtConfig.responseFactory.error("The logic must be set before a get-assertions command is issued");
        }
        if (!smtConfig.relax && !Content.is(get_option(smtConfig.exprFactory.keyword(Utils.produceAssertionsKey(smtConfig))), Utils.TRUE)) {
            return smtConfig.responseFactory.error("The get-assertions command is only valid if " + Utils.produceAssertionsKey(smtConfig) + " has been enabled");
        }
        List<IExpr> combined = new LinkedList<IExpr>();
        Iterator<List<IExpr>> iter = assertionSetStack.listIterator();
        addAssertions(combined,iter);
        return smtConfig.responseFactory.get_assertions_response(combined);
    }

    /** This method adds all the IExpr items in the lists produced from the iter argument into
     * the list referenced by the combined argument; the resulting order is to have the items on the
     * end of the iter sequence added first into the combined list.
     * @param combined the resulting combined, in-order, sequence of 
     * @param iter an iterator producing a sequence of Lists of IExpr
     */
    private void addAssertions(List<IExpr> combined, Iterator<List<IExpr>> iter) {
        if (iter.hasNext()) {
            List<IExpr> list = iter.next();
            addAssertions(combined,iter);
            combined.addAll(list);
        }
    }

    @Override
    public IResponse check_sat() {
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#check-sat");
        if (logicSet == null) {
            return smtConfig.responseFactory.error("The logic must be set before a check-sat command is issued");
        }
        checkSatStatus = statusResult();
        return checkSatStatus;
    }

    /** Since this solver never actually proves anything, check-sat/check-sat-assuming never
     * error out on a status mismatch the way a real solver is expected to; instead, if :status
     * has been declared via set-info, they adopt that value (sat/unsat/unknown) as their own
     * result, otherwise returning unknown. This lets tests exercise the get-model/get-value/
     * get-proof/get-unsat-core/get-unsat-assumptions/get-assignment preconditions (which all
     * depend on the check-sat result) without a real proving solver. */
    private IResponse statusResult() {
        IAttributeValue status = infos.get(Utils.STATUS.value());
        if (Content.is(status, Response.SAT)) return smtConfig.responseFactory.sat();
        if (Content.is(status, Response.UNSAT)) return smtConfig.responseFactory.unsat();
        return smtConfig.responseFactory.unknown();
    }

    @Override
    public IResponse check_sat_assuming(IExpr ... exprs) {
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#check-sat-assuming");
        if (logicSet == null) {
            return smtConfig.responseFactory.error("The logic must be set before a check-sat-assuming command is issued");
        }
        for (IExpr e: exprs) {
            List<IResponse> responses = TypeChecker.check(symTable, e);
            if (!responses.isEmpty()) return responses.get(0); // FIXME - return all errors (#116)
        }

        checkSatStatus = statusResult();
        return checkSatStatus;
    }

    @Override
    public IResponse get_value(IExpr... terms) {
        if (terms.length == 0) return smtConfig.responseFactory.error(org.smtlib.command.C_get_value.NO_TERMS);
        for (IExpr term: terms) {
            List<IResponse> errs = TypeChecker.checkTerm(symTable, term);
            if (!errs.isEmpty()) return errs.get(0);
        }
        if (!Content.is(get_option(smtConfig.exprFactory.keyword(Utils.PRODUCE_MODELS)), Utils.TRUE)) {
            return smtConfig.responseFactory.error("The get-value command is only valid if :produce-models has been enabled");
        }
        if (smtConfig.responseFactory.sat() != checkSatStatus && smtConfig.responseFactory.unknown() != checkSatStatus) {
            return smtConfig.responseFactory.error("A get-value command is valid only after check-sat has returned sat or unknown");
        }
        return smtConfig.responseFactory.unsupported();
    }

    @Override
    public IResponse get_assignment() {
        if (!Content.is(get_option(smtConfig.exprFactory.keyword(Utils.PRODUCE_ASSIGNMENTS)), Utils.TRUE)) {
            return smtConfig.responseFactory.error("The get-assignment command is only valid if :produce-assignments has been enabled");
        }
        if (smtConfig.responseFactory.sat() != checkSatStatus && smtConfig.responseFactory.unknown() != checkSatStatus) {
            return smtConfig.responseFactory.error("The get-assignment command is only valid immediately after check-sat returned sat or unknown");
        }
        return smtConfig.responseFactory.unsupported();
    }

    @Override
    public IResponse get_proof() {
        if (!Content.is(get_option(smtConfig.exprFactory.keyword(Utils.PRODUCE_PROOFS)), Utils.TRUE)) {
            return smtConfig.responseFactory.error("The get-proof command is only valid if :produce-proofs has been enabled");
        }
        if (smtConfig.responseFactory.unsat() != checkSatStatus) {
            return smtConfig.responseFactory.error("The get-proof command is only valid immediately after check-sat returned unsat");
        }
        return smtConfig.responseFactory.unsupported();
    }

    @Override
    public IResponse get_model() {
        if (!Content.is(get_option(smtConfig.exprFactory.keyword(Utils.PRODUCE_MODELS)), Utils.TRUE)) {
            return smtConfig.responseFactory.error("The get-model command is only valid if :produce-models has been enabled");
        }
        if (smtConfig.responseFactory.sat() != checkSatStatus && smtConfig.responseFactory.unknown() != checkSatStatus) {
            return smtConfig.responseFactory.error("The get-model command is only valid immediately after check-sat returned sat or unknown");
        }
        return smtConfig.responseFactory.unsupported();
    }

    @Override
    public IResponse get_unsat_assumptions() {
        if (!Content.is(get_option(smtConfig.exprFactory.keyword(Utils.PRODUCE_UNSAT_ASSUMPTIONS)), Utils.TRUE)) {
            return smtConfig.responseFactory.error("The get-unsat-assumptions command is only valid if :produce-unsat-assumptions has been enabled");
        }
        if (smtConfig.responseFactory.unsat() != checkSatStatus) {
            return smtConfig.responseFactory.error("The get-unsat-assumptions command is only valid immediately after check-sat-assuming returned unsat");
        }
        return smtConfig.responseFactory.unsupported();
    }

    @Override
    public IResponse get_unsat_core() {
        if (!Content.is(get_option(smtConfig.exprFactory.keyword(Utils.PRODUCE_UNSAT_CORES)), Utils.TRUE)) {
            return smtConfig.responseFactory.error("The get-unsat-core command is only valid if :produce-unsat-cores has been enabled");
        }
        if (smtConfig.responseFactory.unsat() != checkSatStatus) {
            return smtConfig.responseFactory.error("The get-unsat-core command is only valid immediately after check-sat returned unsat");
        }
        return smtConfig.responseFactory.unsupported();
    }

    @Override
    public IResponse pop(int number) {
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#pop " + number);
        if (logicSet == null) {
            return smtConfig.responseFactory.error("The logic must be set before a pop command is issued");
        }
        if (number < 0) return smtConfig.responseFactory.error("A numeral may not be negative: " + number);
        if (assertionSetStack.size() <= number) {
            return smtConfig.responseFactory.error("The argument to a pop command is too large: " + number + " vs. a maximum of " + (assertionSetStack.size()-1));
        } else {
            while (--number >= 0) {
                List<IExpr> popped = assertionSetStack.remove(0);
                try {
                    for (IExpr e: popped) TypeChecker.clearSorts(e);
                } catch (IVisitor.VisitorException e) {
                    Utils.jacocoNeverExecuted(); // clearSorts does not throw
                    // ignore - clearing sorts is best-effort hygiene, not correctness-critical
                }
                symTable.pop();
            }
        }
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("###stack size " + assertionSetStack.size());
        checkSatStatus = null;
        return smtConfig.responseFactory.success();
    }

    @Override
    public IResponse push(int number) {
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#push " + number);
        if (logicSet == null) {
            return smtConfig.responseFactory.error("The logic must be set before a push command is issued");
        }
        if (number < 0) return smtConfig.responseFactory.error("A numeral may not be negative: " + number);
        while (--number >= 0) { 
            assertionSetStack.add(0,new LinkedList<IExpr>()); 
            symTable.push(); 
        }
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("###stack size " + assertionSetStack.size());
        checkSatStatus = null;
        return smtConfig.responseFactory.success();
    }

    @Override
    public IResponse set_logic(/*@Nullable*/ IPos pos, String logicName) {
        if (smtConfig.verbose != 0) smtConfig.log.logDiag("#set-logic " + logicName);
        if (logicSet != null) {
            if (!smtConfig.relax) return smtConfig.responseFactory.error("Logic is already set");
            symTable.clear(false);
            assertionSetStack.clear();
            assertionSetStack.add(0,new LinkedList<IExpr>());
            checkSatStatus = null;
        }
        IResponse res = smtConfig.utils.loadLogic(logicName,symTable,pos);
        if (res != null) return res;
        logicSet = logicName;
        return smtConfig.responseFactory.success();
    }

    @Override
    public IResponse set_option(IKeyword key, IAttributeValue value) {
        Utils.requireOptionValue(key, value);
        String option = key.value();
        // an option that is not standard in the configured version (e.g. :expand-definitions from 2.5)
        // is unsupported and changes nothing, as in a compliant solver
        if (!smtConfig.utils.defaults.containsKey(option) || !smtConfig.utils.isOption(option)) {
            return smtConfig.responseFactory.unsupported();
        }
        // a C_set_option can't hold a wrongly typed value, but ISolver.set_option can be given one (#41, #174)
        String invalid = Utils.invalidOptionValue(key, value);
        if (invalid != null) return smtConfig.responseFactory.error(value.pos(), invalid);
        if (Utils.PRINT_SUCCESS.equals(option)) smtConfig.nosuccess = Content.is(value, Utils.FALSE);
        // --relax allows a start-mode-only option to be set after set-logic
        if (logicSet != null && !smtConfig.relax && Utils.startModeOptions.contains(option) && smtConfig.utils.isOption(option)) {
            return smtConfig.responseFactory.error("The value of the " + option + " option must be set before the set-logic command");
        }
        // :verbosity is the solver's option, kept below; it does not change jSMTLIB's --verbose
        if (Utils.DIAGNOSTIC_OUTPUT_CHANNEL.equals(option)) {
            // invalidOptionValue, above, has checked that the value is a string literal
            String name = value instanceof IStringLiteral s ? s.value() : Utils.STDERR;
            try {
                smtConfig.log.setDiagnosticOutputChannel(name);
            } catch (java.io.IOException e) {
                return smtConfig.responseFactory.error(value.pos(),"Failed to open or write to the diagnostic output " + e.getMessage());
            }
        } else if (Utils.REGULAR_OUTPUT_CHANNEL.equals(option)) {
            // invalidOptionValue, above, has checked that the value is a string literal
            String name = value instanceof IStringLiteral s ? s.value() : Utils.STDOUT;
            try {
                smtConfig.log.setRegularOutputChannel(name);
            } catch (java.io.IOException e) {
                return smtConfig.responseFactory.error(value.pos(),"Failed to open or write to the regular output " + e.getMessage());
            }
        }
        options.put(Utils.currentOptionName(smtConfig, option),value);
        return smtConfig.responseFactory.success();
    }

    @Override
    public IResponse get_option(IKeyword key) {
        String option = Utils.currentOptionName(smtConfig, key.value());
        if (Utils.PRINT_SUCCESS.equals(option)) return smtConfig.nosuccess ? Utils.FALSE : Utils.TRUE;
        IAttributeValue value = optionValue(options, smtConfig.utils, option);
        if (value == null) return smtConfig.responseFactory.unsupported();
        return value;
    }

    @Override
    public IResponse set_info(IKeyword key, IAttributeValue value) {
        // set-info takes any attribute and does not affect get-info
        String invalid = Utils.invalidSetInfoValue(key, value);
        if (invalid != null) return smtConfig.responseFactory.error(value == null ? null : value.pos(), invalid);
        infos.put(key.value(),value);
        smtConfig.noteSetInfo(key, value);
        return smtConfig.responseFactory.success();
    }

    @Override
    public IResponse get_info(IKeyword key) {
        IKeyword option = key;
        IAttributeValue lit;
        if (Content.same(Utils.ERROR_BEHAVIOR, option)) {
            lit = smtConfig.exprFactory.symbol(Utils.CONTINUED_EXECUTION);
        } else if (Content.same(Utils.NAME, option)) {
            lit = smtConfig.exprFactory.unquotedString(org.smtlib.Utils.TEST_SOLVER);
        } else if (Content.same(Utils.AUTHORS, option)) {
            lit = smtConfig.exprFactory.unquotedString(Utils.AUTHORS_VALUE);
        } else if (Content.same(Utils.VERSION, option)) {
            lit = smtConfig.exprFactory.unquotedString(Version.version());

        } else if (Content.same(Utils.REASON_UNKNOWN, option)) {
            return smtConfig.responseFactory.unsupported();
        } else if (Content.same(Utils.ALL_STATISTICS, option)) {
            if (checkSatStatus == null) {
                return smtConfig.responseFactory.error("The get-info :all-statistics command is only valid after check-sat has been called");
            }
            return smtConfig.responseFactory.unsupported();
        } else if (Content.same(Utils.ASSERTION_STACK_LEVELS, option)) {
            // assertionSetStack always has one base frame (added by start()/reset()), plus
            // one additional frame per unmatched push -- so size-1 is the push depth.
            lit = smtConfig.exprFactory.numeral(assertionSetStack.size() - 1);
        } else {
            return smtConfig.responseFactory.unsupported();
        }
        IAttribute<?> attr = smtConfig.exprFactory.attribute(key,lit);
        return smtConfig.responseFactory.get_info_response(attr);
    }

    /** The text used for an identifier. */
    protected String encode(IIdentifier id) {
        return id.toString();
    }

    @Override 
    public IResponse declare_const(Ideclare_const cmd) {
        if (logicSet == null) {
            return smtConfig.responseFactory.error(cmd.pos(), "The logic must be set before a declare-const command is issued");
        }
        String encodedName = encode(cmd.symbol());
        List<IResponse> list = TypeChecker.checkFcn(symTable, cmd.symbol(), new LinkedList<ISort>(), cmd.resultSort(),cmd.pos());
        if (list.isEmpty()) {
            ISort.IFcnSort fcnSort = smtConfig.sortFactory.createFcnSort(new ISort[0],cmd.resultSort());
            SymbolTable.Entry entry = new SymbolTable.Entry(cmd.symbol(),fcnSort,null,null);
            // --relax experimentally allows overloading a user-declared symbol (standard
            // SMT-LIB permits this only for background-scope, theory-declared symbols).
            if (symTable.add(entry, isGlobal(), smtConfig.relax)) {
                checkSatStatus = null;
                return smtConfig.responseFactory.success();
            } else {
                return smtConfig.responseFactory.error(cmd.symbol().pos(),"Symbol " + encodedName + " is already defined");
            }
        } else {
            return list.get(0); // FIXME - return all errors (#116)
        }
    }

    @Override
    public IResponse declare_fun(Ideclare_fun cmd) {
        if (logicSet == null) {
            return smtConfig.responseFactory.error(cmd.pos(), "The logic must be set before a declare-fun command is issued");
        }
        // C_declare_fun.parse() always accepts a trailing attribute* and the
        // "(declare-fun par (params) (name sorts attrs))" par-polymorphic form (SMT-LIB's
        // declare-fun has neither production); whether either is actually allowed is decided
        // here, at type-checking time, with a message specific to which extension was used,
        // rather than a parse-time "extraneous material"/"unknown command" one.
        if (cmd.parameters() != null && !smtConfig.relax) {
            return smtConfig.responseFactory.error(cmd.symbol().pos(), "A par-polymorphic function declaration requires --relax");
        }
        if (!cmd.attributes().isEmpty() && !smtConfig.relax) {
            return smtConfig.responseFactory.error(cmd.symbol().pos(), "Function attributes on declare-fun require --relax");
        }
        String encodedName = encode(cmd.symbol());
        List<IResponse> list = TypeChecker.checkFcn(symTable, cmd.symbol(), cmd.parameters(), cmd.argSorts(), cmd.resultSort(), cmd.pos());
        if (list.isEmpty()) {
            ISort.IFcnSort fcnSort = smtConfig.sortFactory.createFcnSort(cmd.argSorts().toArray(new ISort[cmd.argSorts().size()]),cmd.resultSort());
            // cmd.attributes() is never null (empty if none); cmd.parameters() is only ever
            // non-null if --relax was checked above. Passing them straight through lets a
            // user-declared function opt into the same :left-assoc/etc. n-ary sugar and
            // par-polymorphism SymbolTable.lookup() already applies to theory-declared ones.
            SymbolTable.Entry entry = new SymbolTable.Entry(cmd.symbol(),fcnSort,cmd.attributes(),cmd.parameters());
            String bad = symTable.checkAttributes(entry);
            if (bad != null) return smtConfig.responseFactory.error(cmd.symbol().pos(), bad);
            // --relax experimentally allows overloading a user-declared symbol (standard
            // SMT-LIB permits this only for background-scope, theory-declared symbols) --
            // always allowed for a par declaration specifically, since requiring it to also be
            // the sole declaration of its name would be an odd asymmetry (and --relax was
            // already required above to reach this line at all in that case). This is already
            // a type-checking-time rejection ("Symbol X is already defined" below, from
            // symTable.add() returning false), not a parse-time one.
            if (symTable.add(entry, isGlobal(), cmd.parameters() != null || smtConfig.relax)) {
                checkSatStatus = null;
                return smtConfig.responseFactory.success();
            } else {
                return smtConfig.responseFactory.error(cmd.symbol().pos(),"Symbol " + encodedName + " is already defined");
            }
        } else {
            return list.get(0); // FIXME - return all errors (#116)
        }
    }

    @Override
    public IResponse define_const(Idefine_const cmd) {
        return define_fun(cmd);
    }

    @Override
    public IResponse define_fun(Idefine_fun cmd) {
        if (logicSet == null) {
            return smtConfig.responseFactory.error(cmd.pos(), "The logic must be set before a " + cmd.commandName() + " command is issued");
        }
        String encodedName = encode(cmd.symbol());
        // the definition and its body's :named labels share one scope, which endCommandScope ends (#244, #246)
        symTable.push();
        List<IResponse> list = TypeChecker.checkFcn(symTable, cmd.symbol(), cmd.parameters(),cmd.resultSort(),cmd.expression());
        if (list.isEmpty()) {
            ISort args[] = new ISort[cmd.parameters().size()];
            int i = 0;
            for (IExpr.IDeclaration d: cmd.parameters()) {
                args[i++] = d.sort();
            }
            ISort.IFcnSort fcnSort = smtConfig.sortFactory.createFcnSort(args,cmd.resultSort());
            SymbolTable.Entry entry = new SymbolTable.Entry(cmd.symbol(),fcnSort,null,null);
            entry.definition = cmd.expression();
            if (symTable.add(entry, false, false)) {
                symTable.endCommandScope(true, isGlobal());
                checkSatStatus = null;
                return smtConfig.responseFactory.success();
            } else {
                symTable.endCommandScope(false, isGlobal());
                return smtConfig.responseFactory.error(cmd.symbol().pos(),"Symbol " + encodedName + " is already defined");
            }
        } else {
            symTable.endCommandScope(false, isGlobal());
            return list.get(0); // FIXME - return all errors (#116)
        }
    }

    @Override
    public IResponse define_fun_rec(Idefine_fun_rec cmd) {
        if (logicSet == null) {
            return smtConfig.responseFactory.error(cmd.pos(), "The logic must be set before a define-fun-rec command is issued");
        }
        List<IResponse> list = TypeChecker.checkFcnRec(symTable, isGlobal(), cmd.symbol(),
                cmd.parameters(), cmd.resultSort(), cmd.expression());
        if (list.isEmpty()) {
            checkSatStatus = null;
            return smtConfig.responseFactory.success();
        } else {
            return list.get(0);
        }
    }

    @Override
    public IResponse define_funs_rec(Idefine_funs_rec cmd) {
        if (logicSet == null) {
            return smtConfig.responseFactory.error(cmd.pos(), "The logic must be set before a define-funs-rec command is issued");
        }
        List<IResponse> list = TypeChecker.checkFcnsRec(symTable, isGlobal(),
                cmd.declarations(), cmd.bodies());
        if (list.isEmpty()) {
            checkSatStatus = null;
            return smtConfig.responseFactory.success();
        } else {
            return list.get(0);
        }
    }

    @Override 
    public IResponse declare_sort(Ideclare_sort cmd) {
        if (logicSet == null) {
            return smtConfig.responseFactory.error(cmd.pos(), "The logic must be set before a declare-sort command is issued");
        }
        List<IResponse> list = TypeChecker.checkSortAbbreviation(symTable,cmd.sortSymbol(),null,null);
        boolean b = list.isEmpty();
        if (b) {
            INumeral sortArity = cmd.arity();
            b = symTable.addSortDefinition(cmd.sortSymbol(), sortArity, null, isGlobal());
            if (!b) return smtConfig.responseFactory.error(cmd.sortSymbol().pos(), "The identifier is already declared to be a sort: " + 
                    smtConfig.defaultPrinter.toString(cmd.sortSymbol()));
            checkSatStatus = null;
            return smtConfig.responseFactory.success();
        } else {
            return list.get(0); // FIXME - return all errors (#116)
        }
    }

    @Override
    public IResponse declare_sort_parameter(Ideclare_sort_parameter cmd) {
        if (logicSet == null) {
            return smtConfig.responseFactory.error(cmd.pos(), "The logic must be set before a declare-sort-parameter command is issued");
        }
        List<IResponse> list = TypeChecker.checkSortAbbreviation(symTable, cmd.sortSymbol(), null, null);
        if (!list.isEmpty()) return list.get(0);
        boolean b = symTable.lookupSort(cmd.sortSymbol()) != null;
        if (b) return smtConfig.responseFactory.error(cmd.sortSymbol().pos(), "The identifier is already declared to be a sort: " +
                                smtConfig.defaultPrinter.toString(cmd.sortSymbol()));
        symTable.addSortParameter(cmd.sortSymbol(), isGlobal());
        checkSatStatus = null;
        return smtConfig.responseFactory.success();
    }

    @Override
    public IResponse define_sort(Idefine_sort cmd) {
        if (logicSet == null) {
            return smtConfig.responseFactory.error(cmd.pos(), "The logic must be set before a define-sort command is issued");
        }
        List<IResponse> list = TypeChecker.checkSortAbbreviation(symTable,cmd.sortSymbol(),cmd.parameters(),cmd.expression());
        boolean b = list.isEmpty();
        if (b) {
            b = symTable.addSortDefinition(cmd.sortSymbol(), cmd.parameters(), cmd.expression(), isGlobal());
            if (!b) return smtConfig.responseFactory.error(cmd.sortSymbol().pos(), "The identifier is already declared to be a sort: " + 
                smtConfig.defaultPrinter.toString(cmd.sortSymbol()));
            else {
                checkSatStatus = null;
                return smtConfig.responseFactory.success();
            }
        } else {
            return list.get(0); // FIXME - return all errors (#116)
        }
    }

    @Override
    public IResponse declare_datatype(Ideclare_datatype cmd) {
        if (logicSet == null) {
            return smtConfig.responseFactory.error(cmd.pos(), "The logic must be set before a declare-datatype command is issued");
        }
        return declareDatatypes(Collections.singletonList(cmd.sortDeclaration()), Collections.singletonList(cmd.datatype()));
    }

    @Override
    public IResponse declare_datatypes(Ideclare_datatypes cmd) {
        if (logicSet == null) {
            return smtConfig.responseFactory.error(cmd.pos(), "The logic must be set before a declare-datatypes command is issued");
        }
        return declareDatatypes(cmd.sortDeclarations(), cmd.datatypes());
    }

    /** Declares a group of datatypes. The group is first declared in a scratch scope, which is
     *  then discarded, so that a failed declaration leaves nothing in the symbol table. */
    private IResponse declareDatatypes(List<ISortDeclaration> sortDecls, List<ISort.IDatatype> datatypes) {
        List<IResponse> nameErrors = TypeChecker.validateDatatypeNames(symTable, smtConfig, sortDecls, datatypes);
        if (!nameErrors.isEmpty()) return nameErrors.get(0);
        IResponse err;
        symTable.push();
        try {
            err = addDatatypes(sortDecls, datatypes, false);
        } finally {
            symTable.pop();
        }
        if (err == null) err = addDatatypes(sortDecls, datatypes, isGlobal());
        if (err != null) return err;
        checkSatStatus = null;
        return smtConfig.responseFactory.success();
    }

    /** Adds the sorts of a datatype group, then each datatype's constructors and selectors, to
     *  the given frame (global = background, else current); returns the first error, if any. */
    private /*@Nullable*/ IResponse addDatatypes(List<ISortDeclaration> sortDecls, List<ISort.IDatatype> datatypes, boolean global) {
        // All sort names first, so constructors can cross-reference them
        for (ISortDeclaration sd : sortDecls) {
            if (!symTable.addSortDefinition(sd.symbol(), sd.arity(), null, global)) {
                return smtConfig.responseFactory.error(sd.symbol().pos(), "The sort is already declared: " + smtConfig.defaultPrinter.toString(sd.symbol()));
            }
        }
        for (int i = 0; i < sortDecls.size(); i++) {
            IResponse err = addDatatypeConstructors(sortDecls.get(i).symbol(), datatypes.get(i), global, null);
            if (err != null) return err;
        }
        return null;
    }

    /** Declares as much of a datatype group as is understood, for a tool that goes on checking after the
     *  group's command failed (the LSP, #262): each sort not already declared, with those of its constructors
     *  whose sorts resolve. A sort with no datatype, or none of whose constructors resolves, is a plain sort.
     *  Returns the commands that declare what was declared: a declare-datatypes for the sorts with
     *  constructors and a declare-sort for each plain sort; empty if nothing was declared. */
    public List<ICommand> declareDatatypesBestEffort(List<ISortDeclaration> sortDecls, List<ISort.IDatatype> datatypes) {
        boolean global = isGlobal();
        List<ISortDeclaration> datatypeSorts = new ArrayList<>();
        List<ISort.IDatatype> declared = new ArrayList<>();
        List<ICommand> plainSorts = new ArrayList<>();
        for (int i = 0; i < sortDecls.size(); i++) {
            ISortDeclaration sd = sortDecls.get(i);
            if (!symTable.addSortDefinition(sd.symbol(), sd.arity(), null, global)) continue;
            List<IConstructor> kept = new ArrayList<>();
            if (i < datatypes.size()) addDatatypeConstructors(sd.symbol(), datatypes.get(i), global, kept);
            if (kept.isEmpty()) {
                plainSorts.add(new org.smtlib.command.C_declare_sort(sd.symbol(), sd.arity()));
            } else {
                datatypeSorts.add(sd);
                declared.add(smtConfig.exprFactory.datatype(kept, datatypes.get(i).symbols()));
            }
        }
        List<ICommand> result = new ArrayList<>();
        if (!datatypeSorts.isEmpty()) result.add(new org.smtlib.command.C_declare_datatypes(datatypeSorts, declared));
        result.addAll(plainSorts);
        return result;
    }

    /** Adds the constructors, selectors and testers of one datatype to the given frame; those of a
     *  parametric datatype are par-polymorphic over its sort parameters. Returns the first error, if any;
     *  but if kept is not null, a constructor in error is skipped and kept receives those added. */
    private /*@Nullable*/ IResponse addDatatypeConstructors(ISymbol sortName, ISort.IDatatype dt, boolean global,
            /*@Nullable*/ List<IConstructor> kept) {
        List<SymbolTable.Entry> entries = new java.util.ArrayList<>();
        List<ISymbol> ctorList = new java.util.ArrayList<>();
        // A scope for the sort parameters; the entries are added after it is popped
        symTable.push();
        try {
            List<ISort.IParameter> params = null;
            if (dt.symbols() != null) {  // a datatype's par list is never empty
                params = new java.util.ArrayList<>();
                for (ISymbol p : dt.symbols()) {
                    symTable.addSortParameter(p, false);
                    params.add((ISort.IParameter) symTable.lookupSort(p));
                }
            }
            ISort declaredSort = smtConfig.sortFactory.createSortExpression(sortName,
                    params == null ? new ISort[0] : params.toArray(new ISort[0]));
            for (IConstructor ctor : dt.constructors()) {
                List<SymbolTable.Entry> ctorEntries = new java.util.ArrayList<>();
                IResponse err = constructorEntries(ctor, declaredSort, params, ctorEntries);
                if (err != null) {
                    if (kept == null) return err;
                    continue;
                }
                entries.addAll(ctorEntries);
                ctorList.add(ctor.symbol());
                if (kept != null) kept.add(ctor);
            }
        } finally {
            symTable.pop();
        }
        // best effort with no constructor understood: the sort stays a plain sort, not a datatype
        if (ctorList.isEmpty()) return null;
        for (SymbolTable.Entry entry : entries) symTable.add(entry, global, false);
        symTable.addDatatypeConstructors(sortName, ctorList, global);
        return null;
    }

    /** Puts in entries the constructor, tester and selectors of one constructor of a datatype; returns the
     *  first error, if any */
    private /*@Nullable*/ IResponse constructorEntries(IConstructor ctor, ISort declaredSort,
            /*@Nullable*/ List<ISort.IParameter> params, List<SymbolTable.Entry> entries) {
        List<IResponse> errs = new java.util.LinkedList<>();
        List<ISort> argSorts = new java.util.LinkedList<>();
        for (ISelector sel : ctor.selectors()) argSorts.add(sel.sort());
        ISort.IFcnSort ctorSort = TypeChecker.resolveFcnSort(symTable, ctor.symbol(), argSorts, declaredSort, ctor.symbol().pos(), errs);
        if (ctorSort == null) return errs.get(0);
        // Selector sorts may contain only the datatype's own sort parameters (SMT-LIB 2.7, 4.2.3)
        for (int k = 0; k < ctorSort.argSorts().length; k++) {
            for (ISort.IParameter p : SymbolTable.parametersIn(ctorSort.argSorts()[k], new java.util.LinkedList<ISort.IParameter>())) {
                if (params == null || !params.contains(p)) {
                    return smtConfig.responseFactory.error(ctor.selectors().get(k).sort().pos(),
                            "A datatype's selector sort may not contain the sort parameter "
                            + smtConfig.defaultPrinter.toString(p.symbol()) + ", which is not one of the datatype's own");
                }
            }
        }
        entries.add(new SymbolTable.Entry(ctor.symbol(), ctorSort, null, params));
        IExpr.IIdentifier tester = smtConfig.exprFactory.id(smtConfig.exprFactory.symbol(Utils.IS),
                Collections.<IExpr.IIndex>singletonList(ctor.symbol()));
        ISort.IFcnSort testerSort = smtConfig.sortFactory.createFcnSort(new ISort[]{ ctorSort.resultSort() }, smtConfig.sortFactory.Bool());
        entries.add(new SymbolTable.Entry(tester, testerSort, null, params));
        // a selector's sorts are its constructor's, already resolved and checked against the logic
        for (int k = 0; k < ctor.selectors().size(); k++) {
            ISort.IFcnSort selSort = smtConfig.sortFactory.createFcnSort(new ISort[]{ ctorSort.resultSort() }, ctorSort.argSorts()[k]);
            entries.add(new SymbolTable.Entry(ctor.selectors().get(k).symbol(), selSort, null, params));
        }
        return null;
    }

}
