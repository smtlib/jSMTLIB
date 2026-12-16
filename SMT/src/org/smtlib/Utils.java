/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.io.File;
import java.io.FileInputStream;
import java.io.IOException;
import java.io.InputStream;
import java.net.URL;
import java.util.*;

import org.smtlib.IExpr.IDecimal;
import org.smtlib.IExpr.IKeyword;
import org.smtlib.IExpr.INumeral;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.SMT.Configuration.SMTLIB;
import org.smtlib.impl.Pos;
import org.smtlib.impl.SMTExpr;
import org.smtlib.sexpr.ISexpr;

/** A class of static utility methods and constants for the SMT-LIB package. */
public class Utils {

    /** The line of its source on which the command starts (counted from 1), or 0 if it has no source position */
    public static int sourceLine(ICommand cmd) {
        if (!(cmd instanceof IPos.IPosable posable)) return 0;
        IPos pos = posable.pos();
        if (pos == null || pos.source() == null) return 0;
        return pos.source().lineNumber(pos.charStart());
    }


    /** The name of the properties file read by jSMTLIB */
    static final public String PROPS_FILE = "jsmtlib.properties";

    /** The property name that specifies the default solver */
    static final public String PROPS_DEFAULT_SOLVER = "org.smtlib.default-solver";

    /** The default prefix for the property names that identify solver executables,
     * as in org.smtlib.solver_ZZZ */
    static final public String PROPS_SOLVER_PREFIX = "org.smtlib.solver_";

    /** The suffix for adapter properties, as in org.smtlib.solver_ZZZ.adapter */
    static final public String PROPS_ADAPTER_SUFFIX = ".adapter";

    /** The suffix for executable properties, as in org.smtlib.solver_ZZZ.exec */
    static final public String PROPS_EXEC_SUFFIX = ".exec";

    /** The suffix for command-line properties, as in org.smtlib.solver_ZZZ.command */
    static final public String PROPS_COMMAND_SUFFIX = ".command";

    /** The property giving the default logic path */
    static final public String PROPS_LOGIC_PATH = "org.smtlib.logic_path";

    /** The name of the test solver, implemented by this SMT app. */
    final static public String TEST_SOLVER = "test";

    /** The ID of the core functionality plug-in */
    final static public String PLUGIN_ID = "org.smtlib.SMT";

    /** The suffix used for SMT-LIB files */
    final static public String SUFFIX = ".smt2";

    /** Name of the Core theory */
    public static final String CORE = "Core";

    /** Name of the BitVector sort */
    public static final String BITVEC = "BitVec";

    /** The keyword of the attribute that names a term */
    public static final String NAMED = ":named";

    /** The keyword for a quantifier trigger pattern attribute */
    public static final String PATTERN = ":pattern";

    /** The string designating an option item */
    public static final String PRINT_SUCCESS = ":print-success";

    /** The string designating an option item */
    public static final String INTERACTIVE_MODE = ":interactive-mode";

    /** The string designating an option item */
    public static final String PRODUCE_ASSERTIONS = ":produce-assertions";

    /** Returns the name of the option that gates get-assertions -- renamed from
     *  :interactive-mode to :produce-assertions in SMT-LIB 2.5. */
    public static String produceAssertionsKey(SMT.Configuration smtConfig) {
        return smtConfig.atLeastVersion(SMTLIB.V25) ? PRODUCE_ASSERTIONS : INTERACTIVE_MODE;
    }

    /** The option's current name: after SMT-LIB 2.0, :interactive-mode is the old name of :produce-assertions */
    public static String currentOptionName(SMT.Configuration smtConfig, String option) {
        return INTERACTIVE_MODE.equals(option) && !smtConfig.isVersion(SMTLIB.V20) ? PRODUCE_ASSERTIONS : option;
    }

    /** The string designating an option item */
    public static final String GLOBAL_DECLARATIONS = ":global-declarations";

    /** The standard options introduced after SMT-LIB 2.0, with their version; the option tables
     *  (boolOptions, defaults) list them all, and {@link #isOption} says whether one exists in the
     *  configured version, which is known only once a script sets it (#201) */
    public static final Map<String,SMTLIB> optionSince = Map.of(PRODUCE_ASSERTIONS, SMTLIB.V25,
            GLOBAL_DECLARATIONS, SMTLIB.V25);

    /** False for a standard option that the configured SMT-LIB version does not have (yet, or any more,
     *  unless --relax keeps it); such an option is then an unknown one (not type-checked, no default,
     *  not acted on) */
    public boolean isOption(String option) {
        SMTLIB since = optionSince.get(option);
        if (since != null && !smtConfig.atLeastVersion(since)) return false;
        return !isRemovedOption(option);
    }

    /** Whether the option is one the configured SMT-LIB version removed, and --relax does not keep it */
    public boolean isRemovedOption(String option) {
        SMTLIB until = optionUntil.get(option);
        return until != null && smtConfig.atLeastVersion(until) && !smtConfig.relax;
    }

    /** The string designating an option item */
    public static final String RANDOM_SEED = ":random-seed";

    /** The string designating an option item */
    public static final String REPRODUCIBLE_RESOURCE_LIMIT = ":reproducible-resource-limit";

    /** The string designating an option item */
    public static final String VERBOSITY = ":verbosity";

    /** The string designating an option item */
    public static final String EXPAND_DEFINITIONS = ":expand-definitions";

    /** The standard options a later SMT-LIB version removed, with the version that removed them */
    public static final Map<String,SMTLIB> optionUntil = Map.of(EXPAND_DEFINITIONS, SMTLIB.V25);

    /** The string designating an option item */
    public static final String REGULAR_OUTPUT_CHANNEL = ":regular-output-channel";

    /** The string designating an option item */
    public static final String DIAGNOSTIC_OUTPUT_CHANNEL = ":diagnostic-output-channel";

    /** The string designating an option item */
    public static final String PRODUCE_PROOFS = ":produce-proofs";

    /** The string designating an option item */
    public static final String PRODUCE_ASSIGNMENTS = ":produce-assignments";

    /** The string designating an option item */
    public static final String PRODUCE_UNSAT_CORES = ":produce-unsat-cores";

    /** The string designating an option item */
    public static final String PRODUCE_UNSAT_ASSUMPTIONS = ":produce-unsat-assumptions";

    /** The string designating an option item */
    public static final String PRODUCE_MODELS = ":produce-models";

    /** The standard options that may be set only in start mode, i.e. before set-logic (SMT-LIB 2.7, 4.1.7;
     *  :expand-definitions, SMT-LIB 2.0 only) */
    public static final Set<String> startModeOptions = Set.of(EXPAND_DEFINITIONS, GLOBAL_DECLARATIONS, INTERACTIVE_MODE,
            PRODUCE_ASSERTIONS, PRODUCE_ASSIGNMENTS, PRODUCE_MODELS, PRODUCE_PROOFS, PRODUCE_UNSAT_ASSUMPTIONS,
            PRODUCE_UNSAT_CORES, RANDOM_SEED);

    /** The string designating an info item */
    public static final IKeyword ERROR_BEHAVIOR = new org.smtlib.impl.SMTExpr.Keyword(":error-behavior");

    /** The string designating an info item */
    public static final IKeyword NAME = new org.smtlib.impl.SMTExpr.Keyword(":name");

    /** The string designating an info item */
    public static final IKeyword AUTHORS = new org.smtlib.impl.SMTExpr.Keyword(":authors");

    /** The string designating an info item */
    public static final IKeyword VERSION = new org.smtlib.impl.SMTExpr.Keyword(":version");

    /** The string designating an info item */
    public static final IKeyword STATUS = new org.smtlib.impl.SMTExpr.Keyword(":status");

    /** The string designating an info item */
    public static final IKeyword REASON_UNKNOWN = new org.smtlib.impl.SMTExpr.Keyword(":reason-unknown");

    /** The string designating an info item */
    public static final IKeyword ALL_STATISTICS = new org.smtlib.impl.SMTExpr.Keyword(":all-statistics");

    /** The string designating an info item */
    public static final IKeyword ASSERTION_STACK_LEVELS = new org.smtlib.impl.SMTExpr.Keyword(":assertion-stack-levels");

    /** The response to the :authors info item */
    public static final String AUTHORS_VALUE = "David R. Cok";

    /** The response to the :name info item */
    public static final String NAME_VALUE = "SMT-LIB adapter";

    /** The string designating the smtlib attribute within a logic or theory */
    public static final IKeyword SMTLIB_VERSION = new org.smtlib.impl.SMTExpr.Keyword(":smt-lib-version");
    /** The logic attributes that state, informally, the logic's restrictions */
    public static final IKeyword LANGUAGE = new org.smtlib.impl.SMTExpr.Keyword(":language");
    /** See LANGUAGE */
    public static final IKeyword EXTENSIONS = new org.smtlib.impl.SMTExpr.Keyword(":extensions");

    /** The attribute tag for defining sorts in a theory */
    public static final IKeyword SORTS = new org.smtlib.impl.SMTExpr.Keyword(":sorts");

    /** The attribute tag for defining functions in a theory */
    public static final IKeyword FUNS = new org.smtlib.impl.SMTExpr.Keyword(":funs");

    /** The attribute tag for defining theories in a logic */
    public static final IKeyword THEORIES = new org.smtlib.impl.SMTExpr.Keyword(":theories");

    /** An ERROR_BEHAVIOR return value */
    public static final String CONTINUED_EXECUTION = "continued-execution";

    /** An ERROR_BEHAVIOR return value */
    public static final String IMMEDIATE_EXIT = "immediate-exit";

    /** A REASON_UNKNOWN return value */
    public static final String MEMOUT = "memout";

    /** A REASON_UNKNOWN return value */
    public static final String INCOMPLETE = "incomplete";

    /** The String for the logic symbol */
    public static final String LOGIC = "logic";

    /** The String for the theory symbol */
    public static final String THEORY = "theory";

    /** The String for the head of a datatype tester, (_ is C) */
    public static final String IS = "is";

    /** The String for the par reserved word */
    public static final String PAR = "par";

    /** The String for the as reserved word */
    public static final String AS = "as";

    /** The String for the let reserved word */
    public static final String LET = "let";

    /** The String for the forall reserved word */
    public static final String FORALL = "forall";

    /** The String for the exists reserved word */
    public static final String EXISTS = "exists";

    /** The String for the _ wildcard in match patterns */
    public static final String WILDCARD = "_";

    /** The String for the stdout predefined string */
    public static final String STDOUT = "stdout";

    /** The String for the stderr predefined string */
    public static final String STDERR = "stderr";

    /** Symbol constant for boolean true. */
    static public final ISymbol TRUE = new SMTExpr.Symbol("true".intern());

    /** Symbol constant for boolean false. */
    static public final ISymbol FALSE = new SMTExpr.Symbol("false".intern());

    // The following are canonical ISymbol constants for operator/family names that are
    // compared by value (via Content.is/Content.same, never via .toString()) at dispatch
    // sites in TypeChecker and the logic/*.java classes. Compare the actual ISymbol
    // expression against these constants, not a String extracted from it.
    // Furthermore, these symbols may have different sorts in different contexts,
    // so don't actually use them as part of a parsed AST.

    static public final ISymbol NOT = new SMTExpr.Symbol("not".intern());
    static public final ISymbol AND = new SMTExpr.Symbol("and".intern());
    static public final ISymbol OR = new SMTExpr.Symbol("or".intern());
    static public final ISymbol IMPLIES = new SMTExpr.Symbol("=>".intern());
    static public final ISymbol EQ = new SMTExpr.Symbol("=".intern());
    static public final ISymbol DISTINCT = new SMTExpr.Symbol("distinct".intern());
    static public final ISymbol ITE = new SMTExpr.Symbol("ite".intern());
    static public final ISymbol XOR = new SMTExpr.Symbol("xor".intern());

    static public final ISymbol PLUS = new SMTExpr.Symbol("+".intern());
    static public final ISymbol MINUS = new SMTExpr.Symbol("-".intern());
    static public final ISymbol MULT = new SMTExpr.Symbol("*".intern());
    static public final ISymbol SLASH = new SMTExpr.Symbol("/".intern());
    static public final ISymbol DIV = new SMTExpr.Symbol("div".intern());
    static public final ISymbol MOD = new SMTExpr.Symbol("mod".intern());
    static public final ISymbol ABS = new SMTExpr.Symbol("abs".intern());
    static public final ISymbol EXP = new SMTExpr.Symbol("**".intern());

    static public final ISymbol GE = new SMTExpr.Symbol(">=".intern());
    static public final ISymbol GT = new SMTExpr.Symbol(">".intern());
    static public final ISymbol LE = new SMTExpr.Symbol("<=".intern());
    static public final ISymbol LT = new SMTExpr.Symbol("<".intern());

    static public final ISymbol STORE = new SMTExpr.Symbol("store".intern());
    static public final ISymbol SELECT = new SMTExpr.Symbol("select".intern());
    static public final ISymbol ARRAY = new SMTExpr.Symbol("Array".intern());
    static public final ISymbol ARROW = new SMTExpr.Symbol("->".intern());
    static public final ISymbol AT = new SMTExpr.Symbol("@".intern());

    static public final ISymbol BVNOT = new SMTExpr.Symbol("bvnot".intern());
    static public final ISymbol BVNEG = new SMTExpr.Symbol("bvneg".intern());
    static public final ISymbol BVAND = new SMTExpr.Symbol("bvand".intern());
    static public final ISymbol BVOR = new SMTExpr.Symbol("bvor".intern());
    static public final ISymbol BVADD = new SMTExpr.Symbol("bvadd".intern());
    static public final ISymbol BVMUL = new SMTExpr.Symbol("bvmul".intern());
    static public final ISymbol BVUDIV = new SMTExpr.Symbol("bvudiv".intern());
    static public final ISymbol BVUREM = new SMTExpr.Symbol("bvurem".intern());
    static public final ISymbol BVSHL = new SMTExpr.Symbol("bvshl".intern());
    static public final ISymbol BVLSHR = new SMTExpr.Symbol("bvlshr".intern());
    static public final ISymbol BVNAND = new SMTExpr.Symbol("bvnand".intern());
    static public final ISymbol BVNOR = new SMTExpr.Symbol("bvnor".intern());
    static public final ISymbol BVXOR = new SMTExpr.Symbol("bvxor".intern());
    static public final ISymbol BVXNOR = new SMTExpr.Symbol("bvxnor".intern());
    static public final ISymbol BVSUB = new SMTExpr.Symbol("bvsub".intern());
    static public final ISymbol BVSDIV = new SMTExpr.Symbol("bvsdiv".intern());
    static public final ISymbol BVSREM = new SMTExpr.Symbol("bvsrem".intern());
    static public final ISymbol BVSMOD = new SMTExpr.Symbol("bvsmod".intern());
    static public final ISymbol BVASHR = new SMTExpr.Symbol("bvashr".intern());
    static public final ISymbol BVCOMP = new SMTExpr.Symbol("bvcomp".intern());
    static public final ISymbol BVULT = new SMTExpr.Symbol("bvult".intern());
    static public final ISymbol BVULE = new SMTExpr.Symbol("bvule".intern());
    static public final ISymbol BVUGT = new SMTExpr.Symbol("bvugt".intern());
    static public final ISymbol BVUGE = new SMTExpr.Symbol("bvuge".intern());
    static public final ISymbol BVSLT = new SMTExpr.Symbol("bvslt".intern());
    static public final ISymbol BVSLE = new SMTExpr.Symbol("bvsle".intern());
    static public final ISymbol BVSGT = new SMTExpr.Symbol("bvsgt".intern());
    static public final ISymbol BVSGE = new SMTExpr.Symbol("bvsge".intern());
    static public final ISymbol CONCAT = new SMTExpr.Symbol("concat".intern());
    static public final ISymbol EXTRACT = new SMTExpr.Symbol("extract".intern());
    /** Head of the Strings theory's (_ char H) constants. */
    static public final ISymbol CHAR = new SMTExpr.Symbol("char".intern());
    static public final ISymbol REPEAT = new SMTExpr.Symbol("repeat".intern());
    static public final ISymbol ZERO_EXTEND = new SMTExpr.Symbol("zero_extend".intern());
    static public final ISymbol SIGN_EXTEND = new SMTExpr.Symbol("sign_extend".intern());
    static public final ISymbol ROTATE_LEFT = new SMTExpr.Symbol("rotate_left".intern());
    static public final ISymbol ROTATE_RIGHT = new SMTExpr.Symbol("rotate_right".intern());
    /** Bitvector/Int conversions and overflow predicates (SMT-LIB 2.7 FixedSizeBitVectors). */
    static public final ISymbol UBV_TO_INT = new SMTExpr.Symbol("ubv_to_int".intern());
    static public final ISymbol SBV_TO_INT = new SMTExpr.Symbol("sbv_to_int".intern());
    static public final ISymbol INT_TO_BV = new SMTExpr.Symbol("int_to_bv".intern());
    static public final ISymbol BVNEGO = new SMTExpr.Symbol("bvnego".intern());
    static public final ISymbol BVUADDO = new SMTExpr.Symbol("bvuaddo".intern());
    static public final ISymbol BVSADDO = new SMTExpr.Symbol("bvsaddo".intern());
    static public final ISymbol BVUMULO = new SMTExpr.Symbol("bvumulo".intern());
    static public final ISymbol BVSMULO = new SMTExpr.Symbol("bvsmulo".intern());
    /** QF_BV overflow predicates added in 2023. */
    static public final ISymbol BVUSUBO = new SMTExpr.Symbol("bvusubo".intern());
    static public final ISymbol BVSSUBO = new SMTExpr.Symbol("bvssubo".intern());
    static public final ISymbol BVSDIVO = new SMTExpr.Symbol("bvsdivo".intern());

    /** Canonical ISymbol form of BITVEC, for structural comparison against a parsed
     * identifier's head symbol (see TypeChecker.isBitVec() and SymbolTable's bit-vector
     * family check) instead of comparing via .toString(). */
    static public final ISymbol BITVEC_SYM = new SMTExpr.Symbol(BITVEC.intern());

    /** Name of the FloatingPoint sort */
    public static final String FLOATINGPOINT = "FloatingPoint";
    /** Canonical ISymbol form of FLOATINGPOINT, for structural comparison against a parsed
     * identifier's head symbol (see TypeChecker.isFloatingPoint() and SymbolTable's
     * FloatingPoint family check) instead of comparing via .toString(). */
    static public final ISymbol FLOATINGPOINT_SYM = new SMTExpr.Symbol(FLOATINGPOINT.intern());

    /** Short names for common FloatingPoint sorts (FloatingPoint.smt2's :notes documents
     * each as a synonym for a specific (_ FloatingPoint eb sb) instance) -- resolved by
     * SymbolTable.lookupSort() to the exact same ISort.IDefinition as that instance, not
     * registered as their own independent sorts (see Utils.loadTheory(), which excludes
     * them from the generic :sorts loader for the same reason). */
    static public final ISymbol FLOAT16 = new SMTExpr.Symbol("Float16".intern());
    static public final ISymbol FLOAT32 = new SMTExpr.Symbol("Float32".intern());
    static public final ISymbol FLOAT64 = new SMTExpr.Symbol("Float64".intern());
    static public final ISymbol FLOAT128 = new SMTExpr.Symbol("Float128".intern());

    static public final ISymbol FP = new SMTExpr.Symbol("fp".intern());
    static public final ISymbol FP_ABS = new SMTExpr.Symbol("fp.abs".intern());
    static public final ISymbol FP_NEG = new SMTExpr.Symbol("fp.neg".intern());
    static public final ISymbol FP_ADD = new SMTExpr.Symbol("fp.add".intern());
    static public final ISymbol FP_SUB = new SMTExpr.Symbol("fp.sub".intern());
    static public final ISymbol FP_MUL = new SMTExpr.Symbol("fp.mul".intern());
    static public final ISymbol FP_DIV = new SMTExpr.Symbol("fp.div".intern());
    static public final ISymbol FP_FMA = new SMTExpr.Symbol("fp.fma".intern());
    static public final ISymbol FP_SQRT = new SMTExpr.Symbol("fp.sqrt".intern());
    static public final ISymbol FP_REM = new SMTExpr.Symbol("fp.rem".intern());
    static public final ISymbol FP_ROUND_TO_INTEGRAL = new SMTExpr.Symbol("fp.roundToIntegral".intern());
    static public final ISymbol FP_MIN = new SMTExpr.Symbol("fp.min".intern());
    static public final ISymbol FP_MAX = new SMTExpr.Symbol("fp.max".intern());
    static public final ISymbol FP_LEQ = new SMTExpr.Symbol("fp.leq".intern());
    static public final ISymbol FP_LT = new SMTExpr.Symbol("fp.lt".intern());
    static public final ISymbol FP_GEQ = new SMTExpr.Symbol("fp.geq".intern());
    static public final ISymbol FP_GT = new SMTExpr.Symbol("fp.gt".intern());
    static public final ISymbol FP_EQ = new SMTExpr.Symbol("fp.eq".intern());
    static public final ISymbol FP_IS_NORMAL = new SMTExpr.Symbol("fp.isNormal".intern());
    static public final ISymbol FP_IS_SUBNORMAL = new SMTExpr.Symbol("fp.isSubnormal".intern());
    static public final ISymbol FP_IS_ZERO = new SMTExpr.Symbol("fp.isZero".intern());
    static public final ISymbol FP_IS_INFINITE = new SMTExpr.Symbol("fp.isInfinite".intern());
    static public final ISymbol FP_IS_NAN = new SMTExpr.Symbol("fp.isNaN".intern());
    static public final ISymbol FP_IS_NEGATIVE = new SMTExpr.Symbol("fp.isNegative".intern());
    static public final ISymbol FP_IS_POSITIVE = new SMTExpr.Symbol("fp.isPositive".intern());
    static public final ISymbol FP_TO_REAL = new SMTExpr.Symbol("fp.to_real".intern());
    static public final ISymbol FP_TO_UBV = new SMTExpr.Symbol("fp.to_ubv".intern());
    static public final ISymbol FP_TO_SBV = new SMTExpr.Symbol("fp.to_sbv".intern());
    /** Zero-arity indexed identifiers, e.g. (_ +oo eb sb) -- head symbols, not full identifiers. */
    static public final ISymbol FP_POS_INF = new SMTExpr.Symbol("+oo".intern());
    static public final ISymbol FP_NEG_INF = new SMTExpr.Symbol("-oo".intern());
    static public final ISymbol FP_POS_ZERO = new SMTExpr.Symbol("+zero".intern());
    static public final ISymbol FP_NEG_ZERO = new SMTExpr.Symbol("-zero".intern());
    static public final ISymbol FP_NAN = new SMTExpr.Symbol("NaN".intern());
    static public final ISymbol TO_FP = new SMTExpr.Symbol("to_fp".intern());
    static public final ISymbol TO_FP_UNSIGNED = new SMTExpr.Symbol("to_fp_unsigned".intern());
    static public final ISymbol ROUNDINGMODE_SYM = new SMTExpr.Symbol("RoundingMode".intern());

    /** The standard options with boolean values, in any SMT-LIB version */
    static final public Set<String> BOOL_OPTIONS = Set.of(PRINT_SUCCESS, EXPAND_DEFINITIONS, INTERACTIVE_MODE,
            PRODUCE_ASSERTIONS, GLOBAL_DECLARATIONS, PRODUCE_PROOFS, PRODUCE_UNSAT_CORES, PRODUCE_UNSAT_ASSUMPTIONS,
            PRODUCE_MODELS, PRODUCE_ASSIGNMENTS);
    /** The standard options with numeral values */
    static final public Set<String> NUMERIC_OPTIONS = Set.of(RANDOM_SEED, REPRODUCIBLE_RESOURCE_LIMIT, VERBOSITY);
    /** The standard options with string values */
    static final public Set<String> STRING_OPTIONS = Set.of(REGULAR_OUTPUT_CHANNEL, DIAGNOSTIC_OUTPUT_CHANNEL);

    /** The reason value (null if there is none) is not a valid value for the option key, or null if it is
     *  valid. A standard option's value type is checked whatever the SMT-LIB version, so also for one that
     *  is not standard in the configured version (#174); any other option is solver-specific and takes
     *  any value. */
    /** Returns value; throws IllegalArgumentException if it is null: an option is an attribute with a value
     *  (SMT-LIB 3.9), so set-option has none without one */
    static public IAttributeValue requireOptionValue(IKeyword key, /*@Nullable*/ IAttributeValue value) {
        if (value == null) throw new IllegalArgumentException("The value of the option " + key.value() + " may not be null");
        return value;
    }

    static public /*@Nullable*/ String invalidOptionValue(IKeyword key, /*@Nullable*/ IAttributeValue value) {
        String k = key.value();
        if (BOOL_OPTIONS.contains(k)) {
            if (Content.is(value, TRUE) || Content.is(value, FALSE)) return null;
            return "Expected true or false as the value of " + k;
        } else if (STRING_OPTIONS.contains(k)) {
            if (value instanceof IExpr.IStringLiteral) return null;
            return "Expected a string as the value of " + k;
        } else if (NUMERIC_OPTIONS.contains(k)) {
            if (value instanceof IExpr.INumeral) return null;
            return "Expected a numeral as the value of " + k;
        }
        return null;
    }

    // The following are not static, because they depend on the version

    /** The set of standard options with boolean values */
    final public Set<String> boolOptions = new HashSet<String>();

    /** The set of standard options with numeric values */
    final public Set<String> numericOptions = new HashSet<String>();

    /** The set of standard options with string values */
    final public Set<String> stringOptions = new HashSet<String>();

    /** The set of default values for all standard options */
    final public Map<String, IAttributeValue> defaults = new HashMap<String, IAttributeValue>();


    /** The keywords (their values) of the standard get-info attributes. */
    static final public Set<String> infoKeywords = Set.of(NAME.value(), AUTHORS.value(), VERSION.value(),
            ERROR_BEHAVIOR.value(), REASON_UNKNOWN.value(), ALL_STATISTICS.value(), ASSERTION_STACK_LEVELS.value());

    /** The reason value (null if there is none) is not a valid value for the standard set-info
     *  attribute key, or null if it is valid or key is not a standard set-info attribute */
    static public /*@Nullable*/ String invalidSetInfoValue(IKeyword key, /*@Nullable*/ IAttributeValue value) {
        String k = key.value();
        boolean ok;
        String expected;
        if (k.equals(":smt-lib-version")) {
            ok = value instanceof IExpr.IDecimal; expected = "a decimal";
        } else if (k.equals(":source")) {
            ok = value instanceof IExpr.IStringLiteral || (value instanceof IExpr.ISymbol && value.toString().startsWith("|"));
            expected = "a string or a quoted symbol";
        } else if (k.equals(":category")) {
            ok = value instanceof IExpr.IStringLiteral && java.util.Arrays.asList("crafted","random","industrial").contains(((IExpr.IStringLiteral)value).value());
            expected = "\"crafted\", \"random\" or \"industrial\"";
        } else if (k.equals(":license")) {
            ok = value instanceof IExpr.IStringLiteral; expected = "a string";
        } else if (k.equals(":status")) {
            ok = value instanceof IExpr.ISymbol && java.util.Arrays.asList("sat","unsat","unknown").contains(((IExpr.ISymbol)value).value())
                    && !value.toString().startsWith("|");
            expected = "sat, unsat or unknown";
        } else {
            return null;
        }
        return ok ? null : "The value of " + k + " must be " + expected;
    }

    /** The keywords (their values) the standard defines for set-info (any other is allowed, but not standard) */
    static final public Set<String> setInfoKeywords = Set.of(":smt-lib-version", ":source", ":category", ":license", ":status");

    // /** The values for info characteristics as used for the test solver */
    // public final static Map<String,IAttributeValue> stringInfo = new
    // HashMap<String,IAttributeValue>();
    //
    // static {
    // // The values for standard info quantities
    // stringInfo.put(VERSION, VERSION_VALUE);
    // stringInfo.put(AUTHORS, AUTHORS_VALUE);
    // stringInfo.put(NAME, NAME_VALUE);
    // }

    /**
     * Quotes a string, adding enclosing quotes and putting in SMT-LIBv2 escapes
     * as needed
     *
     * @param msg
     *            String to quote
     * @return the quoted string
     */
    public String quote(String msg) {
        StringBuilder sb = new StringBuilder();
        sb.append('"');
        if (smtConfig.isVersion(SMTLIB.V20)) { // Version 2.0
            for (char c : msg.toCharArray()) {
                // In SMT-LIB v2.0, the only escapes within strings are for " and \
                // which are represented as \" and \\
                if (c == '"') {
                    sb.append("\\\"");
                } else if (c == '\\') {
                    sb.append("\\\\");
                } else {
                    sb.append(c);
                }

                // Use something like the following if we ever implement C-like
                // escapes
                // Will need to add UNICODE escapes
                // if (c >= '!' && c <= '~') sb.append(c);
                // else if (c == ' ') sb.append(c);
                // else if (c == '\"') sb.append("\\\"");
                // else if (c == '\\') sb.append("\\\\");
                // else if (c == '\n') sb.append("\\n");
                // else if (c == '\t') sb.append("\\t");
                // else if (c == '\r') sb.append("\\r");
                // else if (c == '\b') sb.append("\\b");
                // else if (c == '\f') sb.append("\\f");
                // else {
                // sb.append('\\');
                // sb.append((char)('0' + ((int)c)/64));
                // sb.append((char)('0' + ((int)c)%64)/8);
                // sb.append((char)('0' + ((int)c)%8));
                // }
            }
            sb.append('"');
            return sb.toString();
        } else { // Version 2.5ff
            for (char c : msg.toCharArray()) {
                // In SMT-LIB v2.5ff, the only escapes within strings are for "
                // which is represented as ""
                if (c == '"') {
                    sb.append('"');
                }
                sb.append(c);
            }
            sb.append('"');
            return sb.toString();
        }
    }

    /**
     * Converts a quoted string (which has enclosing double quotes) to a raw
     * sequence of ASCII characters, undoing any SMT-LIBv2 escape sequences, and without
     * the enclosing quotes
     */
    public String unescape(String msg) {
        StringBuilder sb = new StringBuilder();
        int k = 1;
        int endPos = msg.length() - 1;
        if (msg.isEmpty() || msg.charAt(0) != '"') {
            smtConfig.log.logError("Malformed string literal (missing opening quote): " + msg);
            return msg;
        }
        // The version cannot change mid-string, so this is checked once here rather than
        // on every iteration; the two loops below are otherwise exactly as they were.
        if (smtConfig.isVersion(SMTLIB.V20)) { // Version 2.0
            while (k < endPos) {
                int kk = msg.indexOf('\\', k);
                if (kk == -1) {
                    // No further escapes: the rest is literal, so the closing quote is all
                    // that should be at endPos. Checked here so an unterminated literal is
                    // reported in this arm too -- the V2.5ff arm below detects it naturally,
                    // since it scans for the quote rather than for backslashes. One charAt,
                    // on a branch that runs at most once per call.
                    if (msg.charAt(endPos) != '"') {
                        smtConfig.log.logError("Malformed string literal (missing closing quote): " + msg);
                    }
                    sb.append(msg.substring(k, endPos));
                    break;
                } else {
                    if (k < kk) sb.append(msg.substring(k, kk));
                    if (kk >= endPos) {
                        // backslash is the last character — no closing quote follows
                        smtConfig.log.logError("Malformed string literal (backslash at end, missing closing quote): " + msg);
                        break;
                    }
                    char c = msg.charAt(kk + 1);
                    if (kk + 1 == endPos && c == '"') {
                        // the escape sequence \\" consumes the closing quote — string is unterminated
                        smtConfig.log.logError("Malformed string literal (closing quote consumed by escape sequence): " + msg);
                        sb.append(c);
                        k = kk + 2;
                        break;
                    }
                    // In SMT-LIB v2.0, \\ is \ , \" is "
                    // and \x for any other x keeps both chars (\ is not an error per spec)
                    if (c == '\\' || c == '"') {
                        sb.append(c);
                    } else {
                        sb.append('\\');
                        sb.append(c);
                    }
                    k = kk + 2;
                }
            }
        } else { // Version 2.5ff
            while (k < endPos) {
                int kk = msg.indexOf('"', k);
                if (kk == -1) {
                    smtConfig.log.logError("Malformed string literal (missing closing quote): " + msg);
                    sb.append(msg.substring(k, endPos));
                    break;
                } else if (kk == endPos) {
                    sb.append(msg.substring(k, kk));
                    k = endPos;
                    break;
                } else {
                    if (k < kk) sb.append(msg.substring(k, kk));
                    char c = msg.charAt(kk + 1);
                    // In SMT-LIB v2.5ff, the only escape sequence is "" (for ")
                    if (c == '"') {
                        sb.append(c);
                    } else {
                        smtConfig.log.logError("Malformed string literal (lone quote not followed by quote): " + msg);
                    }
                    k = kk + 2;
                }
            }
        }
        return sb.toString();
    }

    //////////////////// NON-STATIC MATERIAL

    /** A reference to the configuration being used for this instance of Utils. */
    protected SMT.Configuration smtConfig;

    /** Creates a Utils instance for the given configuration */
    public Utils(SMT.Configuration smtConfig) {
        this.smtConfig = smtConfig;
        {
            // Initializing all the standard smtConfig keywords
            boolOptions.addAll(BOOL_OPTIONS); // :expand-definitions is SMT-LIB 2.0 only (optionUntil)
            numericOptions.addAll(NUMERIC_OPTIONS);
            stringOptions.addAll(STRING_OPTIONS);
            defaults.put(PRINT_SUCCESS, TRUE);
            defaults.put(EXPAND_DEFINITIONS, FALSE); 
            defaults.put(INTERACTIVE_MODE, FALSE);
            defaults.put(PRODUCE_ASSERTIONS, FALSE);
            defaults.put(GLOBAL_DECLARATIONS, FALSE);
            defaults.put(PRODUCE_PROOFS, FALSE);
            defaults.put(PRODUCE_UNSAT_CORES, FALSE);
            defaults.put(PRODUCE_UNSAT_ASSUMPTIONS, FALSE);
            defaults.put(PRODUCE_MODELS, FALSE);
            defaults.put(PRODUCE_ASSIGNMENTS, FALSE);
            defaults.put(RANDOM_SEED, new SMTExpr.Numeral(0));
            defaults.put(REPRODUCIBLE_RESOURCE_LIMIT, new SMTExpr.Numeral(0));
            defaults.put(VERBOSITY, new SMTExpr.Numeral(0));
            defaults.put(REGULAR_OUTPUT_CHANNEL, new SMTExpr.StringLiteral(smtConfig, STDOUT,
                    false));
            defaults.put(DIAGNOSTIC_OUTPUT_CHANNEL, new SMTExpr.StringLiteral(
                    smtConfig, STDERR, false));
        }
    }

    /** An open logic or theory file, and whether it came from the logic path (supplied by the user)
     *  rather than from jSMTLIB's own definitions on the classpath */
    private record LogicFile(InputStream input, boolean userSupplied) implements AutoCloseable {
        @Override public void close() throws IOException { input.close(); }
    }

    /**
     * Opens a named logic or theory file.
     * Searches the configured logicPath directories first, then falls back to the
     * system classpath -- trying a versioned subfolder first whenever the configured
     * SMT-LIB version is older than the latest, whether or not logicPath is set.
     *
     * @param name the logic or theory name (filename without .smt2 suffix)
     * @param pos  source position for error messages, or null
     * @throws SMTLIBException if the file cannot be found or opened
     */
    private LogicFile openLogicStream(String name, IPos pos) throws SMTLIBException {
        String filename = name + SUFFIX;
        String path = smtConfig.logicPath;
        try {
            if (path != null) {
                // Explicit path: each component must be a real directory -- a mistyped
                // component is a configuration error and should fail loudly rather than be
                // silently treated as "not found here, try the next component". Components
                // use the same separator character as the Java classpath (File.pathSeparator).
                for (String d : path.split(File.pathSeparator)) {
                    if (!new File(d).isDirectory()) {
                        throw new SMTLIBException(smtConfig.responseFactory.error(
                                pos, "Invalid logic path: \"" + d + "\" is not a directory"));
                    }
                }
                for (String d : path.split(File.pathSeparator)) {
                    File f = new File(d + File.separator + filename);
                    if (f.exists()) return new LogicFile(new FileInputStream(f), true);
                }
                // Not overridden on this (valid) path: an explicit logic path may deliberately
                // supply only some logics/theories and rely on the built-in definitions for
                // everything else, so always fall through to the classpath below.
            }
            // No explicit path, or not found on a valid explicit path: try the versioned
            // subfolder in the classpath first (built-in definitions are organized by
            // SMT-LIB version), then the top-level (latest-version) copy.
            List<String> candidates = new ArrayList<>();
            if (smtConfig.smtlib != null) {
                SMTLIB cv = smtConfig.smtlib;
                SMTLIB latest = SMTLIB.values()[SMTLIB.values().length - 1];
                if (cv != latest) candidates.add(cv.id + "/" + filename);
            }
            candidates.add(filename);
            for (String candidate : candidates) {
                URL url = ClassLoader.getSystemResource(candidate);
                if (url != null) return new LogicFile(url.openStream(), false);
            }
            throw new SMTLIBException(smtConfig.responseFactory.error(pos,
                    path == null ? "No logic file found for " + name
                            : "No logic file found for " + name + " on path \"" + path + "\""));
        } catch (IOException e) {
            throw new SMTLIBException(smtConfig.responseFactory.error(
                    pos, "Failed to open logic file for " + name + ": " + e));
        }
    }

    /**
     * Reads a logic file, parses it, validates the name, and checks the version.
     *
     * @param name the logic name (and base filename)
     * @param pos  source position for error messages, or null
     * @return the parsed ILogic
     * @throws SMTLIBException if the file cannot be found, parsed, or validated
     */
    public ILogic findLogic(String name, IPos pos) throws SMTLIBException {
        return findLogicFile(name, pos).logic();
    }

    /** A logic, and whether its file came from the logic path (supplied by the user) */
    private record FoundLogic(ILogic logic, boolean userSupplied) {}

    /** findLogic, also saying where the logic's file came from */
    private FoundLogic findLogicFile(String name, IPos pos) throws SMTLIBException {
        try (LogicFile file = openLogicStream(name, pos)){
            InputStream input = file.input();
            SMT.Configuration config = smtConfig.clone();
            config.interactive = false;
            // The file's text (e.g. non-ASCII names in descriptions) follows the current standard,
            // whatever SMT-LIB version the script uses
            config.smtlib = SMTLIB.values()[SMTLIB.values().length - 1];
            ISource source = config.smtFactory.createSource(config, input, null);
            IParser p = config.smtFactory.createParser(config, source);
            ILogic logic = parseDefinition(config, p, p::parseLogic, "Failed to parse the logic file for " + name + ": ");
            if (!name.equals(logic.logicName().value())) {
                throw new SMTLIBException(smtConfig.responseFactory.error(
                        "Logic file for " + name + " declares logic name '"
                        + logic.logicName().value() + "'"));
            }
            IResponse.IError verErr = checkVersion("Logic", name, logic.value(SMTLIB_VERSION));
            if (verErr != null) throw new SMTLIBException(verErr);
            return new FoundLogic(logic, file.userSupplied());
        } catch (SMTLIBException e) {
            throw e;
        } catch (Exception e) {
            throw new SMTLIBException(smtConfig.responseFactory.error(
                    null, "Failed to read the logic file for " + name + ": " + e));
        }
    }

    /** A parse of a logic or theory file, by an entry point of a parser */
    @FunctionalInterface
    private interface DefinitionParse<T> {
        /*@Nullable*/ T parse() throws IOException;
    }

    /** Parses a logic or theory file with an entry point of p, whose configuration is config (a clone of
     *  smtConfig's). The error that ends the parse is not logged but thrown, its message after the given
     *  prefix, so that it is reported once, by the caller; whatever else the parser logs (errors it recovers
     *  from, warnings) is logged as usual. */
    private <T> T parseDefinition(SMT.Configuration config, IParser p, DefinitionParse<T> parse, String failure)
            throws IOException, SMTLIBException {
        Log log = config.log;
        List<IResponse.IError> errors = new ArrayList<>();
        Log capturing = new Log(config);
        capturing.clearListeners();
        capturing.addListener(new Log.IListener() {
            @Override public void logOut(String msg) { log.logOut(msg); }
            @Override public void logOutNoln(String msg) { log.logOutNoln(msg); }
            @Override public void logOut(IResponse result) { log.logOut(result); }
            @Override public void logError(String msg) { log.logError(msg); }
            @Override public void logError(IResponse.IError result) { errors.add(result); }
            @Override public void logDiag(String msg) { log.logDiag(msg); }
            @Override public void logWarning(IPos pos, String msg) { log.logWarning(pos, msg); }
            @Override public void indent(String chars) { log.indent(chars); }
        });
        config.log = capturing;
        T result;
        try {
            result = parse.parse();
        } finally {
            config.log = log;
        }
        IResponse.IError fatal = result == null ? p.lastError() : null;
        for (IResponse.IError e : errors) if (e != fatal) log.logError(e);
        if (result == null) {
            throw new SMTLIBException(fatal == null ? smtConfig.responseFactory.error(failure + "a parse error")
                    : smtConfig.responseFactory.error(fatal.pos(), failure + fatal.errorMsg()));
        }
        return result;
    }

    /**
     * Checks that a :smt-lib-version attribute value is a recognized decimal version
     * and that the configured version is at least as new. Returns an error response if
     * any check fails; returns null if the attribute is absent or all checks pass.
     *
     * @param kind  "Logic" or "Theory" (used in error messages)
     * @param name  the logic/theory name (used in error messages)
     * @param ver   the raw attribute value from the parsed file (may be null if absent)
     */
    private IResponse.IError checkVersion(String kind, String name, IAttributeValue ver) {
        if (ver == null) return null;
        if (!(ver instanceof IExpr.IDecimal)) {
            return smtConfig.responseFactory.error(
                    kind + " " + name + ": the value of " + SMTLIB_VERSION
                    + " is not a decimal number: " + ver);
        }
        SMTLIB tv = SMTLIB.find("V" + ver.toString());
        if (tv == null) {
            return smtConfig.responseFactory.error(
                    kind + " " + name + ": unrecognized SMT-LIB version: " + ver);
        }
        if (!smtConfig.atLeastVersion(tv) && !smtConfig.relax) {
            return smtConfig.responseFactory.error(
                    kind + " " + name + " requires SMT-LIB " + ver
                    + " but the configured version is older");
        }
        return null;
    }

    /**
     * Reads a theory file, returning the S-expression that it holds.
     *
     * @param name
     *            the name of the theory
     * @return the parsed ITheory
     * @throws SMTLIBException if an error occurs
     */
    public ITheory findTheory(String name) throws SMTLIBException {
        ISource source;
        try (LogicFile file = openLogicStream(name, null)) {
            InputStream input = file.input();
            SMT.Configuration config = smtConfig.clone();
            config.interactive = false;
            // The file's text (e.g. non-ASCII names in descriptions) follows the current standard,
            // whatever SMT-LIB version the script uses
            config.smtlib = SMTLIB.values()[SMTLIB.values().length - 1];
            source = config.smtFactory.createSource(config, input, null);
            IParser p = config.smtFactory.createParser(config, source);
            ITheory th = parseDefinition(config, p, p::parseTheory, "Failed to parse the theory file " + name + ": ");
            if (!name.equals(th.theoryName().value())) {
                throw new SMTLIBException(smtConfig.responseFactory.error(
                        "Theory file for " + name + " declares theory name '"
                        + th.theoryName().value() + "'"));
            }
            IResponse.IError verErr = checkVersion("Theory", name, th.value(SMTLIB_VERSION));
            if (verErr != null) throw new SMTLIBException(verErr);
            return th;
        } catch (SMTLIBException e) {
            throw e;
        } catch (Exception e) {
            throw new SMTLIBException(smtConfig.responseFactory.error(
                    null, "Failed to read the theory file " + name + ": " + e));
        }
    }

    /**
     * Finds and loads a logic into the given symbol table
     * 
     * @param logicName
     *            name of the logic to load
     * @param symTable
     *            the symbol table into which to load it
     * @return null if read OK, an error if a problem happened
     */
    public/* @Nullable */IResponse loadLogic(String logicName,
            SymbolTable symTable, /* @Nullable */IPos pos) {
        ILogic sx;
        try {
            FoundLogic found = findLogicFile(logicName, pos);
            sx = found.logic();
            if (!(sx instanceof org.smtlib.logic.Logic) && (sx.value(LANGUAGE) != null || sx.value(EXTENSIONS) != null)) {
                // Informal restrictions (:language, :extensions) are checked only by a class
                // org.smtlib.logic.<name>; without one: an error for a logic jSMTLIB supplies, a
                // warning for one from the logic path. A logic of signatures alone needs no class.
                String msg = "The logic " + logicName + " cannot be checked: there is no implementation class org.smtlib.logic." + logicName;
                if (!found.userSupplied()) return smtConfig.responseFactory.error(pos, msg);
                smtConfig.log.logWarning(pos, msg + "; its restrictions are not checked");
            }
        } catch (SMTLIBException e) {
            return e.errorResponse;
        }
        symTable.logicInUse = sx;
        return loadLogic(sx, symTable);
    }

    /**
     * Loads a theory into the given symbol table.
     * 
     * @param theoryName
     *            the theory to load
     * @param symTable
     *            the symbol table into which to put the theory
     * @return null if OK, otherwise an error as a IResponse
     */
    public/* @Nullable */IResponse loadTheory(String theoryName,
            SymbolTable symTable) {
        ITheory th = null;
        try {
            th = findTheory(theoryName);
        } catch (SMTLIBException e) {
            return e.errorResponse;
        }

        if (smtConfig.verbose != 0) {
            smtConfig.log.logDiag("#Installing theory " + theoryName);
        }

        /* @Nullable */IResponse response = loadTheory(th, symTable);
        if (response == null) {
            // |= not =: these accumulate across every theory a logic loads (QF_BVFP loads
            // both FixedSizeBitVectors and FloatingPoint), so a plain assignment would have
            // each theory clear the flags the previous ones set.
            symTable.bitVectorTheorySet |= theoryName.equals("Fixed_Size_BitVectors") || theoryName.equals("FixedSizeBitVectors");
            symTable.realsIntsTheorySet |= theoryName.equals("Reals_Ints");
            symTable.intsTheorySet |= theoryName.equals("Ints");
            symTable.floatingPointTheorySet |= theoryName.equals("FloatingPoint");
        }
        return response;
    }

    private <T extends IPos.IPosable> T setPos(T p, IPos pos) { p.setPos(pos); return p; }

    /** Loads the theories of the given logic into the symbol table; returns null on success, or an error
     *  response. */
    public /* @Nullable */ IResponse loadLogic(ILogic logicExpr, SymbolTable symTable) {
        String logicName = logicExpr.logicName().value();

        IAttributeValue version = logicExpr.value(SMTLIB_VERSION);
        if (version == null) return smtConfig.responseFactory.error("Logic definition for " + logicName + " is missing the " + SMTLIB_VERSION + " attribute");

        IAttributeValue o = logicExpr.value(THEORIES);
        if (!(o instanceof ISexpr.ISeq)) {
            return smtConfig.responseFactory.error("Expected a list of theories for the value of the " + THEORIES + " attribute");
        }
        IResponse res = loadTheory(CORE, symTable);
        if (res != null) return res;
        ISexpr.ISeq theories = (ISexpr.ISeq) o;
        for (ISexpr theory : theories.sexprs()) {
            if (!(theory instanceof IExpr.ISymbol)) return smtConfig.responseFactory.error("Expected a simple symbol to designate a theory");
            ISymbol theoryName = (IExpr.ISymbol) theory;
            if (CORE.equals(theoryName.value())) continue;
            if ("ALL".equals(logicName)) {
                // ALL holds every theory of the configured version: take the versioned copy if
                // there is one, and skip a theory that exists only in a newer version.
                boolean savedRelax = smtConfig.relax;
                smtConfig.relax = true;
                ITheory th;
                try {
                    th = findTheory(theoryName.value());
                } catch (SMTLIBException e) {
                    return e.errorResponse;
                } finally {
                    smtConfig.relax = savedRelax;
                }
                IAttributeValue tv = th.value(SMTLIB_VERSION);
                if (tv instanceof IDecimal) {
                    SMT.Configuration.SMTLIB ver = SMT.Configuration.SMTLIB.find("V" + tv.toString());
                    if (ver != null && !smtConfig.atLeastVersion(ver)) continue;
                }
                res = loadTheory(th, symTable);
                if (res == null) {
                    String tname = th.theoryName().value();
                    // |= not =: this runs once per theory in the logic's :theories list, so a
                    // plain assignment would leave only the last theory's flag set.
                    symTable.bitVectorTheorySet |= tname.equals("Fixed_Size_BitVectors") || tname.equals("FixedSizeBitVectors");
                    symTable.realsIntsTheorySet |= tname.equals("Reals_Ints");
                    symTable.intsTheorySet |= tname.equals("Ints");
                    symTable.floatingPointTheorySet |= tname.equals("FloatingPoint");
                }
            } else {
                res = loadTheory(theoryName.value(), symTable);
            }
            if (res != null) return res;
        }
        return null;
    }

    /** Loads the sorts and functions of the given theory into the symbol table; returns null on success, or
     *  an error response. */
    public /* @Nullable */ IResponse loadTheory(ITheory theory, SymbolTable symTable) {
        String theoryName = theory.theoryName().value();

        IAttributeValue version = theory.value(SMTLIB_VERSION);
        if (version == null) return smtConfig.responseFactory.error("Theory definition for " + theoryName + " is missing the " + SMTLIB_VERSION + " attribute");

        for (IAttributeValue sortsVal : theory.values(SORTS)) {
            if (!(sortsVal instanceof ISexpr.ISeq)) {
                return smtConfig.responseFactory.error("The list of sorts in theory " + theoryName + " is ill-formed: " + sortsVal);
            }
            Iterator<ISexpr> iter = ((ISexpr.ISeq) sortsVal).sexprs().iterator();
            while (iter.hasNext()) {
                ISexpr.ISeq sx = (ISexpr.ISeq) iter.next();
                Iterator<ISexpr> iter2 = sx.sexprs().iterator();
                IExpr.ISymbol name = (IExpr.ISymbol) iter2.next();
                INumeral arity = (IExpr.INumeral) iter2.next();
                ISexpr key = iter2.hasNext() ? iter2.next() : null;
                if (key != null && !(key instanceof IExpr.IKeyword)) {
                    return smtConfig.responseFactory.error("Ill-formed attribute in the declaration of sort " + name + ": " + key);
                }
                List<IExpr.IAttribute<?>> attrs = parseAttributeTail(iter2, key);
                for (IExpr.IAttribute<?> a : attrs) {
                    String kw = a.keyword().value();
                    if (kw.equals(":right-assoc")) {
                        if (a.attrValue() != null) {
                            return smtConfig.responseFactory.error("The :right-assoc attribute takes no value (declaration of sort " + name + "), in theory " + theoryName);
                        }
                        if (arity.intValue() != 2) {
                            return smtConfig.responseFactory.error("The :right-assoc attribute of sort " + name + " needs arity 2, in theory " + theoryName);
                        }
                    } else if (SymbolTable.ASSOC_ATTRIBUTES.contains(kw)) {
                        smtConfig.log.logWarning(a.keyword().pos(),
                                "The " + kw + " attribute has no meaning on a sort declaration and is ignored (sort "
                                + name + ", in theory " + theoryName + ")");
                    }
                }
                symTable.addLogicSymbol(name, true);
                // Float16/Float32/Float64/Float128 are synonyms for (_ FloatingPoint eb sb)
                // instances, which SymbolTable.lookupSort provides; registered here they would
                // be new sorts, distinct from the ones they abbreviate.
                if (theoryName.equals("FloatingPoint") && (name.value().equals("Float16")
                        || name.value().equals("Float32") || name.value().equals("Float64")
                        || name.value().equals("Float128"))) {
                    continue;
                }
                symTable.addSortDefinition(name, arity, attrs, true);
                if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Added sort " + name);
            }
        }

        for (IAttributeValue funsVal : theory.values(FUNS)) {
            IResponse r = loadFuns(funsVal, theoryName, symTable);
            if (r != null) return r;
        }
        return null;
    }

    /** Parses a trailing attribute* tail (keyword [value] pairs) from a sort_symbol_decl or
     * fun_symbol_decl's sexpr, given the first attribute keyword already read from the
     * iterator (or null if there is no attribute tail at all). Shared by loadTheory's sort
     * declarations and loadFuns' function declarations, since both end with the same
     * attribute* grammar production. */
    private List<IExpr.IAttribute<?>> parseAttributeTail(Iterator<ISexpr> iter2, /*@Nullable*/ ISexpr firstKey) {
        List<IExpr.IAttribute<?>> attrs = new LinkedList<IExpr.IAttribute<?>>();
        ISexpr key = firstKey;
        if (key != null) while (true) {
            if (iter2.hasNext()) {
                ISexpr key2 = iter2.next();
                if (key2 instanceof IExpr.IKeyword) {
                    attrs.add(setPos(smtConfig.exprFactory.attribute((IExpr.IKeyword) key, null), key.pos()));
                    key = key2;
                } else {
                    // Not a keyword, so a list, symbol or literal: an attribute value
                    attrs.add(setPos(smtConfig.exprFactory.attribute((IExpr.IKeyword) key, (IAttributeValue) key2),
                            Pos.span(key.pos(), key2.pos())));
                    if (!iter2.hasNext()) break;
                    // keyword-with-value followed by more attributes (e.g. ":weight 3 :chainable");
                    // no current theory exercises this path but it is correct and must remain.
                    key = iter2.next();
                }
            } else {
                attrs.add(setPos(smtConfig.exprFactory.attribute((IExpr.IKeyword) key, null), key.pos()));
                break;
            }
        }
        return attrs;
    }

    /** Loads all the functions listed in the 'funsValue' into the symbol table */
    private /* @Nullable */ IResponse loadFuns(IAttributeValue funsVal, String theoryName, SymbolTable symTable) {
        if (!(funsVal instanceof ISexpr.ISeq)) return smtConfig.responseFactory.error("Expected a sequence of function declarations instead of " + funsVal);
        Iterator<ISexpr> iter = ((ISexpr.ISeq) funsVal).sexprs().iterator();
        while (iter.hasNext()) {
            ISexpr next = iter.next();
            if (!(next instanceof ISexpr.ISeq)) continue;
            ISexpr.ISeq sx = (ISexpr.ISeq) next;
            if (sx.sexprs().isEmpty()) {
                return smtConfig.responseFactory.error("Ill-formed function declaration in theory " + theoryName + ": " + sx);
            }
            ISexpr first = sx.sexprs().get(0);
            if (!(first instanceof IExpr.ISymbol)) continue;
            IExpr.ISymbol sym = (IExpr.ISymbol) first;
            String name = sym.value();
            if (name.equals(PAR)) {
                IResponse r = loadParFun(sx, theoryName, symTable);
                if (r != null) return r;
                continue;
            }
            Iterator<ISexpr> iter2 = sx.sexprs().iterator();
            iter2.next();
            List<ISort> sorts = new LinkedList<ISort>();
            ISexpr key = null;
            while (iter2.hasNext()) {
                key = iter2.next();
                if (key instanceof IExpr.IKeyword) break;
                ISort ss = asSort(key, symTable);
                if (ss == null) return smtConfig.responseFactory.error("Unknown sort given: " + key);
                sorts.add(ss);
                key = null;
            }
            if (sorts.isEmpty()) {
                return smtConfig.responseFactory.error("Ill-formed function declaration in theory " + theoryName + " (expected at least a result sort): " + sx);
            }
            ISort result = sorts.remove(sorts.size() - 1);
            List<IExpr.IAttribute<?>> attrs = parseAttributeTail(iter2, key);
            ISort.IFcnSort fcnSort = smtConfig.sortFactory.createFcnSort(sorts.toArray(new ISort[sorts.size()]), result);
            SymbolTable.Entry entry = new SymbolTable.Entry(sym, fcnSort, attrs, null);
            String bad = symTable.checkAttributes(entry);
            if (bad != null) return smtConfig.responseFactory.error(bad + ", in theory " + theoryName);
            symTable.addLogicSymbol(sym, false);
            boolean b = symTable.add(entry, true, true);
            if (!b) return smtConfig.responseFactory.error("Failed to add to symbol table: " + smtConfig.defaultPrinter.toString(sym) + " " + smtConfig.defaultPrinter.toString(fcnSort));
            if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Added symbol " + name);
        }
        return null;
    }

    /** Parses a par_fun_symbol_decl, ( par ( symbol+ ) ( identifier sort+ attribute* ) ),
     * registering a poly Entry whose sort/attributes may reference the declared parameters
     * as ISort.IParameter placeholders (e.g. HO-Core.smt2's (par (A B) (@ (-> A B) A B
     * :left-assoc))). The parameter symbols are bound as arity-0 sorts in a scope pushed
     * just for resolving this one declaration -- the same technique
     * TypeChecker.checkSortAbbreviation() uses for a define-sort's own parameters -- so that
     * asSort() can resolve occurrences of them the same way it resolves any other sort name. */
    private /* @Nullable */ IResponse loadParFun(ISexpr.ISeq parDecl, String theoryName, SymbolTable symTable) {
        List<ISexpr> parElems = parDecl.sexprs();
        if (parElems.size() != 3 || !(parElems.get(1) instanceof ISexpr.ISeq) || !(parElems.get(2) instanceof ISexpr.ISeq)) {
            return smtConfig.responseFactory.error("Ill-formed par function declaration in theory " + theoryName + ": " + parDecl);
        }
        List<ISexpr> paramSyms = ((ISexpr.ISeq) parElems.get(1)).sexprs();
        ISexpr.ISeq decl = (ISexpr.ISeq) parElems.get(2);
        if (decl.sexprs().isEmpty() || !(decl.sexprs().get(0) instanceof IExpr.ISymbol)) {
            return smtConfig.responseFactory.error("Ill-formed par function declaration in theory " + theoryName + ": " + parDecl);
        }
        IExpr.ISymbol sym = (IExpr.ISymbol) decl.sexprs().get(0);

        symTable.push();
        try {
            List<ISort.IParameter> params = new LinkedList<ISort.IParameter>();
            for (ISexpr pe : paramSyms) {
                if (!(pe instanceof IExpr.ISymbol)) {
                    return smtConfig.responseFactory.error("Ill-formed parameter in theory " + theoryName + ": " + pe);
                }
                IExpr.ISymbol psym = (IExpr.ISymbol) pe;
                if (!symTable.addSortParameter(psym, false)) {
                    return smtConfig.responseFactory.error("Duplicate parameter " + psym + " in theory " + theoryName);
                }
                params.add((ISort.IParameter) symTable.lookupSort(psym));
            }

            Iterator<ISexpr> iter2 = decl.sexprs().iterator();
            iter2.next();
            List<ISort> sorts = new LinkedList<ISort>();
            ISexpr key = null;
            while (iter2.hasNext()) {
                key = iter2.next();
                if (key instanceof IExpr.IKeyword) break;
                ISort ss = asSort(key, symTable);
                if (ss == null) return smtConfig.responseFactory.error("Unknown sort given: " + key);
                sorts.add(ss);
                key = null;
            }
            if (sorts.isEmpty()) {
                return smtConfig.responseFactory.error("Ill-formed par function declaration in theory " + theoryName + " (expected at least a result sort): " + parDecl);
            }
            ISort result = sorts.remove(sorts.size() - 1);
            List<IExpr.IAttribute<?>> attrs = parseAttributeTail(iter2, key);
            ISort.IFcnSort fcnSort = smtConfig.sortFactory.createFcnSort(sorts.toArray(new ISort[sorts.size()]), result);
            SymbolTable.Entry entry = new SymbolTable.Entry(sym, fcnSort, attrs, params);
            String bad = symTable.checkAttributes(entry);
            if (bad != null) return smtConfig.responseFactory.error(bad + ", in theory " + theoryName);
            symTable.addLogicSymbol(sym, false);
            boolean b = symTable.add(entry, true, true);
            if (!b) return smtConfig.responseFactory.error("Failed to add to symbol table: " + smtConfig.defaultPrinter.toString(sym));
            if (smtConfig.verbose != 0) smtConfig.log.logDiag("#Added symbol " + sym.value());
        } finally {
            symTable.pop();
        }
        return null;
    }

    /** Resolves a sort written in a theory file (a sort name or a sort family applied to sorts) against the
     *  symbol table; returns null if it cannot. */
    public /* @Nullable */ ISort asSort(ISexpr sexpr, SymbolTable symtab) {
        if (sexpr instanceof IExpr.ISymbol) {
            IExpr.ISymbol sym = (IExpr.ISymbol) sexpr;
            ISort.IDefinition def = symtab.lookupSort(sym);
            if (def == null || def.intArity() != 0) return null;
            // A par-declared parameter (e.g. A, B in (par (A B) ...)) must be returned as-is,
            // not wrapped in a fresh sort application: parameters are compared by the identity of
            // the declared parameter (IParameter.declared()), so later substitution/unification
            // needs this to be that object, not a new node that merely refers to it.
            if (def instanceof ISort.IParameter) return (ISort.IParameter) def;
            ISort.IApplication sort = smtConfig.sortFactory.createSortExpression(def.identifier());
            sort.definition(def);
            return sort;
        }
        if (sexpr instanceof ISexpr.ISeq) {
            // A compound sort expression, e.g. (-> A B): the head must be a declared sort
            // family (not an abbreviation or parameter -- those aren't callable like this),
            // and each remaining element is itself resolved recursively (so this also handles
            // nested compound sorts and parameter references anywhere within).
            List<ISexpr> elems = ((ISexpr.ISeq) sexpr).sexprs();
            if (elems.isEmpty() || !(elems.get(0) instanceof IExpr.ISymbol)) return null;
            ISort.IDefinition def = symtab.lookupSort((IExpr.ISymbol) elems.get(0));
            if (!(def instanceof ISort.IFamily)) return null;
            List<ISort> args = new LinkedList<ISort>();
            for (int i = 1; i < elems.size(); i++) {
                ISort arg = asSort(elems.get(i), symtab);
                if (arg == null) return null;
                args.add(arg);
            }
            if (args.size() != def.intArity()) return null;
            return def.eval(args);
        }
        return null;
    }

    /** A checked exception used internally to propagate SMT-LIB errors that carry an IResponse.IError. */
    static public class SMTLIBException extends Exception {
        private static final long serialVersionUID = 1L;
        /** The error response describing the problem that caused this exception. */
        @SuppressWarnings("serial")
        public IResponse.IError errorResponse;

        /** Creates an SMTLIBException wrapping the given error response. */
        public SMTLIBException(IResponse.IError err) {
            this.errorResponse = err;
        }
    }

    /** Called at branches that should never be executed in a correct program;
     *  prints a stack trace so that JaCoCo coverage failures are immediately visible at runtime.
     *  It prints to stderr: stdout may be a protocol channel (the language server's). */
    public static void jacocoNeverExecuted() {
        RuntimeException e = new RuntimeException("Utils.jacocoNeverExecuted is unexpectedly called");
        System.err.println(e.getMessage());
        e.printStackTrace(System.err);
    }

    /** An error message if the numeral, used as an index, is too large for an int (#188); else null */
    public static /*@Nullable*/ String indexTooLarge(IExpr.INumeral n) {
        return n.value().bitLength() > 31
                ? "The index " + n.value() + " is too large (at most " + Integer.MAX_VALUE + ")" : null;
    }
}
