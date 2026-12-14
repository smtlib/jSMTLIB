package org.smtlib.sexpr;

import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;

import org.smtlib.SMT.Configuration.SMTLIB;
import org.smtlib.command.*;

/** Constants and reserved-word sets specific to the S-expression concrete syntax. */
public class Utils {

    /** Concrete syntax for the match token */
    public static final String MATCH      = "match";
    /** Concrete syntax for the lambda token (SMT-LIB 2.7ff, HO-Core theory) */
    public static final String LAMBDA     = "lambda";
    /** Concrete syntax for the special NUMERAL token */
    public static final String NUMERAL    = "NUMERAL";
    /** Concrete syntax for the special DECIMAL token */
    public static final String DECIMAL    = "DECIMAL";
    /** Concrete syntax for the special STRING token */
    public static final String STRING     = "STRING";
    /** Concrete syntax for the special BINARY token */
    public static final String BINARY     = "BINARY";
    /** Concrete syntax for the special HEXADECIMAL token */
    public static final String HEXADECIMAL = "HEXADECIMAL";
    /** Concrete syntax for the token that starts a parameterized identifier */
    public static final String PARAM = "_";
    /** The _ wildcard in match patterns */
    public static final String WILDCARD = org.smtlib.Utils.WILDCARD;
    /** Concrete syntax for the token that starts an attributed expression */
    public static final String ATTRIBUTE = "!";

    /** The keyword for a quantifier trigger pattern attribute */
    public static final String PATTERN = org.smtlib.Utils.PATTERN;

    // SMT-LIB keyword strings used by the sexpr parser and printer; values
    // match org.smtlib.Utils but are held here so Parser/Printer need only one Utils import.
    public static final String AS      = org.smtlib.Utils.AS;
    public static final String EXISTS  = org.smtlib.Utils.EXISTS;
    public static final String FORALL  = org.smtlib.Utils.FORALL;
    public static final String LET     = org.smtlib.Utils.LET;
    public static final String LOGIC   = org.smtlib.Utils.LOGIC;
    public static final String PAR     = org.smtlib.Utils.PAR;
    public static final String THEORY  = org.smtlib.Utils.THEORY;

    /** Reserved words that are not commands (e.g. keywords, built-in tokens) */
    static public final Set<String> reservedWordsNotCommands;
    /** All reserved words (reserved-non-commands plus command names) */
    static public final Set<String> reservedWords;
    /** The SMT-LIB version in which a reserved word became reserved, for those not reserved in V2.0 */
    static public final Map<String,SMTLIB> reservedSince;
    static {
        Set<String> notCmds = new HashSet<>();
        notCmds.add(ATTRIBUTE);
        notCmds.add(PARAM);
        notCmds.add(AS);
        notCmds.add(BINARY);
        notCmds.add(DECIMAL);
        notCmds.add(EXISTS);
        notCmds.add(FORALL);
        notCmds.add(HEXADECIMAL);
        notCmds.add(LAMBDA);
        notCmds.add(LET);
        notCmds.add(MATCH);
        notCmds.add(NUMERAL);
        notCmds.add(PAR);
        notCmds.add(STRING);
        reservedWordsNotCommands = Collections.unmodifiableSet(notCmds);

        // When adding a standard command class (org.smtlib.command.C_*), add its commandName here.
        // Extension commands (org.smtlib.ext) are deliberately not reserved words (#80): without
        // --relax they do not exist, so SMT-LIB makes their names ordinary symbols, and with
        // --relax no command name is reserved (see SMT.Configuration.isReservedWord).
        Set<String> all = new HashSet<>(notCmds);
        all.add(C_assert.commandName);
        all.add(C_check_sat.commandName);
        all.add(C_check_sat_assuming.commandName);
        all.add(C_declare_const.commandName);
        all.add(C_declare_datatype.commandName);
        all.add(C_declare_datatypes.commandName);
        all.add(C_declare_fun.commandName);
        all.add(C_declare_sort.commandName);
        all.add(C_declare_sort_parameter.commandName);
        all.add(C_define_const.commandName);
        all.add(C_define_fun.commandName);
        all.add(C_define_fun_rec.commandName);
        all.add(C_define_funs_rec.commandName);
        all.add(C_define_sort.commandName);
        all.add(C_echo.commandName);
        all.add(C_exit.commandName);
        all.add(C_get_assertions.commandName);
        all.add(C_get_assignment.commandName);
        all.add(C_get_info.commandName);
        all.add(C_get_model.commandName);
        all.add(C_get_option.commandName);
        all.add(C_get_proof.commandName);
        all.add(C_get_unsat_assumptions.commandName);
        all.add(C_get_unsat_core.commandName);
        all.add(C_get_value.commandName);
        all.add(C_pop.commandName);
        all.add(C_push.commandName);
        all.add(C_reset.commandName);
        all.add(C_reset_assertions.commandName);
        all.add(C_set_info.commandName);
        all.add(C_set_logic.commandName);
        all.add(C_set_option.commandName);
        reservedWords = Collections.unmodifiableSet(all);

        // From the reserved-word lists of the V2.0, V2.5, V2.6 and V2.7 references (the V2.5 and V2.6
        // appendix lists omit define-funs-rec, but every command name is reserved)
        Map<String,SMTLIB> since = new HashMap<>();
        for (String w : new String[] { BINARY, HEXADECIMAL, C_check_sat_assuming.commandName,
                C_declare_const.commandName, C_define_fun_rec.commandName, C_define_funs_rec.commandName,
                C_echo.commandName, C_get_model.commandName, C_get_unsat_assumptions.commandName,
                C_reset.commandName, C_reset_assertions.commandName }) since.put(w, SMTLIB.V25);
        for (String w : new String[] { MATCH, C_declare_datatype.commandName,
                C_declare_datatypes.commandName }) since.put(w, SMTLIB.V26);
        for (String w : new String[] { LAMBDA, C_define_const.commandName,
                C_declare_sort_parameter.commandName }) since.put(w, SMTLIB.V27);
        reservedSince = Collections.unmodifiableMap(since);
    }

    private Utils() {}
}
