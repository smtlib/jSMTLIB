/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.util.Properties;

/** Whether a solver supports a capability, as recorded per solver name in jsmtlib.properties (#157):
 *  {@code org.smtlib.solver_<name>.capabilities=strings,-proofs,...} -- a name records a supported
 *  capability, a {@code -}name an unsupported one. A capability the solver's entry does not mention is
 *  taken from the next less specific level of the name ({@code z3-4.3.1}, {@code z3-4.3}, {@code z3-4},
 *  {@code z3}; #259). A capability no level records is {@link Support#UNKNOWN}. */
public final class SolverCapabilities {

    private SolverCapabilities() {}

    /** The capabilities that can be queried; {@link #token} is the name used in the properties */
    public enum Capability {
        /** The Strings theory. */
        STRINGS("strings"),
        /** The FloatingPoint theory. */
        FLOATING_POINT("floating-point"),
        /** Algebraic datatypes. */
        DATATYPES("datatypes"),
        /** get-proof returns a parsable s-expression (SMT-LIB fixes no proof format) */
        PROOFS("proofs");

        /** The capability's name in the properties. */
        public final String token;

        Capability(String token) {
            this.token = token;
        }

        /** The capability whose token or enum name is the given name, ignoring case; null if none */
        public static /*@Nullable*/ Capability lookup(String name) {
            for (Capability c : values()) {
                if (c.token.equalsIgnoreCase(name) || c.name().equalsIgnoreCase(name)) return c;
            }
            return null;
        }
    }

    /** The answer to a query; UNKNOWN means the solver's entry does not record the capability */
    public enum Support {
        /** Recorded as supported */
        YES,
        /** Recorded as unsupported */
        NO,
        /** Not recorded */
        UNKNOWN
    }

    /** The suffix of the property that lists a solver's capabilities */
    public static final String PROPS_CAPABILITIES_SUFFIX = ".capabilities";

    private static /*@Nullable*/ Properties defaultProps;

    /** The merged jsmtlib.properties, read once, on first use */
    private static synchronized Properties defaultProperties() {
        if (defaultProps == null) defaultProps = new SMT.Configuration().readProperties();
        return defaultProps;
    }

    /** Whether the solver supports the capability, according to the merged jsmtlib.properties
     * @throws IllegalArgumentException if the solver's entry has an unknown or contradictory token */
    public static Support supports(String solvername, Capability capability) {
        return supports(defaultProperties(), solvername, capability);
    }

    /** As {@link #supports(String, Capability)}, with the capability given by its token or enum name
     * @throws IllegalArgumentException if there is no such capability */
    public static Support supports(String solvername, String capability) {
        Capability c = Capability.lookup(capability);
        if (c == null) throw new IllegalArgumentException("No such solver capability: " + capability);
        return supports(solvername, c);
    }

    /** Whether the solver supports the capability, according to the given properties: what the most specific
     *  level of the name (z3-4.3.1, z3-4.3, z3-4, z3) records, as {@link SmtSession} resolves it (#259)
     * @throws IllegalArgumentException if a level's entry has an unknown or contradictory token */
    public static Support supports(Properties props, String solvername, Capability capability) {
        return new SolverNames(props, SMT.platformName(), SessionImpl.archName(), SolverResolver::forName)
                .capabilities(solvername).get(capability);
    }

    /** The family name: the solver name before the first '-' followed by a digit; null if there is none */
    public static /*@Nullable*/ String family(String solvername) {
        for (int i = 0; i + 1 < solvername.length(); i++) {
            if (solvername.charAt(i) == '-' && Character.isDigit(solvername.charAt(i + 1))) {
                return i == 0 ? null : solvername.substring(0, i);
            }
        }
        return null;
    }
}
