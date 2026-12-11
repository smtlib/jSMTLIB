/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib;

import java.util.ArrayList;
import java.util.EnumMap;
import java.util.List;
import java.util.Map;
import java.util.Properties;
import java.util.function.Function;

/** The rules by which a session resolves solver names (#259); see {@link SmtSession}. */
final class SolverNames {

    static final String[] SUFFIXES = { Utils.PROPS_EXEC_SUFFIX, Utils.PROPS_ADAPTER_SUFFIX,
            Utils.PROPS_COMMAND_SUFFIX, SolverCapabilities.PROPS_CAPABILITIES_SUFFIX };

    /** The adapter used when no level names one */
    static final String GENERIC_ADAPTER = "org.smtlib.solvers.Solver_smt";

    private final Properties props;
    private final String os;
    private final String arch;
    private final Function<String, Class<?>> classLookup;

    SolverNames(Properties props, String os, String arch, Function<String, Class<?>> classLookup) {
        this.props = props;
        this.os = os;
        this.arch = arch;
        this.classLookup = classLookup;
    }

    /** What a name resolves to, before the executable is located */
    record Resolution(String adapterClassName, /*@Nullable*/ Class<?> adapterClass,
            /*@Nullable*/ String executable, /*@Nullable*/ List<String> command, boolean known,
            Map<SolverCapabilities.Capability, SolverCapabilities.Support> capabilities) {}

    /** The levels of a name, most specific first: z3-4.3.1, z3-4.3, z3-4, z3 */
    static List<String> levels(String name) {
        List<String> list = new ArrayList<>();
        list.add(name);
        String family = SolverCapabilities.family(name);
        if (family == null) return list;
        String n = name;
        while (!n.equals(family)) {
            int dot = n.lastIndexOf('.');
            n = dot > family.length() ? n.substring(0, dot) : family;
            list.add(n);
        }
        return list;
    }

    /** The property for the name and suffix: its {@code .<os>-<arch>} variant, then {@code .<os>}, then the
     *  plain key; null if none is given or the value is blank */
    /*@Nullable*/ String get(String name, String suffix) {
        String key = Utils.PROPS_SOLVER_PREFIX + name + suffix;
        String v = props.getProperty(key + "." + os + "-" + arch);
        if (v == null) v = props.getProperty(key + "." + os);
        if (v == null) v = props.getProperty(key);
        return v == null || v.isBlank() ? null : v.trim();
    }

    /** Whether the properties have any entry for exactly this name */
    boolean hasEntries(String name) {
        String prefix = Utils.PROPS_SOLVER_PREFIX + name;
        for (String key : props.stringPropertyNames()) {
            if (!key.startsWith(prefix)) continue;
            String rest = key.substring(prefix.length());
            for (String suffix : SUFFIXES) {
                if (rest.equals(suffix) || rest.startsWith(suffix + ".")) return true;
            }
        }
        return false;
    }

    /** The full name of an adapter class given by the user: a name with no package is in org.smtlib.solvers */
    static String adapterClassName(String adapter) {
        return adapter.indexOf('.') >= 0 ? adapter : "org.smtlib.solvers." + adapter;
    }

    /** Resolves the name; the executable and adapter given (each may be null) take the place of those the
     *  name resolves to, and either makes the name known
     * @throws ISolver.CreationException if the adapter given, or one a level's .adapter property names, is not
     *         found
     * @throws IllegalArgumentException if a .capabilities or .command entry is not valid */
    Resolution resolve(String name, /*@Nullable*/ String executable, /*@Nullable*/ String givenAdapter)
            throws ISolver.CreationException {
        if (name.equals(Utils.TEST_SOLVER)) {
            return new Resolution(org.smtlib.solvers.Solver_test.class.getName(), org.smtlib.solvers.Solver_test.class,
                    null, null, true, capabilities(name));
        }
        List<String> levels = levels(name);
        boolean known = executable != null;
        String adapterName = null;
        Class<?> adapter = null;
        if (givenAdapter != null) {
            adapterName = adapterClassName(givenAdapter);
            adapter = classLookup.apply(adapterName);
            if (adapter == null) {
                throw new ISolver.CreationException("Could not find the adapter class " + adapterName + " given for "
                        + name);
            }
        }
        List<String> command = null;
        for (String level : levels) {
            known |= hasEntries(level);
            if (adapter == null) {
                String a = get(level, Utils.PROPS_ADAPTER_SUFFIX);
                if (a != null) {
                    adapter = classLookup.apply(a);
                    if (adapter == null) {
                        throw new ISolver.CreationException("Could not find the adapter class " + a + " named by "
                                + Utils.PROPS_SOLVER_PREFIX + level + Utils.PROPS_ADAPTER_SUFFIX);
                    }
                    adapterName = a;
                } else {
                    String c = "org.smtlib.solvers.Solver_" + level.replace('-', '_').replace('.', '_');
                    adapter = classLookup.apply(c);
                    if (adapter != null) adapterName = c;
                }
            }
            if (command == null) {
                String c = get(level, Utils.PROPS_COMMAND_SUFFIX);
                if (c != null) {
                    command = List.of(c.split(","));
                    if (command.isEmpty()) {
                        throw new IllegalArgumentException("The command given by " + Utils.PROPS_SOLVER_PREFIX + level
                                + Utils.PROPS_COMMAND_SUFFIX + " has no content");
                    }
                }
            }
        }
        known |= adapter != null;
        if (adapter == null) {
            adapterName = GENERIC_ADAPTER;
            adapter = org.smtlib.solvers.Solver_smt.class;
        }
        // The executable is not inherited: the one given, the name's own, else the name itself (unless a
        // command with no %exec% is the whole launch)
        String exec = executable != null ? executable : get(name, Utils.PROPS_EXEC_SUFFIX);
        if (exec == null && (command == null || command.contains("%exec%"))) exec = name;
        return new Resolution(adapterName, adapter, exec, command, known, capabilities(name));
    }

    /** For each capability, what the most specific level that records it says; UNKNOWN if none does */
    Map<SolverCapabilities.Capability, SolverCapabilities.Support> capabilities(String name) {
        Map<SolverCapabilities.Capability, SolverCapabilities.Support> result =
                new EnumMap<>(SolverCapabilities.Capability.class);
        for (String level : levels(name)) {
            String entry = get(level, SolverCapabilities.PROPS_CAPABILITIES_SUFFIX);
            if (entry == null) continue;
            String propName = Utils.PROPS_SOLVER_PREFIX + level + SolverCapabilities.PROPS_CAPABILITIES_SUFFIX;
            Map<SolverCapabilities.Capability, SolverCapabilities.Support> here =
                    new EnumMap<>(SolverCapabilities.Capability.class);
            for (String token : entry.split(",")) {
                token = token.trim();
                if (token.isEmpty()) continue;
                boolean negated = token.startsWith("-");
                String n = negated ? token.substring(1) : token;
                SolverCapabilities.Capability c = SolverCapabilities.Capability.lookup(n);
                if (c == null) throw new IllegalArgumentException("Unknown capability '" + n + "' in " + propName);
                SolverCapabilities.Support s = negated ? SolverCapabilities.Support.NO : SolverCapabilities.Support.YES;
                if (here.getOrDefault(c, s) != s) {
                    throw new IllegalArgumentException("Capability '" + n + "' is both supported and unsupported in "
                            + propName);
                }
                here.put(c, s);
            }
            for (Map.Entry<SolverCapabilities.Capability, SolverCapabilities.Support> e : here.entrySet()) {
                result.putIfAbsent(e.getKey(), e.getValue());
            }
        }
        for (SolverCapabilities.Capability c : SolverCapabilities.Capability.values()) {
            result.putIfAbsent(c, SolverCapabilities.Support.UNKNOWN);
        }
        return Map.copyOf(result);
    }
}
