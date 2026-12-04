package org.smtlib.impl;

import java.io.FileWriter;
import java.io.IOException;
import java.io.PrintWriter;
import java.util.Map;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicInteger;

/** TEMPORARY (#187): reports each call of equals on two distinct nodes that the former content equality
 *  equated. JSMTLIB_EQPROBE=throw throws an IllegalStateException; JSMTLIB_EQPROBE=DIR (a directory) writes
 *  per-JVM counts of the calling sites there at exit; unset does nothing. */
public final class EqProbe {
    private static final String MODE = System.getenv("JSMTLIB_EQPROBE");
    private static final boolean THROW = "throw".equals(MODE);
    private static final String DIR = THROW ? null : MODE;
    /** Whether reports are made at all */
    static final boolean ON = MODE != null;
    private static final Map<String, AtomicInteger> counts = new ConcurrentHashMap<>();
    private static final Map<String, String> samples = new ConcurrentHashMap<>();

    static {
        if (DIR != null) {
            Runtime.getRuntime().addShutdownHook(new Thread(EqProbe::dump));
        }
    }

    private EqProbe() {}

    private static boolean internal(StackWalker.StackFrame f) {
        String c = f.getClassName();
        if (c.startsWith("java.") || c.startsWith("jdk.") || c.startsWith("sun.")) return true;
        if (c.equals(EqProbe.class.getName())) return true;
        String m = f.getMethodName();
        return c.startsWith("org.smtlib.impl.") && (m.equals("equals") || m.equals("contentEquals"));
    }

    static void record(Object self, Object other) {
        if (THROW) throw new IllegalStateException("#187: equals on distinct but content-equal nodes: "
                + self.getClass().getSimpleName() + " " + self + " / " + other);
        if (DIR == null) return;
        java.util.List<StackWalker.StackFrame> frames = StackWalker.getInstance().walk(s ->
                s.filter(f -> !internal(f)).limit(6).collect(java.util.stream.Collectors.toList()));
        if (frames.isEmpty()) return;
        StackWalker.StackFrame f = frames.get(0);
        String key = self.getClass().getSimpleName() + " @ " + f.getClassName() + "." + f.getMethodName()
                + ":" + f.getLineNumber();
        counts.computeIfAbsent(key, k -> new AtomicInteger()).incrementAndGet();
        if (!samples.containsKey(key)) {
            StringBuilder sb = new StringBuilder();
            for (int i = 1; i < frames.size(); i++) {
                StackWalker.StackFrame g = frames.get(i);
                sb.append("    <- ").append(g.getClassName()).append('.').append(g.getMethodName())
                        .append(':').append(g.getLineNumber()).append('\n');
            }
            samples.put(key, sb.toString());
        }
    }

    private static void dump() {
        if (counts.isEmpty()) return;
        String file = DIR + "/eq-" + ProcessHandle.current().pid() + ".txt";
        try (PrintWriter w = new PrintWriter(new FileWriter(file, true))) {
            for (Map.Entry<String, AtomicInteger> e : counts.entrySet()) {
                w.println(e.getValue().get() + "\t" + e.getKey());
                w.print(samples.get(e.getKey()));
            }
        } catch (IOException ex) {
            // experiment only
        }
    }
}
