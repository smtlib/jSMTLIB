package org.smtlib.test;

import java.io.PrintWriter;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

import org.junit.runner.Description;
import org.junit.runner.Result;
import org.junit.runner.notification.RunListener;

/** Reports the processes and solver reader threads ("stdout-gobbler", "stderr-gobbler") that a test class
 *  leaves behind (#257), then ends the processes. Checked when the next class starts and when the run ends,
 *  not after each test, since a class may keep one solver across its tests. Report only: the run's result
 *  is unchanged. Each leftover is logged once, as a line "LEAK <class>: ...", a process tree by its root
 *  process, and the run ends with a one-line summary. Only the JVM's descendants are seen: a process
 *  orphaned by the end of its parent (a wrapper script) is not. Processes and threads alive when the
 *  listener is created are ignored. */
public class LeakCheckListener extends RunListener {

    private final PrintWriter log;
    private final PrintWriter summary;
    private final long graceMillis;
    private final Set<Long> ignoredPids;
    private final Set<Long> ignoredThreads;
    private /*@Nullable*/ String currentClass;
    private int classes;
    private int processes;
    private int threads;

    /** @param graceMillis how long leftovers may take to end on their own before they are reported */
    public LeakCheckListener(PrintWriter log, PrintWriter summary, long graceMillis) {
        this.log = log;
        this.summary = summary;
        this.graceMillis = graceMillis;
        this.ignoredPids = liveProcesses().stream().map(ProcessHandle::pid).collect(Collectors.toCollection(HashSet::new));
        this.ignoredThreads = readerThreads().stream().map(Thread::threadId).collect(Collectors.toCollection(HashSet::new));
    }

    @Override
    public void testStarted(Description description) {
        String c = description.getClassName();
        if (currentClass != null && !c.equals(currentClass)) check(currentClass);
        if (!c.equals(currentClass)) classes++;
        currentClass = c;
    }

    @Override
    public void testRunFinished(Result result) {
        if (currentClass != null) check(currentClass);
        currentClass = null;
        if (processes == 0 && threads == 0) {
            summary.println("Leak check: nothing left over by " + classes + " test class(es)");
        } else {
            summary.println("Leak check: " + processes + " process(es) and " + threads
                    + " reader thread(s) left over (LEAK lines in the JUnit log)");
        }
    }

    private void check(String className) {
        long deadline = System.currentTimeMillis() + graceMillis;
        List<ProcessHandle> ps = liveProcesses();
        List<Thread> ts = readerThreads();
        while ((!ps.isEmpty() || !ts.isEmpty()) && System.currentTimeMillis() < deadline) {
            try {
                Thread.sleep(50);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                break;
            }
            ps = liveProcesses();
            ts = readerThreads();
        }
        // a leftover process and those it started (a wrapper script and its solver) are one leak, named by its root
        Set<Long> leftover = ps.stream().map(ProcessHandle::pid).collect(Collectors.toSet());
        List<ProcessHandle> trees = ps.stream()
                .filter(p -> p.parent().map(q -> !leftover.contains(q.pid())).orElse(true))
                .collect(Collectors.toList());
        for (ProcessHandle p : ps) ignoredPids.add(p.pid());
        for (ProcessHandle p : trees) {
            log.println("LEAK " + className + ": process " + p.pid() + " "
                    + p.info().commandLine().or(() -> p.info().command()).orElse("(command unknown)"));
            processes++;
        }
        for (Thread t : ts) {
            log.println("LEAK " + className + ": thread " + t.getName());
            ignoredThreads.add(t.threadId());
            threads++;
        }
        // ended after reporting, so a leak is not blamed again on later classes; reader threads end with their process
        for (ProcessHandle p : ps) p.destroyForcibly();  // every leftover, so a whole tree ends
    }

    private List<ProcessHandle> liveProcesses() {
        Set<Long> ignored = ignoredPids == null ? Set.of() : ignoredPids;
        return ProcessHandle.current().descendants()
                .filter(p -> p.isAlive() && !ignored.contains(p.pid()))
                .collect(Collectors.toList());
    }

    private List<Thread> readerThreads() {
        Set<Long> ignored = ignoredThreads == null ? new HashSet<>() : ignoredThreads;
        List<Thread> result = new ArrayList<>();
        for (Thread t : Thread.getAllStackTraces().keySet()) {
            String n = t.getName();
            if (t.isAlive() && (n.equals("stdout-gobbler") || n.equals("stderr-gobbler")) && !ignored.contains(t.threadId())) {
                result.add(t);
            }
        }
        return result;
    }
}
