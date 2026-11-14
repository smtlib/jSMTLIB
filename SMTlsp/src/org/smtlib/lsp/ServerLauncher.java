package org.smtlib.lsp;

import org.eclipse.lsp4j.launch.LSPLauncher;
import org.eclipse.lsp4j.services.LanguageClient;
import org.smtlib.Version;

import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.ExecutionException;

/**
 * Entry point of the language server: {@code smtlib-lsp [--stdio] [--help] [--version] [jSMTLIB options]}.
 *
 * The jSMTLIB options are the first layer of the configuration; an unacceptable one ends the server with
 * status 1. The real stdout is kept for the protocol and System.out is redirected to the log, so that no
 * library output can corrupt the protocol stream. The log is the file smtlib-lsp-&lt;pid&gt;.log in /tmp
 * (on Windows, the temporary directory), or the file SMTLIB_LSP_LOG names; SMTLIB_LSP_LOG=stderr keeps it
 * on stderr.
 */
public class ServerLauncher {

    private static final String VERSION = "0.1";

    private static final String HELP =
            "Usage: smtlib-lsp [--stdio] [--help] [--version] [jSMTLIB options]\n"
            + "  Starts the SMT-LIB 2 language server, which talks to an LSP client over stdin and stdout.\n"
            + "  --stdio    use stdin and stdout (the default and only transport)\n"
            + "  --help     print this message and exit\n"
            + "  --version  print the server's and jSMTLIB's versions and exit\n"
            + "  Any other argument is a jSMTLIB command-line option, part of the server's configuration\n"
            + "  (java -jar jSMTLIB.jar --help lists them); file arguments, --text, --out and --diag are not accepted.\n"
            + "  The log is /tmp/smtlib-lsp-<pid>.log, or the file named by SMTLIB_LSP_LOG (stderr for standard error).";

    public static void main(String[] args) throws ExecutionException, InterruptedException {
        List<String> jsmtlibArgs = new ArrayList<>();
        for (String arg : args) {
            switch (arg) {
                case "--stdio" -> { }
                case "--version" -> {
                    System.out.println("smtlib-lsp " + VERSION + " (jSMTLIB " + Version.version() + ")");
                    return;
                }
                case "--help" -> {
                    System.out.println(HELP);
                    return;
                }
                default -> jsmtlibArgs.add(arg);
            }
        }

        var configuration = new ServerConfiguration();
        try {
            configuration.setLaunchArgs(jsmtlibArgs);
        } catch (ServerConfiguration.ConfigurationException e) {
            System.err.println("smtlib-lsp: " + e.getMessage());
            System.exit(1);
        }

        PrintStream lspOut = System.out;
        openLog();
        System.setOut(System.err);

        var server   = new SMTLanguageServer(configuration);
        var launcher = LSPLauncher.createServerLauncher(server, System.in, lspOut, false, null);
        LanguageClient client = launcher.getRemoteProxy();
        server.connect(client);

        launcher.startListening().get();
    }

    /** Points System.err at the log file, after saying on stderr where it is */
    private static void openLog() {
        String env = System.getenv("SMTLIB_LSP_LOG");
        if ("stderr".equals(env)) return;
        File log = env != null && !env.isEmpty() ? new File(env)
                : new File(File.separatorChar == '\\' ? System.getProperty("java.io.tmpdir") : "/tmp",
                        "smtlib-lsp-" + ProcessHandle.current().pid() + ".log");
        try {
            PrintStream stream = new PrintStream(new FileOutputStream(log, true), true, StandardCharsets.UTF_8);
            System.err.println("smtlib-lsp: logging to " + log);
            System.setErr(stream);
        } catch (IOException e) {
            System.err.println("smtlib-lsp: cannot open the log " + log + " (" + e.getMessage() + "); logging to stderr");
        }
    }
}
