package org.smtlib.lsp;

import org.eclipse.lsp4j.launch.LSPLauncher;
import org.eclipse.lsp4j.services.LanguageClient;
import org.smtlib.Version;

import java.io.PrintStream;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.ExecutionException;

/**
 * Entry point of the language server: {@code smtlib-lsp [--stdio] [--help] [--version] [jSMTLIB options]}.
 *
 * The jSMTLIB options are the first layer of the configuration; an unacceptable one ends the server with
 * status 1. The real stdout is kept for the protocol and System.out is redirected to stderr, so that no
 * library output can corrupt the protocol stream.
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
            + "  (java -jar jSMTLIB.jar --help lists them); file arguments, --text, --out and --diag are not accepted.";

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
        System.setOut(System.err);

        var server   = new SMTLanguageServer(configuration);
        var launcher = LSPLauncher.createServerLauncher(server, System.in, lspOut, false, null);
        LanguageClient client = launcher.getRemoteProxy();
        server.connect(client);

        launcher.startListening().get();
    }
}
