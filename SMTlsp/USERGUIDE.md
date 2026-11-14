# jSMTLIB language server: user guide

The jSMTLIB language server, `smtlib-lsp`, brings jSMTLIB's checking of SMT-LIB 2 scripts into any editor
that speaks the Language Server Protocol (LSP), such as VS Code, Eclipse, IntelliJ IDEA, Neovim and Emacs. As
you type, it reports syntax errors, ill-sorted terms and other violations of the SMT-LIB standard. On request
it runs an SMT solver on the script and shows the solver's answers.

This guide describes the server as planned in [PLAN.md](PLAN.md). The [method table](#supported-lsp-methods)
shows which parts already exist.

## Requirements and building

- Java 21 or later.
- The jSMTLIB jar, built in `SMT/` with `make build`.
- The server jar, built in `SMTlsp/` with `make`. The first build downloads LSP4J and Gson from Maven Central
  into `SMTlsp/libs/` and checks each jar's SHA-256. Later builds work offline.
- For solver runs: the solver executables, found as the jSMTLIB command-line tool finds them
  (`jsmtlib.properties`, `SMT_SOLVER_DIR`, or `--exec`).

## Starting the server

Editors start the server themselves; you give the editor this command:

```
SMTlsp/smtlib-lsp [--stdio] [jSMTLIB options]
```

The server talks to the editor over its standard input and output. `--stdio` names that transport and is
accepted because many clients pass it; it is the only transport. Every other argument is a jSMTLIB
command-line option and becomes part of the server's configuration (next section). The server's own
options:

| Option | Effect |
| --- | --- |
| `--stdio` | Use standard input and output (the default and only transport). |
| `--help` | Print usage and exit. |
| `--version` | Print the server's and jSMTLIB's versions and exit. |

The server writes its log to stderr. The `smtlib-lsp` script sends stderr to the file named by
`SMTLIB_LSP_LOG` (default `/tmp/smtlib-lsp-debug.log`).

## Configuration

The server is configured with jSMTLIB's command-line options, written exactly as for the command-line tool
(`java -jar jSMTLIB.jar --help` lists them). Options come from three places, applied in this order:

1. the arguments on the server's command line;
2. the `args` member of the `initializationOptions` that the client sends when it starts the server;
3. the editor setting `jsmtlib.args`, an array of strings, which you can change while the server runs.

The three lists are joined in that order and read as one command line. A later occurrence of an option wins,
except that `--set-option` options accumulate. For example, with `--solver z3-4.16.0` on the command line and
`["--solver", "cvc5-1.3.2", "-t", "5"]` in the setting, runs use cvc5 with a 5-second timeout.

If a list has an error, the server reports it (as a message in the editor) and keeps its previous
configuration. An error on the server's own command line stops the server, with the message in its log.

### How each option applies

| Option | In the server |
| --- | --- |
| `--solver`, `-s` | The solver for runs. Checking as you type always uses the `test` solver. |
| `--exec`, `-e` | The solver executable for runs. |
| `--logics`, `-L` | The directory of logic and theory definitions; applies to checking and runs. |
| `--relax`, `-r` | Accept jSMTLIB's extensions to strict SMT-LIB; applies to checking and runs. |
| `--set-option` | Applies to checking and runs, at start and after each `(reset)`, as on the command line. |
| `--timeout`, `-t`; `--timeout-total`, `-T` | Limits for runs. |
| `--seed` | Passed to the solver for runs. |
| `--pipeline`, `--no-pipeline` | How runs send commands to the solver. |
| `--nosuccess`, `-q` | Omits `success` responses from a run's transcript. |
| `--echo`, `--verbose`, `-v` | Add the echoed commands or diagnostic detail to a run's transcript. |
| `--print` | Runs print each command instead of using a solver, as on the command line. |
| `--abort` | Stops a run at its first error. Checking as you type ignores it and reports every error. |
| `--testing`, `--noshow` | Accepted; they make no difference in the server. |
| file arguments, `--text` | Rejected: the document being edited is the input. |
| `--out`, `--diag` | Rejected: the server captures all output for the editor. |
| `--help`, `--version` | The server's own options (see above), not configuration. |

## Checking as you type

Each time you open or change an `.smt2` document, the server checks it (about 300 ms after you stop typing)
as `jsmtlib --solver test` would, under your configuration. The `test` solver starts no process and
answers no queries; it checks that each command is well-formed and well-sorted in the logic you set. Errors
appear as diagnostics with source `smtlib`. jSMTLIB's warnings appear as warnings.

## Running a solver

Run the configured solver on the document with the custom command `jsmtlib.runSolver`. In most editors you
reach it through the **Run** code lens shown above each `check-sat`. The run uses the editor's current text,
saved or not, and behaves as `jsmtlib --text <document> <options>`.

After a run:

- each `check-sat` lens shows that query's answer;
- the run's full transcript appears in the editor's log for the language server (in VS Code, the server's
  Output panel), and a one-line summary appears as a message;
- errors the solver reported appear as diagnostics with source `jsmtlib:<solver>`, until you next edit the
  document.

A run can be stopped with the editor's cancel action (where it offers one, such as on the progress
notification) or with `jsmtlib.cancelRun`. Starting a new run on a document stops the one in progress.

### Custom commands

| Command | Arguments | Result |
| --- | --- | --- |
| `jsmtlib.runSolver` | `{ "uri": <document URI>, "args": [<extra jSMTLIB options>] }`; `args` is optional and applies to this run only | `{ "solver": "<name>", "exitCode": n, "status": "sat" \| "unsat" \| "unknown" \| null, "cancelled": false, "transcript": [{ "line": n, "kind": "response" \| "error" \| "output" \| "diagnostic", "text": "..." }] }` |
| `jsmtlib.cancelRun` | `{ "uri": <document URI> }` | `true` if a run was stopped |

`exitCode` has the command-line tool's meaning: 0 if every command succeeded, 1 if any command reported an
error or the solver could not be started, 2 if processing failed outright. `status` is the answer of the last
`check-sat`, or null if none was executed. In the transcript, `line` is the 0-based line of the command an
entry belongs to, or -1 (for example for `--verbose` output); `response` entries are the solver's answers,
`diagnostic` entries the diagnostic channel's lines. A run that was cancelled with `jsmtlib.cancelRun` still
answers, with `cancelled` true; one cancelled with `$/cancelRequest` answers with the protocol's error.

A run's diagnostics and lens answers belong to the text that was run: they are discarded when the document
changes, and a run whose document changed while it ran shows only its summary and transcript.

## Editor setup

| Editor | How |
| --- | --- |
| VS Code | A jSMTLIB extension is planned. Until then, a generic LSP client extension can launch `smtlib-lsp` for the `smt2` language. |
| Eclipse | A plug-in on LSP4E is planned. LSP4E's generic support can launch the server meanwhile. |
| IntelliJ IDEA and other JetBrains IDEs | With the LSP4IJ plug-in: *Languages & Frameworks > Language Servers > New Language Server*, command `smtlib-lsp`, file name pattern `*.smt2`. |
| Neovim (0.11 or later) | `vim.lsp.config('smtlib', { cmd = { 'smtlib-lsp' }, filetypes = { 'smt2' } })` and `vim.lsp.enable('smtlib')`. |
| Emacs (eglot) | `(add-to-list 'eglot-server-programs '(smtlib-mode "smtlib-lsp"))`. |

To pass options, add them to the command, or set `jsmtlib.args` where the client lets you send settings.

## Supported LSP methods

Status: **Yes** is implemented; **Partial** is implemented with the limitation given; **P1** to **P3** is
planned for that phase of [PLAN.md](PLAN.md); **No** is not planned. LSP 3.17 is the reference.

### Lifecycle and general messages

| Method | Status | Notes |
| --- | --- | --- |
| `initialize` | Yes | Reads `initializationOptions.args`. |
| `initialized` | Yes | |
| `shutdown` | Yes | Stops any solver runs. |
| `exit` | Yes | Exit status 0 after `shutdown`, 1 otherwise, as the protocol requires. |
| `$/cancelRequest` | Yes | Stops a solver run; the request answers with error -32800 (RequestCancelled). Other requests finish too quickly to need it. |
| `$/progress` (server to client) | P1 | Work-done progress for solver runs. |
| `$/setTrace`, `$/logTrace` | No | The server's log goes to stderr. |
| `client/registerCapability`, `client/unregisterCapability` | P1 | Used to watch `jsmtlib.args` where the client supports it. |
| `telemetry/event` | No | |

### Document synchronization

| Method | Status | Notes |
| --- | --- | --- |
| `textDocument/didOpen` | Yes | |
| `textDocument/didChange` | Yes | Full-document sync: the client sends the whole text on each change. |
| `textDocument/willSave` | No | Nothing to do before a save. |
| `textDocument/willSaveWaitUntil` | No | |
| `textDocument/didSave` | Yes | |
| `textDocument/didClose` | Yes | Clears the document's diagnostics. |
| `notebookDocument/*` | No | |

### Language features

| Method | Status | Notes |
| --- | --- | --- |
| `textDocument/publishDiagnostics` (server to client) | Partial | Syntax, validation and sort errors, warnings, and the errors of the last solver run. Warnings have no position of their own in jSMTLIB; each is placed on the command being executed, or on the first line. Warnings from a logic's restrictions (e.g. QF_RDL decimals under `--relax`) are missing: see Limitations. |
| `textDocument/diagnostic`, `workspace/diagnostic` (pull) | P3 | Diagnostics are pushed. |
| `workspace/diagnostic/refresh` | No | |
| `textDocument/hover` | Partial | Shows the enclosing command, printed. P2: on a symbol, its declaration and sort; on a term, its sort. |
| `textDocument/documentSymbol` | Partial | Declarations, definitions and `set-logic`, as a flat list. P2: nested by `push` level. |
| `textDocument/codeLens` | Yes | **Run** above each `check-sat` and `check-sat-assuming`; after a run, also that command's answer. |
| `codeLens/resolve` | No | Lenses are complete when sent. |
| `workspace/codeLens/refresh` (server to client) | Yes | Sent after a run, to clients that support it, so the lenses show the answers. |
| `textDocument/definition` | P2 | Goes to the declaration or binder of a symbol. |
| `textDocument/declaration` | P2 | Same as definition: SMT-LIB does not separate the two. |
| `textDocument/typeDefinition` | P2 | Goes to the declaration of a term's sort, where it is user-declared. |
| `textDocument/implementation` | No | No such concept in SMT-LIB. |
| `textDocument/references` | P2 | Within the document; scope-aware. |
| `textDocument/documentHighlight` | P2 | Occurrences of the symbol under the cursor in its scope. |
| `textDocument/prepareRename`, `textDocument/rename` | P2 | User-declared symbols and binders only; theory symbols cannot be renamed. |
| `textDocument/foldingRange` | P2 | Multi-line commands and `push`/`pop` blocks. |
| `textDocument/selectionRange` | P2 | Expands through enclosing s-expressions. |
| `textDocument/completion` | P3 | Commands, logics, keywords, theory symbols of the logic, user symbols in scope. |
| `completionItem/resolve` | P3 | Documentation for theory symbols. |
| `textDocument/signatureHelp` | P3 | Argument sorts of the function being applied. |
| `textDocument/semanticTokens/full`, `/range` | P3 | Theory and user symbols, keywords, literals. |
| `textDocument/semanticTokens/full/delta` | No | Documents are small enough to send in full. |
| `workspace/semanticTokens/refresh` | No | |
| `textDocument/codeAction`, `codeAction/resolve` | No | No automatic fixes are planned yet. |
| `textDocument/formatting`, `rangeFormatting`, `onTypeFormatting` | No | jSMTLIB's printer drops comments, so it cannot format a document safely. |
| `textDocument/inlayHint`, `inlayHint/resolve` | No | |
| `workspace/inlayHint/refresh` | No | |
| `textDocument/inlineValue`, `workspace/inlineValue/refresh` | No | Debugger feature. |
| `textDocument/documentLink`, `documentLink/resolve` | No | SMT-LIB has no includes or links. |
| `textDocument/documentColor`, `colorPresentation` | No | |
| `textDocument/linkedEditingRange` | No | |
| `textDocument/moniker` | No | |
| `textDocument/prepareCallHierarchy`, `callHierarchy/incomingCalls`, `callHierarchy/outgoingCalls` | No | |
| `textDocument/prepareTypeHierarchy`, `typeHierarchy/supertypes`, `typeHierarchy/subtypes` | No | |

### Workspace and window

| Method | Status | Notes |
| --- | --- | --- |
| `workspace/symbol` | Partial | Searches the open documents only: SMT-LIB files do not refer to one another. |
| `workspaceSymbol/resolve` | No | |
| `workspace/executeCommand` | Yes | The custom commands above. |
| `workspace/didChangeConfiguration` | Yes | Reads `jsmtlib.args` (in a `jsmtlib` section, or at the top level), then rechecks the open documents. Settings without `args` are ignored. |
| `workspace/configuration` (server to client) | P1 | Pulls `jsmtlib.args` from clients that support it. |
| `workspace/didChangeWatchedFiles` | Partial | Rechecks an open `.smt2` or `.smt` document whose file changed on disk. |
| `workspace/workspaceFolders`, `didChangeWorkspaceFolders` | No | The server works per document. |
| `workspace/willCreateFiles`, `didCreateFiles`, `willRenameFiles`, `didRenameFiles`, `willDeleteFiles`, `didDeleteFiles` | No | |
| `workspace/applyEdit` (server to client) | No | Rename returns its edits directly. |
| `window/showMessage` (server to client) | Yes | Configuration errors; the summary of a solver run. |
| `window/logMessage` (server to client) | Yes | The transcript of a solver run. |
| `window/showMessageRequest`, `window/showDocument` | No | |
| `window/workDoneProgress/create`, `window/workDoneProgress/cancel` | P1 | Progress and cancellation of solver runs. |

## Limitations

- Positions are UTF-16 code units, the protocol's default and the only encoding the server offers. jSMTLIB
  counts characters the same way, so columns agree with its command-line messages.
- The server knows only the documents the editor has open; SMT-LIB has no include mechanism.
- Checking as you type uses the `test` solver, which checks sorts but decides nothing. Satisfiability comes
  only from solver runs.
- A solver run starts a new solver process each time and runs the whole document.
- `(set-option :regular-output-channel ...)` and `:diagnostic-output-channel` are ignored while checking as
  you type, so that checking never writes files. A solver run honors them: output sent to a file is then
  missing from the transcript.
- Warnings that a logic's restrictions produce (for example a decimal in QF_RDL under `--relax`) do not
  reach the server, because of a defect in jSMTLIB: such messages are logged through a copy of the
  configuration whose log does not reach the listeners that embedders such as this server use.
