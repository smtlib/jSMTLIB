# jSMTLIB language server: user guide

The jSMTLIB language server, `smtlib-lsp`, brings jSMTLIB's checking of SMT-LIB 2 scripts into any editor
that speaks the Language Server Protocol (LSP), such as VS Code, Eclipse, IntelliJ IDEA, Neovim and Emacs. As
you type, it reports syntax errors, ill-sorted terms and other violations of the SMT-LIB standard. On request
it runs an SMT solver on the script and shows the solver's answers.

## Requirements

- Java 21 or later.
- The server jar, `smtlib-lsp.jar`. It is self-contained: it includes jSMTLIB and the libraries the server
  uses (LSP4J and Gson), whose licenses are in the jar under `META-INF/licenses/`.
- For solver runs: the solver executables, found as the jSMTLIB command-line tool finds them
  (`jsmtlib.properties`, `SMT_SOLVER_DIR`, or `--exec`).

To build the jar from source, run `make build` in `SMT/`, then `make` in `SMTlsp/`; the jar is
`SMTlsp/build/smtlib-lsp.jar`. The first build downloads LSP4J and Gson from Maven Central and checks each
jar's SHA-256; later builds work offline.

## Starting the server

Editors start the server themselves; you give the editor this command:

```
java -jar smtlib-lsp.jar [--stdio] [jSMTLIB options]
```

(In a source checkout, `SMTlsp/smtlib-lsp [--stdio] [jSMTLIB options]` runs the same.)

The server talks to the editor over its standard input and output. `--stdio` names that transport and is
accepted because many clients pass it; it is the only transport. Every other argument is a jSMTLIB
command-line option and becomes part of the server's configuration (next section). The server's own
options:

| Option | Effect |
| --- | --- |
| `--stdio` | Use standard input and output (the default and only transport). |
| `--help` | Print usage and exit. |
| `--version` | Print the server's and jSMTLIB's versions and exit. |

The server writes its log to `/tmp/smtlib-lsp-<pid>.log`, where `<pid>` is the server's process ID (on
Windows, the file is in the temporary directory), and says on stderr where the log is. Each server process
thus has its own log. The environment variable `SMTLIB_LSP_LOG` names a different file, or `stderr` to keep
the log on standard error.

## Configuration

The server is configured with jSMTLIB's command-line options, written exactly as for the command-line tool
(`java -jar jSMTLIB.jar --help` lists them). Options come from three places, applied in this order:

1. the arguments on the server's command line;
2. the `args` member of the `initializationOptions` that the client sends when it starts the server;
3. the editor setting `jsmtlib.args`, an array of strings, which you can change while the server runs.
   (The `jsmtlib` section's other setting, `maxSessions`, is described under Interactive queries.)
   Editors that support it are asked for the setting when the server starts and whenever settings change;
   others send it when it changes.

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
| `--typecheck`, `--no-typecheck` | Whether runs with a real solver check each command as the test solver does, sending only the commands that pass. |
| `--nosuccess`, `-q` | Omits `success` responses from a run's transcript. |
| `--echo`, `--verbose`, `-v` | Add the echoed commands or diagnostic detail to a run's transcript. |
| `--print` | Runs print each command instead of using a solver, as on the command line: canonically (`pretty`), exactly as in the source (`all`), or laid out with or without comments (`comments`, `notrivia`, with optional `width=N`, `indent=N`). |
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

While a run proceeds, editors that show progress display how many of the document's `check-sat` commands
have been answered, with a button that stops the run. Solvers report no progress of their own, so a single
long query shows only that it is running. A run can also be stopped by cancelling the request (where the
editor offers that) or with `jsmtlib.cancelRun`. Starting a new run on a document stops the one in progress.

### Running many documents

`jsmtlib.runSolverBatch` runs the solver on many documents: those it lists, or every file in a folder (and
its subfolders) whose name matches a pattern, `*.smt2` by default. Open documents are run from the
editor's text, others from disk; several run at a time, each with its own solver process. Progress shows how
many documents have finished, and cancelling stops them all. Each document's solver errors appear as its
diagnostics (editors list those of unopened files in their problems view); the summary appears as a
message and one line per document in the log.

### Custom commands

| Command | Arguments | Result |
| --- | --- | --- |
| `jsmtlib.runSolver` | `{ "uri": <document URI>, "args": [<extra jSMTLIB options>], "through": <line> }`; `args` is optional and applies to this run only; `through`, optional, is the 0-based line of a `check-sat` to run the document through | `{ "solver": "<name>", "exitCode": n, "status": "sat" \| "unsat" \| "unknown" \| null, "cancelled": false, "transcript": [{ "line": n, "kind": "response" \| "error" \| "output" \| "diagnostic", "text": "..." }] }` |
| `jsmtlib.cancelRun` | `{ "uri": <document URI> }` | `true` if a run was stopped |
| `jsmtlib.query` | `{ "uri": <document URI>, "command": "<SMT-LIB commands>" }` | as for `jsmtlib.runSolver`, for the commands sent; an error if the document has no session |
| `jsmtlib.describeOptions` | none | `[{ "name", "shortName", "kind", "repeatable", "argument", "description", "value" }]`: each option the server accepts, with its value in the effective configuration. `name` and `shortName` are written as on the command line (`--timeout`, `-t`), and `argument` as in the
usage text (`<seconds>`); `kind` is `flag`, `integer`, `number`, `string`, `path`, `solver`, `smtlib_option` or `channel`; members that are null (no short name, an unset value) are omitted. An editor can build a settings page from this and write the page back as `jsmtlib.args`. |
| `jsmtlib.runSolverBatch` | `{ "uris": [<URIs>] }`, or `{ "folder": <URI>, "pattern": "<glob>" }` (default `*.smt2`); optionally `"args": [<extra jSMTLIB options>]` and `"parallel": n` (default half the processors) | `{ "documents": n, "cancelled": false, "results": [{ "uri", "solver", "exitCode", "status", "cancelled", "milliseconds" }, or { "uri", "error" }] }` |

In the results of all these commands, a member whose value is null is omitted.

`exitCode` has the command-line tool's meaning: 0 if every command succeeded, 1 if any command reported an
error or the solver could not be started, 2 if processing failed outright. `status` is the answer of the last
`check-sat`, or null if none was executed. In the transcript, `line` is the 0-based line of the command an
entry belongs to, or -1 (for example for `--verbose` output); `response` entries are the solver's answers,
`diagnostic` entries the diagnostic channel's lines. A run that was cancelled with `jsmtlib.cancelRun` still
answers, with `cancelled` true; one cancelled with `$/cancelRequest` answers with the protocol's error.

A run's diagnostics and lens answers belong to the text that was run: they are discarded when the document
changes, and a run whose document changed while it ran shows only its summary and transcript.

## Several documents

The server keeps each open document separately: its text, its checking diagnostics, its run in progress and
the results of its last run. Runs of different documents are independent and may proceed at the same time,
each with its own solver process.

## Interactive queries

After a run, the server keeps that document's solver process open, as the document's session, until the
next run of the document, until the document is closed, or until the server shuts down. (A script that
ends with `exit` leaves no session; batch runs keep none.) Further queries go to the session without
running the document again:

- after a `sat` answer, hovering over a constant, or over a term (anywhere in it but an argument that is
  a name), shows its value in the model (`get-value`), and a **Show model** lens on the `check-sat` shows the whole model (`get-model`);
- after an `unsat` answer, a **Show unsat core** lens on the `check-sat` shows the unsat core
  (`get-unsat-core`);
- the custom command `jsmtlib.query` sends any SMT-LIB commands to the session; they are processed and
  reported as script commands are, and the response appears as a message and in the log;
- after `sat`, declared constants show their values beside their declarations (inlay hints), and editor
  tools get the model, values of any terms, and further models from the commands under Exploring results;
- after `unsat`, editor tools get the core with the positions of its assertions, and a script reduced to
  the core, from the same commands.

The session is in the state at the end of the run, so values and cores concern the last `check-sat`
executed, and the server offers them only while nothing after that `check-sat` has changed the assertions
(an `assert`, `push`, `pop`, declaration, or such a query). To inspect an earlier query, the **Run to here**
lens on a `check-sat` runs the document only through that command, leaving the session at that point.
Values (in hovers and inlay hints) are shown only for closed terms, those with no free names bound by
`let`, a quantifier, `match` or a function definition, whose names are in scope at the end of the run, so
not a name declared in a scope a later `pop` removed. Literals have none.
Edits do not end a session, but its state belongs to the text that was run: values are shown only while
that text is unchanged at the start of the document, and a hover then notes that the value comes from
before the document changed.

Values and cores need the options `:produce-models` and `:produce-unsat-cores`, set before `set-logic`;
the server does not add them, so add them to your configuration, for example
`"jsmtlib.args": ["--set-option", ":produce-models true"]`. (Some solvers, z3 among them, answer
`get-value` without `:produce-models`.)

Each session is a solver process, so the setting `jsmtlib.maxSessions` (default 4) limits how many are
kept: when a run would exceed it, the session used least recently is closed. `0` keeps none. It can be
changed while the server runs.

## Exploring results

These commands serve editor tools that show a document's model or unsat core (the VS Code, Eclipse and
IntelliJ clients use them). Each takes `{ "uri": <document URI> }` plus the members listed, and works on the
document's session (Interactive queries, above). Ranges are LSP ranges in the document's current text, found
by name, or null if the name is not found there; `stale` tells whether the text has changed since the run, other than by additions at its end (which leave the results' ranges valid).
A command that needs a `sat` (or `unsat`) answer fails, with a message, if the session's last answer is
another or no longer applies; one whose query the solver rejects fails with the solver's message.

| Command | Extra arguments | Result |
| --- | --- | --- |
| `jsmtlib.session` | | `{ "solver", "answer", "line", "stale" }`, or null if the document has no session: the last answer (null once a command changed the assertions) and the 0-based line of its `check-sat` |
| `jsmtlib.model` | | after `sat`: `{ "solver", "line", "stale", "entries": [{ "name", "parameters": [{ "name", "sort" }], "sort", "value", "range" }] }`, in declaration order; `range` is that of the declared name |
| `jsmtlib.getValues` | `"terms": [<terms>]` | after `sat`: `{ "values": [{ "term", "value" }` or `{ "term", "error" }] }`, each term asked separately |
| `jsmtlib.nextModel` | | after `sat`: asserts in the session that the model's constants do not all keep their values, checks again, and answers as `jsmtlib.session`; constants with values that cannot be written (such as z3's abstract `@` values) are left out. The text is unchanged. |
| `jsmtlib.unsatCore` | | after `unsat`: `{ "solver", "line", "stale", "kind", "core": [{ "name", "range", "assertion" }], "named": [...] }`. With `kind` `names`, `core` is the named terms of `get-unsat-core`, `range` the named term's and `assertion` its command's, and `named` lists every named term up to the query, so a client can set apart those outside the core. After `check-sat-assuming`, `kind` is `assumptions`: the terms of `get-unsat-assumptions`. |
| `jsmtlib.coreScript` | | after `unsat`: `{ "text" }`, the text that was run, through the query, with each assertion whose names are all outside the core commented out (unnamed assertions are kept) |
| `jsmtlib.listSolvers` | none, no `uri` | `[{ "name", "executable", "available" }]`: the solvers named in `jsmtlib.properties`, the configured one, and the versioned executables in `SMT_SOLVER_DIR` (such as `z3-4.16.0`), with the executable each resolves to and whether it exists |
| `jsmtlib.compareSolvers` | `"solvers": [<names>]`; optional `"args"`, `"parallel"` (default half the processors) | `{ "cancelled", "results": [{ "solver", "exitCode", "status", "cancelled", "answers": [{ "line", "answer" }], "milliseconds", "errors": [<messages>] }` or `{ "solver", "error" }] }`: each solver run on the document's text; the document's results and session are unchanged. Progress and cancellation as for a batch. |

Models need `:produce-models`, cores `:produce-unsat-cores` (or `:produce-unsat-assumptions` for
`check-sat-assuming`), set in the configuration as described under Interactive queries.

## Editor setup

| Editor | How |
| --- | --- |
| VS Code | The jSMTLIB extension (repository `jSMTLIB-vscode`), which bundles the server: settings `jsmtlib.args`, `jsmtlib.maxSessions`, `jsmtlib.java`, `jsmtlib.serverJar`; commands *jSMTLIB: Run Solver on File*, *Stop Solver Run*, *Restart Language Server*. |
| Eclipse | The plug-in in repository `jSMTLIB-eclipse` (LSP4E and TM4E), which bundles the server; install it from its update site. |
| IntelliJ IDEA and other JetBrains IDEs | With the LSP4IJ plug-in, from the template in repository `jSMTLIB-intellij` (*New Language Server > Import from custom template...*), plus its TextMate bundle for coloring; or by hand: command `smtlib-lsp`, file name pattern `*.smt2`. |
| Neovim (0.11 or later) | `vim.lsp.config('smtlib', { cmd = { 'smtlib-lsp' }, filetypes = { 'smt2' } })` and `vim.lsp.enable('smtlib')`. |
| Emacs (eglot) | `(add-to-list 'eglot-server-programs '(smtlib-mode "smtlib-lsp"))`. |

To pass options, add them to the command, or set `jsmtlib.args` where the client lets you send settings.

## Supported LSP methods

Status: **Yes** is implemented; **Partial** is implemented with the limitation given; **Planned** is not yet
implemented; **No** is not planned. LSP 3.17 is the reference.

### Lifecycle and general messages

| Method | Status | Notes |
| --- | --- | --- |
| `initialize` | Yes | Reads `initializationOptions.args`. |
| `initialized` | Yes | |
| `shutdown` | Yes | Stops any solver runs. |
| `exit` | Yes | Exit status 0 after `shutdown`, 1 otherwise, as the protocol requires. |
| `$/cancelRequest` | Yes | Stops a solver run; the request answers with error -32800 (RequestCancelled). Other requests finish too quickly to need it. |
| `$/progress` (server to client) | Yes | Progress of solver runs: queries answered of those in the document, or, for a batch run, documents finished of those requested; cancellable. Solvers report no progress of their own. Uses the request's `workDoneToken` if it has one. |
| `$/setTrace`, `$/logTrace` | No | The server's log goes to stderr. |
| `client/registerCapability` | Yes | Registers for `workspace/didChangeConfiguration` with clients that support dynamic registration. |
| `client/unregisterCapability` | No | No use case for it. |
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
| `textDocument/publishDiagnostics` (server to client) | Yes | Syntax, validation and sort errors, warnings, and the errors of the last solver run. Each is placed on the text it concerns; a warning with no position is placed on the command being executed, or on the first line. |
| `textDocument/diagnostic` (pull) | Yes | For a client that declares pull support, diagnostics are not pushed: each pull returns the checking diagnostics of the latest text (checked at once if need be) and those of the last solver run, always as a full report. |
| `workspace/diagnostic` | No | The server works per document. |
| `workspace/diagnostic/refresh` (server to client) | Yes | Sent to a pulling client that supports it when a document's diagnostics change (a check, a run). |
| `textDocument/hover` | Yes | On a symbol: its sort and where it is declared. Elsewhere in a term: the innermost term there and its sort (a long term is shown by its head). Always: the enclosing command, printed. After a `sat` answer that still applies: the value in the session's model of the constant there, or of the innermost term (from its head or anywhere but an argument name), if it is closed, not a literal, and its names are in scope at the end of the run. |
| `textDocument/documentSymbol` | Yes | Declarations, definitions and `set-logic`, nested under the `push` level they are made at (a level not popped ends with the document). Each datatype lists its constructors, and each constructor its selectors; each datatype of a `declare-datatypes`, and each function of a `define-funs-rec`, is a symbol of its own. |
| `textDocument/codeLens` | Yes | **Run** above each `check-sat` and `check-sat-assuming` (after a run, with that command's answer), **Run to here** above all but the last, and **Show model** or **Show unsat core** above the one whose answer the session still holds. |
| `codeLens/resolve` | No | Lenses are complete when sent. |
| `workspace/codeLens/refresh` (server to client) | Yes | Sent after a run, to clients that support it, so the lenses show the answers. |
| `textDocument/definition` | Yes | Goes to the declaration or binder of a function, constant or sort, as type checking resolved it (scopes, `push`/`pop`, `let`, quantifiers, parameters, `match` patterns, datatype constructors and selectors, sort parameters). For a theory symbol or sort, no location: an information message names the theory instead. Nothing for symbols in commands that failed to check. |
| `textDocument/declaration` | Yes | Same as definition: SMT-LIB does not separate the two. |
| `textDocument/typeDefinition` | Yes | Goes to the declaration of the sort of the symbol or term at the position (declared, defined, a datatype, or a sort parameter), where the document declares it; on a sort name, to that sort. A sort written through an alias goes to the alias. For a theory sort, no location: an information message names the theory instead. |
| `textDocument/implementation` | No | No such concept in SMT-LIB. |
| `textDocument/references` | Yes | Within the document; follows the same resolution as definition. |
| `textDocument/documentHighlight` | Yes | Occurrences of the symbol under the cursor that refer to the same declaration. |
| `textDocument/prepareRename`, `textDocument/rename` | Yes | Symbols declared in the document only; the new name must be an SMT-LIB symbol (simple or `|quoted|`) and not a reserved word. Theory symbols cannot be renamed. |
| `textDocument/foldingRange` | Yes | Multi-line commands, multi-line comment blocks, and `push`/`pop` blocks. |
| `textDocument/selectionRange` | Yes | The token under the cursor, then each enclosing s-expression. |
| `textDocument/completion` | Yes | Triggered by `(` and `:`. Command names after a top-level parenthesis; logic names in `set-logic`; option keywords in `set-option`/`get-option`; info keywords in `get-info`/`set-info`; `:named`/`:pattern` in `!`; where a sort is expected (declarations, parameters, bound variables, selectors, `as`, sort arguments), the sort parameters around the cursor, the document's sorts and the logic's theory sorts; in a term, the variables of enclosing binders and of a `define-fun`, the document's functions, constants, datatype constructors and selectors, and the logic's theory symbols. Only declarations made before the cursor and still in scope there count, as `push`, `pop`, `reset` and `reset-assertions` leave them (with `:global-declarations`, pops keep them). Nothing is offered where a new name is written. Filtered by the prefix typed. |
| `completionItem/resolve` | Yes | For a theory symbol: the lines of the theory file that declare it, as written there (attributes and comments kept), under the theory's name. Other items are returned unchanged. |
| `textDocument/signatureHelp` | Yes | Triggered by a space or `(`. In an application, the head's signatures written `(f S1 S2) R`, with the argument being typed active; for overloaded theory symbols, the first signature with room for it is active. |
| `textDocument/semanticTokens/full` | Yes | Types `keyword` (reserved words), `type` (sort names), `function`, `variable`, `parameter`, `number`, `string`, `comment`, `property` (`:keywords`); modifiers `declaration`, `readonly` (constants), `defaultLibrary` (theory sorts and symbols). A symbol is classified by what type checking linked it to; unlinked symbols (such as logic names) and tokens spanning lines are left to the client's grammar. |
| `textDocument/semanticTokens/range` | No | The whole document is small enough to send. |
| `textDocument/semanticTokens/full/delta` | No | Documents are small enough to send in full. |
| `workspace/semanticTokens/refresh` | No | |
| `textDocument/codeAction` | Yes | *Name this assertion* (`refactor.rewrite`) on an assertion without a name, and *Name all assertions* (`source`): each term becomes `(! t :named aN)`, N the assertion's line, made unique. Unsat cores list only named assertions. |
| `codeAction/resolve` | No | Actions are complete when sent. |
| `textDocument/formatting` | Yes | Pretty-prints the document in width 120, keeping its comments; the client's tab and indent options are not used. No edits for a document with a lexical error. |
| `textDocument/rangeFormatting` | Yes | The range is widened to the whole top-level commands it touches, which are formatted as the document is; a command sharing a line with another is moved onto its own line. |
| `textDocument/onTypeFormatting` | No | |
| `textDocument/inlayHint` | Yes | After a `sat` answer that still applies, each declared constant's value in the model, after its declaration, if that declaration is in scope at the end of the run. |
| `inlayHint/resolve` | No | Hints are complete when sent. |
| `workspace/inlayHint/refresh` (server to client) | Yes | Sent with the code lens refresh, to clients that support it. |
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
| `workspace/didChangeConfiguration` | Yes | With a client that answers `workspace/configuration`, a signal to ask for the setting again; otherwise `jsmtlib.args` is read from it (in a `jsmtlib` section, or at the top level; settings without `args` are ignored). Either way the open documents are rechecked. |
| `workspace/configuration` (server to client) | Yes | Asks for the `jsmtlib` section after startup and on each change notification, from clients that support it. One value for all documents; no per-folder settings yet. |
| `workspace/didChangeWatchedFiles` | Ignored | The server registers no file watchers; an open document's text is the editor's, whose changes come by `didChange`. |
| `workspace/workspaceFolders`, `didChangeWorkspaceFolders` | No | The server works per document. |
| `workspace/willCreateFiles`, `didCreateFiles`, `willRenameFiles`, `didRenameFiles`, `willDeleteFiles`, `didDeleteFiles` | No | |
| `workspace/applyEdit` (server to client) | No | Rename returns its edits directly. |
| `window/showMessage` (server to client) | Yes | Configuration errors; the summary of a solver run. |
| `window/logMessage` (server to client) | Yes | The transcript of a solver run. |
| `window/showMessageRequest`, `window/showDocument` | No | |
| `window/workDoneProgress/create`, `window/workDoneProgress/cancel` | Yes | Progress and cancellation of solver runs and batches. |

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
