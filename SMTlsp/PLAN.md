# jSMTLIB language server: plan (#93)

Status: draft for review, 2026-11-14. Branch `feat/93-lsp-server`.

## Starting point

`SMTlsp/` already holds a prototype server (LSP4J 1.0.0, about 680 lines): full-text sync, diagnostics from
parsing only, document and workspace symbols, and a hover that prints the whole enclosing command.
`SMTTests/lsp/` holds a separate JUnit suite of 35 tests, run by CI (`make -C SMTTests/lsp`). Those tests
create the server in the test's own JVM and connect it through piped streams. That exercises JSON-RPC framing
but not the launcher, the command line or the process's stdout hygiene.

The plan keeps the prototype's structure and LSP4J, and changes three things at its core:

- the server is configured by jSMTLIB's own command-line options;
- diagnostics come from jSMTLIB's real command pipeline (`SMT.exec` with the type-checking `test` solver),
  not from a separate parse loop, so the editor reports exactly what `jsmtlib --solver test` reports;
- the tests talk to a separately launched server process over its stdin and stdout.

## Design

### Configuration = jSMTLIB command-line arguments

The configuration is a list of arguments in jSMTLIB command-line syntax, parsed by
`SMT.processCommandLine`. Every present and future option therefore works in the server with no LSP-side code,
and a user can paste the arguments they already use. Three layers are concatenated, in this order (a later
occurrence of an option wins, as on a command line; `--set-option` accumulates):

1. the arguments on the server's own command line (`smtlib-lsp [--stdio] <jSMTLIB options>`);
2. `initializationOptions.args` in the `initialize` request;
3. the client setting `jsmtlib.args` (pushed by `workspace/didChangeConfiguration`, or pulled with
   `workspace/configuration` when the client supports it).

A layer that fails to parse is rejected as a whole: the server reports the error with `window/showMessage`
and keeps the previous configuration. A bad layer 1 makes the server exit with status 1 and the message on
stderr, as the command-line tool does.

Options that make no sense inside a server are rejected with an explanation: file arguments, `--text`
(the document is the text), `--out` and `--diag` (output is captured for the client), and `--help` and
`--version` (handled by the launcher itself). The guide's option table gives the server's treatment of each
option.

### Diagnostics

On open and on each change (debounced 300 ms, as now), the server runs the document through `SMT.exec` with
the effective configuration but with the solver forced to `test`. Output channels go to an in-memory
capture, never to stdout. Errors (`Log.logError` with an `IPos`) become Error diagnostics. `WARNING:` lines on
the diagnostic channel become Warning diagnostics; jSMTLIB's warnings carry no position, so the server places
one on the command being executed when it was issued, or on the document's first line otherwise (see
decision 7). `--abort` is ignored for diagnostics, so every error is reported.

### Running a solver: the custom command

`workspace/executeCommand` with `jsmtlib.runSolver` runs the document (the editor's current text, saved or
not) with the configured solver, exactly as `jsmtlib --text <document> <options>` would. Arguments:
`{ "uri": ..., "args": [...] }`, where the optional `args` are extra jSMTLIB options appended for this run
only (for example `["--solver", "z3-4.16.0", "-t", "10"]`).

- **Result**: the response carries the exit code, the last check-sat status, and the transcript (each
  response with the line of the command that produced it).
- **Generic clients**: a client without jSMTLIB-specific code still sees the outcome. The transcript goes to
  `window/logMessage`, a one-line summary to `window/showMessage`, and errors the solver reports become
  diagnostics with source `jsmtlib:<solver>` until the next edit of that document.
- **Progress and cancellation**: the run reports work-done progress. `$/cancelRequest`, or the command
  `jsmtlib.cancelRun`, stops the solver process. One run per document at a time; a new run cancels the old.
- **Code lens**: a "Run <solver>" lens above each `check-sat` invokes the command (in generic clients that
  is the only way to reach it). After a run, each lens shows that check-sat's answer (`sat`, `unsat`,
  `unknown`, or an error).

### Language features beyond diagnostics

These need a symbol resolver over the AST that follows SMT-LIB scoping: `push`/`pop`,
`:global-declarations`, `reset` and `reset-assertions`, binders (`let`, `forall`, `exists`, `match`, function
parameters) and sort parameters (`par`). Built once, it serves definition, declaration, references, document
highlight, rename and hover-on-symbol. Completion and signature help add the theory symbols of the logic in
force (from `SymbolTable` after `set-logic`).

### Tests: over the wire, a separate suite

The suite stays in `SMTTests/lsp/`, with its own Makefile, outside `runjunits`. `ProtocolTestBase` launches
the server as a separate process (`java -cp ... org.smtlib.lsp.ServerLauncher <args>`, the command the
`smtlib-lsp` script runs) and `RawLspClient` speaks raw Content-Length-framed JSON over the process's
stdin and stdout. This adds what the piped setup cannot test: launch arguments, exit status after
`shutdown`/`exit`, and that nothing but protocol traffic reaches stdout. Solver-run tests use the `test`
solver; tests with a real solver run when that solver is present and are skipped otherwise.

## Phases

Items are numbered continuously across phases.

**Phase 0: foundation (started on this branch)**
- **1.** Over-the-wire harness: launch the server process; convert the 35 existing tests; add tests for
  launch arguments, stdout hygiene and exit status.
- **2.** Launcher: accept `--stdio` (the only transport), its own `--help`/`--version` (which print the
  jSMTLIB version too), and pass every other argument to the configuration.
- **3.** Configuration layers, validation, the rejected options.
- **4.** Diagnostics from `SMT.exec` with the `test` solver: syntax, validation and sort errors, warnings.

**Phase 1: running solvers**
- **5.** `jsmtlib.runSolver`: result, transcript, solver diagnostics, progress.
- **6.** Cancellation (`$/cancelRequest`, `jsmtlib.cancelRun`), one run per document.
- **7.** Code lens on `check-sat`, with results after a run.
- **8.** User guide brought up to date with what was built.

**Phase 2: navigation**
- **9.** Scope-aware symbol resolver.
- **10.** Definition, declaration, references, document highlight.
- **11.** Rename and prepareRename (user-declared symbols only).
- **12.** Hover on a symbol: its declaration and sort; on a term: its sort.
- **13.** Folding ranges (multi-line commands, `push`/`pop` blocks) and selection ranges (s-expression nesting).
- **14.** Hierarchical document symbols (declarations nested under their `push` level).

**Phase 3: editing aids**
- **15.** Completion: command names, logic names, option and info keywords, theory symbols of the logic,
  user symbols in scope.
- **16.** Signature help for function applications.
- **17.** Semantic tokens (theory versus user symbols, keywords, literals).
- **18.** Pull diagnostics (`textDocument/diagnostic`) for clients that prefer them.

**Phase 4: clients and packaging**
- **19.** Shared TextMate grammar for SMT-LIB 2.7.
- **20.** VS Code extension (launch, `jsmtlib.args` setting, run command, output channel).
- **21.** Eclipse plug-in on LSP4E and TM4E (possibly replacing `SMTPlugin`'s own editor).
- **22.** IntelliJ: an LSP4IJ configuration template first, a plug-in later if warranted.
- **23.** Distribution: a single runnable jar for the clients to bundle.

## Decisions for review

- **1.** Configuration only as an argument list (recommended), or also structured settings (`solver`,
  `timeout`, ...)? The list covers every option by construction; structured keys read better in a settings UI
  and could be added in the VS Code extension alone.
- **2.** Reject the options listed above, or ignore them with a warning? Recommended: reject, so that a
  configuration never silently means something other than what it says.
- **3.** After a solver run, clear its diagnostics on the next edit (recommended), or keep them until the next
  run?
- **4.** Formatting is not planned: the printer drops comments. A comment-preserving formatter is a project of
  its own.
- **5.** Test style: JUnit over the wire now. Golden transcript files (requests in, pretty-printed JSON out),
  in the spirit of `.tst` files, could follow if you prefer them for feature tests.
- **6.** Distribution jar: bundling LSP4J (EPL-2.0) and Gson (Apache-2.0) with the Apache-2.0 jSMTLIB jar
  is permitted, but the jar then carries two licenses. Alternatively ship the jars side by side.
- **7.** Positioned warnings: jSMTLIB's warnings are plain diagnostic-channel lines. A core change
  (`Log.logWarning(String, IPos)`) would let the server place each warning precisely; the server's
  approximation works without it. Worth an issue?
- **8.** Where should the client extensions live: in this repository (`SMTlsp/clients/...`) or in their own
  repositories? The VS Code Marketplace and JetBrains Marketplace each prefer one repository per extension.
- **9.** `SMTPlugin` (the old Eclipse plug-in): keep, or retire once the LSP4E client exists?
