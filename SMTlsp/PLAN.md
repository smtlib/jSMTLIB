# jSMTLIB language server: plan (#93)

Status: reviewed 2026-11-14 (decisions recorded below); phase 0 and most of phase 1 built. Branch
`feat/93-lsp-server`.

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
and a user can paste the arguments they already use.

Editor GUIs will want to show the options as named items with values on a property page. For that the
server describes the options (custom command `jsmtlib.describeOptions`): each option's names, kind of value
(flag, integer, number, string, path, solver name, repeatable), description, and its value in the current
configuration. A client builds its property page from the description and writes the page back as an
argument list, so the argument list stays the one representation. The descriptions come from jSMTLIB's own
option table (`SMT.OPTIONS`, today private and used only for `--help`), made public with the value kinds
added, so the command line, `--help` and every GUI share one source. Three layers are concatenated, in this order (a later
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

### Interactive sessions

A run ends today with the solver process. Many useful follow-ups need the solver state that the run built:
the unsat core after `unsat`, model values after `sat` (for example on hover over a constant), or any command
the user types. So a run leaves its solver open as the document's session, until the next full run of the
document, the document's close, or shutdown (and the script's own `exit`).

- **Queries**: `jsmtlib.query { uri, command }` sends one SMT-LIB command to the session and returns the
  response (and appends both to the transcript). Built on it: hover on a declared symbol after `sat` shows
  `(get-value (f))`; a command shows `(get-model)`; after `unsat`, a lens on the `check-sat` shows
  `(get-unsat-core)`.
- **Which query**: the session is in the state at the end of the script, so answers concern the last
  check-sat and the assertion stack after it. The server tracks whether anything after the last check-sat
  changed the stack, and offers model values and cores only when they still apply. A "Run to here" lens runs
  the text through a chosen `check-sat`, leaving the session at that query.
- **Edits**: the session survives edits (as you specified), but positions and names in the text may no
  longer match it; hover values are then shown with a note that they belong to the last run.
- **Several documents**: the server already keeps every open document separately (text, diagnostics, run,
  results), and runs of different documents proceed independently. Sessions are per document, so each open
  document with a session holds one solver process. A limit on live sessions, closing the least recently used,
  keeps that bounded.
- **Core change**: `SMT.exec` ends the solver when the input is exhausted. The session needs a way to keep it
  (an option or an overridable end-of-input hook) and to execute further parsed commands on it through the
  same reporting path (`report`), so that queries behave exactly like script commands.

### Language features beyond diagnostics

The type checking that the test solver already does is the source of this information, not a separate
resolver in the server. It already records each expression's sort on the node (`IExpr.setSort`, done by
`TypeChecker`), so hover on a term can show its sort as soon as the server keeps the checked commands. What is
missing is the link from each use of a symbol to its declaration: the declaring command, or the binder
(`let`, `forall`, `exists`, `match`, function parameters, `par` sort parameters). `TypeChecker` resolves every
use against `SymbolTable` and its scopes (`push`/`pop`, `:global-declarations`, `reset`), so it is the place
to record that link on the use (a core change: a declaration reference on symbol nodes, alongside the
sort). With sorts and links on the nodes, definition, declaration, references, document highlight, rename and
hover all read the checked AST.

To have one AST, the checker keeps the commands it parses and checks, and the separate parse that the
server does today for symbols and hover goes away. Commands that fail to parse or check are kept too, with
whatever sorts and links were recorded before the error. Completion and signature help add the theory symbols
of the logic in force (from `SymbolTable` after `set-logic`).

### Tests: over the wire, a separate suite

The suite stays in `SMTTests/lsp/`, with its own Makefile, outside `runjunits`. `ProtocolTestBase` launches
the server as a separate process (`java -cp ... org.smtlib.lsp.ServerLauncher <args>`, the command the
`smtlib-lsp` script runs) and `RawLspClient` speaks raw Content-Length-framed JSON over the process's
stdin and stdout. This adds what the piped setup cannot test: launch arguments, exit status after
`shutdown`/`exit`, and that nothing but protocol traffic reaches stdout.

Most tests are file- and golden-driven: `GoldenTest` runs step scripts (`tests/<area>/<name>.lsp`, with the
documents as `.smt2` files beside them) and compares each transcript with a golden file
(`tests/README.md`). JUnit tests with built-in text and assertions are kept for what a script cannot express:
cancellation, server-to-client requests, and later navigation and popup interactions where a position-by-
position assertion reads better. Solver-run tests use the `test` solver; tests with a real solver run when
that solver is present and are skipped otherwise.

### Formatting

jSMTLIB should keep all the whitespace and comments of its input, so that a parsed script can be printed
in three ways:

- **exactly as input**, character for character;
- **pretty-printed with its comments**;
- **pretty-printed without comments** (what today's printer does, in improved layout).

Today the parser keeps only some comments: comment lines between commands become comment commands
(`C_comment`), and a comment on the same line after a command is kept as that command's trailing text, but a
comment inside a command (between its arguments) is dropped, and whitespace is not kept at all.

The plan: the lexer records every span between tokens (whitespace and comments, "trivia") with its position,
in order, as part of the parse result. Tokens already carry positions on the nodes they become, so tokens and
trivia together cover the input exactly, and no node has to carry text it does not own.

- The exact printer walks the nodes and emits each token's text and the trivia that follows it. For an
  unmodified parse this reproduces the input; a node built or changed through the API, which has no source
  position, is printed by the pretty printer and its neighbors' trivia is kept.
- The pretty printer with comments lays out the nodes by its rules and puts each comment back next to the
  node it preceded or followed (a comment on its own line before the node, a same-line comment after it),
  discarding the original whitespace.
- The pretty printer without comments ignores the trivia.

A round-trip test checks the exact printer on every script in the test suites (input equals output), and
golden files check the two pretty printers. This is core work with its own issue; the language server's
formatting requests (`textDocument/formatting` and `rangeFormatting`) then use the pretty printer with
comments.

## Phases

Items are numbered continuously across phases.

**Phase 0: foundation (done)**
- **1.** Over-the-wire harness: launch the server process; convert the 35 existing tests; add tests for
  launch arguments, stdout hygiene and exit status.
- **2.** Launcher: accept `--stdio` (the only transport), its own `--help`/`--version` (which print the
  jSMTLIB version too), and pass every other argument to the configuration.
- **3.** Configuration layers, validation, the rejected options.
- **4.** Diagnostics from `SMT.exec` with the `test` solver: syntax, validation and sort errors, warnings.

**Phase 1: running solvers and configuration**
- **5.** `jsmtlib.runSolver`: result, transcript, solver diagnostics (done); work-done progress (open).
- **6.** Cancellation (`$/cancelRequest`, `jsmtlib.cancelRun`), one run per document (done).
- **7.** Code lens on `check-sat`, with results after a run (done).
- **8.** User guide brought up to date with what was built (ongoing).
- **9.** Pull `jsmtlib.args` with `workspace/configuration` from clients that support it.
- **10.** `jsmtlib.describeOptions`, from a public jSMTLIB option table with value kinds.
- **11.** Interactive sessions: core hook to keep the solver after a run; `jsmtlib.query`; model values on
  hover, `get-model`, unsat-core lens; "Run to here"; a limit on live sessions.

**Phase 2: navigation**
- **12.** Core: record on each symbol use its declaration or binder during type checking; the checker keeps
  the checked commands, replacing the server's separate parse.
- **13.** Definition, declaration, references, document highlight.
- **14.** Rename and prepareRename (user-declared symbols only).
- **15.** Hover on a symbol: its declaration and sort; on a term: its sort.
- **16.** Folding ranges (multi-line commands, `push`/`pop` blocks) and selection ranges (s-expression nesting).
- **17.** Hierarchical document symbols (declarations nested under their `push` level).

**Phase 3: editing aids**
- **18.** Completion: command names, logic names, option and info keywords, theory symbols of the logic,
  user symbols in scope.
- **19.** Signature help for function applications.
- **20.** Semantic tokens (theory versus user symbols, keywords, literals).
- **21.** Pull diagnostics (`textDocument/diagnostic`) for clients that prefer them.
- **22.** Formatting, once jSMTLIB keeps whitespace and comments and has the printers (see Formatting).

**Phase 4: clients and packaging**
- **23.** Shared TextMate grammar for SMT-LIB 2.7.
- **24.** VS Code extension (launch, `jsmtlib.args` setting, run command, output channel).
- **25.** Eclipse plug-in on LSP4E and TM4E, on the current Eclipse API: `SMTPlugin` is morphed into it, or
  replaced by it.
- **26.** IntelliJ: an LSP4IJ configuration template first, a plug-in later if warranted.
- **27.** Distribution: a single runnable jar (jSMTLIB, LSP4J and Gson together, carrying both licenses)
  for the clients to bundle.

The client extensions live in their own repositories, siblings of jSMTLIB.

## Decisions (2026-11-14)

- **1.** Configuration is the argument list, as built; GUIs get named items from `jsmtlib.describeOptions`
  (item 10).
- **2.** Options with no meaning in the server are rejected, as built.
- **3.** A run's diagnostics are cleared by the next edit, as built.
- **4.** jSMTLIB keeps all whitespace and comments, so a script can be printed exactly as input, pretty-printed
  with comments, or pretty-printed without them; formatting in the server waits for that (see Formatting).
- **5.** Tests are file- and golden-driven in a JUnit harness, plus JUnit tests where a script cannot
  express the check (built).
- **6.** One distribution jar carrying both licenses.
- **7.** Positioned warnings: #220 (also for the command-line tool).
- **8.** Client extensions in their own sibling repositories.
- **9.** `SMTPlugin` becomes, or is replaced by, a new Eclipse plug-in on the current Eclipse API.
- **10.** The server is distributed as one combined jar with everything it needs (built); it logs to
  `/tmp/smtlib-lsp-<pid>.log` (built).
- **11.** Interactive sessions hold a document's solver open until its next full run.

## Open questions

- **1.** Sessions need `:produce-models` and `:produce-unsat-cores` set before `set-logic`. Should the server
  add them to every run (they may slow a solver, and a solver without that support may reject them), add them
  only when the user asks for sessions, or leave them to the script?
- **2.** The limit on live sessions is a server setting, not a jSMTLIB option, so it cannot live in the
  argument list. A second setting (`jsmtlib.maxSessions`), or a server launch option?
