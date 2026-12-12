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

Three layers are concatenated, in this order (a later occurrence of an option wins, as on a command line;
`--set-option` accumulates):

1. the arguments on the server's own command line (`smtlib-lsp [--stdio] <jSMTLIB options>`);
2. `initializationOptions.args` in the `initialize` request;
3. the client setting `jsmtlib.args` (see Reading the setting, below).

A layer that fails to parse is rejected as a whole: the server reports the error with `window/showMessage`
and keeps the previous configuration. A bad layer 1 makes the server exit with status 1 and the message on
stderr, as the command-line tool does.

Options that make no sense inside a server are rejected with an explanation: file arguments, `--text`
(the document is the text), `--out` and `--diag` (output is captured for the client), and `--help` and
`--version` (handled by the launcher itself). The guide's option table gives the server's treatment of each
option.

Editor GUIs will want to show the options as named items with values on a property page. For that the
server describes the options (custom command `jsmtlib.describeOptions`): each option's names, kind of value
(flag, integer, number, string, path, solver name, repeatable), description, and its value in the current
configuration. A client builds its property page from the description and writes the page back as an
argument list, so the argument list stays the one representation. The descriptions come from jSMTLIB's own
option table (`SMT.OPTIONS`, today private and used only for `--help`), made public with the value kinds
added, so the command line, `--help` and every GUI share one source.

#### Reading the setting

LSP has two ways for a server to learn a client setting, and clients differ in which they use.

- **Push (built).** The client sends `workspace/didChangeConfiguration` with the settings in its payload. The
  server takes `jsmtlib.args` from it (a `jsmtlib` section, or `args` at the top level), ignores payloads
  without `args`, and rechecks the open documents. VS Code's language client pushes only the sections the
  extension names (`synchronize.configurationSection`), and only when they change, so the server sees nothing
  until the first change unless the extension also passes the value in `initializationOptions`.
- **Pull (planned, item 9).** The server asks with `workspace/configuration`, naming the section
  (`jsmtlib.args`) and optionally a scope (a document URI). This is now the recommended pattern: many clients
  send `didChangeConfiguration` with an empty payload as a mere "something changed" signal, expecting the
  server to pull. The server will pull once after `initialized`, and again on every `didChangeConfiguration`
  (ignoring its payload), when the client declares `workspace.configuration` support. To be sent
  `didChangeConfiguration` at all, some clients require the server to register for it dynamically
  (`client/registerCapability`, when the client supports dynamic registration).
- **Scope.** A pull can name a document, so a client with several workspace folders can return a different
  `jsmtlib.args` for each (for example a different solver per folder). Supporting that makes layer 3 per
  document: the server would pull per open document and check and run each with its own arguments. Whether
  per-folder configuration is wanted is open question 3.
- Clients that neither push nor answer pulls still get layers 1 and 2.

### Diagnostics

On open and on each change (debounced 300 ms, as now), the server runs the document through `SMT.exec` with
the effective configuration but with the solver forced to `test`. Output channels go to an in-memory
capture, never to stdout. Errors (`Log.logError` with an `IPos`) become Error diagnostics. Warnings
(`Log.IListener.logWarning`, with an `IPos` since #220) become Warning diagnostics at that position; one
without a position is placed on the command being executed, or on the document's first line. `--abort` is ignored for diagnostics, so every error is reported.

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
- **Cancellation**: `$/cancelRequest`, or the command `jsmtlib.cancelRun`, stops the solver process. One run
  per document at a time; a new run cancels the old.
- **Progress**: solvers report no progress of their own, so the only measurable progress is in units the
  server counts. Within one run, that is the check-sat commands answered out of those in the document (known
  from the parse; each answer passes through `report`): "2 of 5 queries". For several documents, it is the
  documents finished out of those requested (next item). Either way the progress notification also carries a
  cancel button, which for a long single query is its main use, with elapsed time as its only message.
- **Batch runs**: `jsmtlib.runSolverBatch { uris | folder + glob, args }` runs many documents (for example
  every `.smt2` file in a folder), several at a time up to a limit, each with its own solver process. An
  open document is run from the editor's text, any other from disk. It reports "k of n documents" as work-done
  progress, publishes each document's solver errors as diagnostics (clients show diagnostics of unopened
  files in their problems view), and returns a summary per document: status, exit code, time. Cancelling
  stops all the runs.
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

As built (#222, then #92): every lexer token holds its source text and the whitespace and comments
("trivia") before it, and the parse tree keeps its tokens, so the exact text is reproduced from a parsed
script; input that does not parse becomes an `ErrorCommand` holding its tokens. `SourcePrinter` prints from
those tokens: exactly (`ALL`), or laid out in a width with or without comments (`COMMENTS`, `NOTRIVIA`), keeping
each token's own spelling. The formatter uses `SourcePrinter.format`; completion, semantic tokens and selection
ranges read the lexer's tokens (`Lexer.tokens`), which serve any text, including an unfinished command. A
script with a lexical error is formatted unchanged, since added whitespace could change how the erroneous text is
read.

**Leading or trailing whitespace.** Each stretch of whitespace and comments is attached as the *leading*
text of the token that follows it, with an end-of-input token holding whatever follows the last real token.
Attaching it as *trailing* text would also cover the input, but leading is better here:

- *Streaming.* The lexer scans the whitespace before a token in order to find the token, so it has the
  leading text when it returns the token. Trailing text would need reading past a command's closing
  parenthesis before the command is complete; on interactive input that read blocks for the user's next line
  before the command runs. The parser already defers its same-line comment attachment for exactly this
  reason.
- *Meaning.* A comment on its own line usually describes what follows it, so leading attachment keeps it with
  that node when the node is moved, deleted or pretty-printed.
- The one case that reads the other way, a same-line comment after a command (`(assert p) ; why`), is
  handled by the pretty printer rather than by storage: the part of a token's leading text up to its first
  line break belongs, for layout, to the previous token. So storage stays uniform while layout follows how
  people write comments, the same split that `C_comment` and a command's trailing text make today.

Attachment is per token, including parentheses, which are not AST nodes.

Testing has three layers:

- **Baseline**: the exact printer must reproduce every script in the test suites. Most of them have few
  comments and nearly pretty whitespace already, so this is easy, not a stress test.
- **Stress corpus**: dedicated scripts with comments and whitespace in every position the grammar allows:
  between every pair of tokens, inside every kind of command and term, before the first and after the last
  token; tabs, CRLF and mixed line ends; no whitespace where none is needed (`(assert(and p q))`); no final
  newline; empty and comment-only files; `;` inside strings and bar-quoted symbols; non-ASCII text; deep
  nesting and long lines. Part of it can be generated: from each existing test, variants with a comment, or
  odd whitespace, inserted at each token boundary in turn.
- **Properties** checked on every script of both: the exact printer reproduces the input; parsing the output of
  either pretty printer gives the same commands as the input (compared by the plain printer); the pretty
  printers are idempotent (printing their output again changes nothing); the pretty printer with comments
  keeps every comment, in order. Golden files fix the pretty printers' layout for a chosen few.

Coverage measurement (JaCoCo, already set up in `SMTTests`) of the lexer and printers under the stress corpus
shows which branches it misses; cases are added until the remaining gaps are understood.

## Phases

Items are numbered continuously across phases.

**Phase 0: foundation (done)**
- **1.** Over-the-wire harness: launch the server process; convert the 35 existing tests; add tests for
  launch arguments, stdout hygiene and exit status.
- **2.** Launcher: accept `--stdio` (the only transport), its own `--help`/`--version` (which print the
  jSMTLIB version too), and pass every other argument to the configuration.
- **3.** Configuration layers, validation, the rejected options.
- **4.** Diagnostics from `SMT.exec` with the `test` solver: syntax, validation and sort errors, warnings.

**Phase 1: running solvers and configuration (done)**
- **5.** `jsmtlib.runSolver`: result, transcript, solver diagnostics; progress as queries answered,
  with a cancel button (done).
- **6.** Cancellation (`$/cancelRequest`, `jsmtlib.cancelRun`), one run per document (done).
- **7.** Code lens on `check-sat`, with results after a run (done).
- **8.** User guide brought up to date with what was built (done for phases 0 and 1).
- **9.** Pull `jsmtlib.args` with `workspace/configuration` from clients that support it (done; one value
  per server, not per folder).
- **10.** `jsmtlib.describeOptions`, from a public jSMTLIB option table with value kinds (done; table in #223).
- **11.** `jsmtlib.runSolverBatch`: many documents, bounded parallelism, "k of n" progress, per-document
  summary and diagnostics (done).
- **12.** Interactive sessions: core hook to keep the solver after a run; `jsmtlib.query`; model values on
  hover, `get-model`, unsat-core lens; "Run to here"; a limit on live sessions (done; core hook in #224).

**Phase 2: navigation (done)**
- **13.** Core: record on each symbol use its declaration or binder during type checking; the checker keeps
  the checked commands, replacing the server's separate parse (done in #226;
  the server snapshots the links as each command is checked, and still parses separately for symbols and
  lenses).
- **14.** Definition, declaration, references, document highlight. (done)
- **15.** Rename and prepareRename (user-declared symbols only). (done)
- **16.** Hover on a symbol: its declaration and sort; on a term: its sort. (done)
- **17.** Folding ranges (multi-line commands, `push`/`pop` blocks) and selection ranges (s-expression nesting). (done)
- **18.** Hierarchical document symbols (declarations nested under their `push` level). (done)

**Phase 3: editing aids (done)**
- **19.** Completion: command names, logic names, option and info keywords, theory symbols of the logic,
  user symbols in scope. (done)
- **20.** Signature help for function applications. (done)
- **21.** Semantic tokens (theory versus user symbols, keywords, literals). (done)
- **22.** Pull diagnostics (`textDocument/diagnostic`) for clients that prefer them. (done)
- **23.** Formatting, once jSMTLIB keeps whitespace and comments and has the printers (see Formatting)
  (done, with #222: range formatting re-prints the top-level commands the range touches).

**Phase 4: clients and packaging** (first versions done, 2026-11-16: grammar in `SMTlsp/textmate/`; VS Code
extension, Eclipse plug-in and LSP4IJ template in sibling repositories; a fuller pass follows the server)
- **24.** Shared TextMate grammar for SMT-LIB 2.7.
- **25.** VS Code extension (launch, `jsmtlib.args` setting, run command, output channel).
- **26.** Eclipse plug-in on LSP4E and TM4E, on the current Eclipse API: `SMTPlugin` is morphed into it, or
  replaced by it.
- **27.** IntelliJ: an LSP4IJ configuration template first, a plug-in later if warranted.
- **28.** Distribution: a single runnable jar (jSMTLIB, LSP4J and Gson together, carrying both licenses)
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

## Session decisions (2026-11-14)

- **1.** The server does not add `:produce-models` or `:produce-unsat-cores`; the user configures them. A
  failed query shows the solver's error. (z3 answers `get-value` without `:produce-models`.)
- **2.** `jsmtlib.maxSessions` is a setting in the `jsmtlib` section (default 4; 0 keeps none), changeable
  while the server runs.
- **3.** One `jsmtlib.args` value per server, not per workspace folder (can be revisited).
