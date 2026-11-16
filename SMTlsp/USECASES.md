# jSMTLIB editor tools: use cases

The jSMTLIB language server makes any LSP editor an SMT-LIB editor. The VS Code extension, the Eclipse
plug-in and the IntelliJ plug-in add the views and commands that a generic LSP client cannot offer: choosing
and comparing solvers, and exploring the model behind a `sat` answer or the unsat core behind an `unsat`
answer. This document lists the use cases they serve, and for each one what the user does, what the tools
show, and which part of the server provides it. Use cases marked *generic* work in any LSP client.

## Who uses the tools

- **Encoders**: people writing SMT-LIB by hand or debugging what a verifier, model checker or
  synthesizer generated. They want to know why a query is `sat` (a counterexample) or `unsat` (which
  assertions conflict), and to cut a large generated script down to the part that matters.
- **Solver users comparing solvers**: which solvers answer a benchmark, how fast, and whether they agree.
- **Teachers and students** of logic and SMT: small scripts, typed and run interactively, with the model or
  core shown beside the text.
- **Benchmark and solver developers**: many files, run in batches, with disagreements and errors surfaced.

## Use cases

### 1. Write a script with checking as you type (generic)

The user opens or creates an `.smt2` (or `.smt`) file. Syntax and sort errors appear as they type;
completion offers commands, the logic's theory symbols and the script's own declarations; hover shows a
symbol's sort and declaration; go-to-definition, references, rename, folding, outline and formatting work
as in a programming language. Nothing runs a solver.

*Server*: the existing LSP features (see the user guide's method table).

### 2. Run a solver on the script (generic)

The user clicks **Run** above a `check-sat`, or uses the editor's *Run Solver on File* command. Progress
shows the queries answered; the run can be stopped. Afterwards each `check-sat` lens shows its answer, the
solver's errors appear as diagnostics, and the transcript appears in the log. The run uses the editor's
text, saved or not.

*Server*: `jsmtlib.runSolver`, `jsmtlib.cancelRun`, code lenses, progress.

### 3. Choose the solver

The user picks a solver for one run (*Run with Solver...*), or sets the default solver, from a list of the
solvers jSMTLIB knows, each marked as installed or not. The default is part of `jsmtlib.args`.

*Server*: `jsmtlib.listSolvers`; `jsmtlib.runSolver` with `args: ["--solver", <name>]`.

### 4. Compare solvers on a script

The user selects several installed solvers and runs them all on the script. A table shows, for each solver,
its answer to each `check-sat`, its run time and whether it reported errors. Rows where the solvers'
answers differ (one says `sat`, another `unsat`) are flagged: that is a solver bug or a non-conforming
script, worth reporting. Comparison runs leave the script's own results and session alone.

*Server*: `jsmtlib.compareSolvers`.

### 5. Run many scripts

The user runs the solver on a folder of scripts (or a selection). A results view lists each file with its
answer, time and errors; selecting one opens it. Errors appear in the problems view, even for files that
are not open.

*Server*: `jsmtlib.runSolverBatch`.

### 6. Run up to one query

A script with several `check-sat` commands (incremental use, with `push`/`pop`) is run only through a
chosen one (**Run to here**), so that its model or core can be explored.

*Server*: `jsmtlib.runSolver` with `through`.

### 7. Explore a counterexample (a `sat` answer)

After `sat`, the user wants to see the model, which is usually a counterexample to the property the script
encodes.

- **Model view.** A view lists the model's constants and functions with their sorts and values, in
  declaration order. Selecting an entry goes to its declaration. Functions show their definition as the
  solver gave it.
- **Values in the text.** Each declared constant shows its value beside its declaration (an inlay hint),
  and hovering over any constant shows its value (generic).
- **Evaluate a term.** The user selects a term in the text, or types one, and sees its value in the model
  (`get-value`). This shows how sub-terms of a failing assertion evaluate, which is how one finds the part
  of a property the counterexample violates.
- **Another model.** The user asks for a different model: the server adds an assertion that excludes the
  current values of the constants and checks again, in the session, leaving the text unchanged. Repeating
  this enumerates models; `unsat` means there are no more.
- **Copy the model** as SMT-LIB `define-fun` commands, or as assertions that pin the values, to paste into
  a test script.

Models need `:produce-models`; the tools offer a command that adds it (and `:produce-unsat-cores`) to the
configuration.

*Server*: `jsmtlib.model`, `jsmtlib.getValues`, `jsmtlib.nextModel`, `textDocument/inlayHint`, hover.

### 8. Explore an unsat core (an `unsat` answer)

After `unsat`, the user wants to know which assertions conflict.

- **Name the assertions.** A core lists only named assertions (`(! F :named n)`). A code action names the
  assertion at the cursor, or all unnamed assertions in the script (generic).
- **Core view.** A view lists the core's assertions by name, with their text; selecting one goes to it.
- **Core in the text.** The assertions in the core are highlighted in the editor; named assertions not in
  the core are dimmed, so the conflict stands out in a long script.
- **Extract the core.** A command opens a new script that keeps the script's commands up to the query but
  comments out the named assertions not in the core. Running it confirms that the core alone is
  unsatisfiable, and gives a small script to study or report.
- After `check-sat-assuming`, the core is the subset of the assumptions (`get-unsat-assumptions`); the view
  lists those terms.

Cores need `:produce-unsat-cores` (or `:produce-unsat-assumptions` for `check-sat-assuming`).

*Server*: `jsmtlib.unsatCore`, `jsmtlib.coreScript`, `textDocument/codeAction`.

### 9. Ask the solver directly

With a session open, the user types SMT-LIB commands (for example `(get-info :reason-unknown)`,
`(get-assertions)`, `(get-proof)`) and sees the solver's responses. The session's state is that at the end
of the run, so this continues the script without changing its text.

*Server*: `jsmtlib.query`.

### 10. Configure options

A settings page lists jSMTLIB's options with their current values and descriptions; changing one rewrites
`jsmtlib.args`. Simple settings (the solver, the timeout, producing models and cores) have their own
controls.

*Server*: `jsmtlib.describeOptions`, `jsmtlib.listSolvers`.

## Results that no longer match the text

Runs, models and cores belong to the text that was run. When the text changes:

- the answers on the lenses and the solver's diagnostics are dropped (as in use case 2);
- the model and core views stay, marked *stale*, until the next run, so the user can keep reading them
  while editing; their links to the text go to the declaration or assertion of the same name, if there
  still is one;
- values in the text (inlay hints) and core highlighting disappear;
- *Another model* and *Evaluate* still work while the session lives, since they ask the solver, but the
  answer concerns the old text.

## Server commands added for the tools

All take `{ "uri": <document URI> }` plus the members listed; ranges are LSP ranges in the document's
current text (null when a name is not found there). Each answers with an error if the document has no
session, or if the session's last answer is not the one the command needs.

| Command | Extra arguments | Result |
| --- | --- | --- |
| `jsmtlib.session` | | `{ "solver", "answer", "line", "stale" }` for the document's session, or null: the last answer (`sat`, `unsat`, `unknown`, or null once the assertions changed), the 0-based line of its `check-sat`, and whether the text changed since the run |
| `jsmtlib.model` | | `{ "solver", "line", "stale", "entries": [{ "name", "parameters": [{ "name", "sort" }], "sort", "value", "range" }] }` after `sat`; `range` is the declaration's |
| `jsmtlib.getValues` | `"terms": [<SMT-LIB terms>]` | `{ "values": [{ "term", "value" }` or `{ "term", "error" }] }` after `sat` |
| `jsmtlib.nextModel` | | as `jsmtlib.session`, after asserting in the session that the constants differ from the current model and checking again |
| `jsmtlib.unsatCore` | | `{ "solver", "line", "stale", "kind": "names" \| "assumptions", "core": [{ "name", "range", "assertion" }], "named": [{ "name", "range", "assertion" }] }` after `unsat`; for names, `range` is the named term's and `assertion` the enclosing command's; `named` lists every named assertion up to the query, so a client can dim those not in the core; for assumptions, `name` is the printed term |
| `jsmtlib.coreScript` | | `{ "text" }`: the run text through the query, with the named assertions not in the core commented out |
| `jsmtlib.listSolvers` | none (no `uri`) | `[{ "name", "executable", "available" }]`: the solvers named in jsmtlib.properties and the default, with the executable each resolves to and whether it exists |
| `jsmtlib.compareSolvers` | `"solvers": [<names>]`, optional `"args"`, `"parallel"` | `{ "cancelled", "results": [{ "solver", "exitCode", "status", "answers": [{ "line", "answer" }], "milliseconds", "errors" }` or `{ "solver", "error" }] }`; progress and cancellation as for a batch |
