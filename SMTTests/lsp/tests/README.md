# Golden tests for the language server

`GoldenTest` runs each step script `<area>/<name>.lsp` against a newly launched server. It compares the
transcript with the golden file `<name>.lsp.out`. On a mismatch, or when the golden file is missing, it
writes the transcript to `<name>.lsp.out.actual`. Check that transcript against the script's stated intent
before renaming it to `.lsp.out`.

The transcript echoes each step (`> step`), followed by what the server answered. Lines and columns are
1-based, as editors show them; the protocol itself counts from 0. Documents are the `.smt2` files beside
the script. A document named `f.smt2` has the URI `file:///lsp-tests/f.smt2`, except in the steps that name
real files (`openAs`, `batch`, `batchUris`). In the transcript the folder of the script is written `<dir>`.

| Step | Effect |
| --- | --- |
| `# ...` | A comment; also used to state what the script tests. |
| `launch <args>` | Launches the server with the given arguments, `<dir>` in them standing for the folder of the script; must come before `initialize`. Without it the server is launched with no arguments. |
| `initialize [<json>]` | Sends `initialize`, with the JSON as `initializationOptions`. Without it the first other step initializes with none. |
| `open <f>` | Opens `f` and prints the diagnostics published for it. |
| `change <f> <g>` | Replaces the text of open document `f` with the content of file `g`, and prints the diagnostics. |
| `edit <f> <g>` | As `change`, but sends the change without waiting for the diagnostics of the recheck. |
| `diagnostics <f>` | Prints the next diagnostics published for `f`. |
| `settings <json>` | Sends `workspace/didChangeConfiguration` with the JSON as its settings. |
| `message` | Prints the next `window/showMessage`. |
| `log` | Prints the next `window/logMessage`, each line prefixed by `|`. |
| `run <f> [<json array>]` | Runs `jsmtlib.runSolver` on `f`, with the array as extra options, and prints the result: solver, exit code, status, then each transcript entry as `<line> <kind> <text>`. |
| `lenses <f>` | Prints the code lenses of `f`: range and title. |
| `request <method> [<json>]` | Sends any request and prints its result as JSON, or its error. |
| `capabilities <json>` | The client capabilities the next `initialize` declares (default `{}`); must come before it. |
| `configuration <json>` | What the client answers `workspace/configuration` with, for each item (default `null`). |
| `requests` | Prints the requests the server has sent the client since the last `requests` step, once none has arrived for a moment. Every server request is answered at once: `workspace/configuration` as set by `configuration`, others with `null`. |
| `progress` | Prints the `$/progress` notifications received so far: kind, then title, message, percentage, cancellable. |
| `changedOnDisk <f>` | Sends `workspace/didChangeWatchedFiles` for the real file `f` beside the script, and for an `.smt2` file prints the diagnostics published. |
| `openAs <f> <g>` | Opens the real file `f` (beside the script, with its real URI) with the content of file `g`, and prints its diagnostics. |
| `batch <folder> [<json>]` | Runs `jsmtlib.runSolverBatch` on the folder beside the script, with the JSON object's members added to the argument, and prints the result: per document, its file name and outcome (not its time). |
| `batchUris <f>...` | Runs `jsmtlib.runSolverBatch` on the listed files beside the script. |
| `command <name> <f> [<json>]` | Runs the custom command `<name>` with `f`'s URI and the JSON object's members as its argument, and prints the result as `request` does. |
| `compare <f> <json>` | Runs `jsmtlib.compareSolvers` on `f` with the JSON object's members added, and prints per solver its outcome, its answers as `<line>:<answer>`, and its number of errors (not its time). |
| `requires <solver>` | Skips the script unless the solver's executable is in `SMT_SOLVER_DIR`. |
| `close <f>` | Closes `f` and prints the diagnostics published for it. |
| `hover <f> <line> <col>` | Prints the hover at the 1-based position, each line prefixed by `|`. |
| `query <f> <commands>` | Runs `jsmtlib.query` on `f`'s session and prints the result as `run` does. |
| `runTo <f> <line>` | Runs `f` through the `check-sat` on the 1-based line. |
| `messages` | Prints every `window/showMessage` received so far. |
| `definition`, `typeDefinition`, `references`, `highlight`, `prepareRename <f> <line> <col>` | Sends that request at the 1-based position and prints the ranges (or the error). |
| `rename <f> <line> <col> <name>` | Sends a rename and prints each edit's range and new text. |
| `folding <f>` | Prints the folding ranges as 1-based line ranges, with their kind. |
| `selection <f> <line> <col>` | Prints the selection ranges at the position, innermost first. |
| `symbols <f>` | Prints the document symbols as an indented tree: name, kind, range. |
| `format <f>` | Prints the formatting edits: range, then the new text. |
| `rangeFormat <f> <l1> <c1> <l2> <c2>` | Prints the edits formatting the range (1-based positions), as `format`. |
| `complete <f> <line> <col>` | Prints the labels of the completion items at the position. |
| `pull <f>` | Sends `textDocument/diagnostic` and prints the report: its kind, then each diagnostic. |
| `tokens <f>` | Prints the semantic tokens, decoded: position, type, modifiers, text. |
| `resolve <f> <line> <col> <label>` | Asks for completion at the position, sends `completionItem/resolve` for the item with the label, and prints its detail and documentation, each line prefixed by `|`. |
| `signature <f> <line> <col>` | Prints the signatures at the position, marking the active one (`*`) and its active argument. |
