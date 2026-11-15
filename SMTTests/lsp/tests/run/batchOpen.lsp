# An open document in a batch is run from the editor's text (here with an error), not from disk
openAs batch/a.smt2 error.smt2
batchUris batch/a.smt2 batch/c.smt2
diagnostics batch/a.smt2
