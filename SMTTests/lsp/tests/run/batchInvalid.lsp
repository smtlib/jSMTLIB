# Invalid batches are errors; a document that cannot be read is an error of that document only
batchUris batch/missing.smt2 batch/c.smt2
request workspace/executeCommand {"command":"jsmtlib.runSolverBatch","arguments":[{}]}
request workspace/executeCommand {"command":"jsmtlib.runSolverBatch","arguments":[{"uris":[1]}]}
batch batch {"parallel":0}
batch batch {"args":["--timeout","abc"]}
batch nosuchfolder
