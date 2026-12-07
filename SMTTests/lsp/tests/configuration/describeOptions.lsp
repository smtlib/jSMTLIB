# jsmtlib.describeOptions: the options the server accepts (not --text, --out, --diag, --help, --version),
# each with its value in the effective configuration (launch arguments and setting together)
launch --relax -t 5 --solver test
initialize
settings {"jsmtlib":{"args":["--set-option",":produce-models true"]}}
request workspace/executeCommand {"command":"jsmtlib.describeOptions","arguments":[]}
