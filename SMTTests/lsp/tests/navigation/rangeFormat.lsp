# Range formatting re-prints just the top-level commands the range touches; text outside them is kept
open messy.smt2
# inside the assert: the whole assert, and only it
rangeFormat messy.smt2 4 3 5 5
# only the declare-fun, which shares a line with set-logic: it moves to a line of its own
rangeFormat messy.smt2 2 25 2 26
# only the comment before the first command: nothing to format
rangeFormat messy.smt2 1 1 1 5
# check-sat is already formatted
rangeFormat messy.smt2 6 1 6 5
# every line: the same text as formatting the document, apart from the comment before the range
rangeFormat messy.smt2 2 1 6 12
# only the set-logic, which shares a line with the declare-fun after it: that goes onto a line of its own
rangeFormat messy.smt2 2 1 2 5
open unclosed.smt2
# a last command that is not closed is formatted up to the end of the text
rangeFormat unclosed.smt2 2 1 2 3
