# Completion offers what fits where the cursor is (at the end of each document): command names after a
# top-level parenthesis, logic names in set-logic, option and info keywords, attribute keywords in "!",
# and in a term the binders' variables, the document's functions and constants, and the logic's theory
# symbols, all filtered by the prefix typed
open term.smt2
complete term.smt2 5 40
open theory.smt2
complete theory.smt2 3 47
open command.smt2
complete command.smt2 2 6
# every command, and nothing else
open anyCommand.smt2
complete anyCommand.smt2 2 2
open logic.smt2
complete logic.smt2 1 16
open option.smt2
complete option.smt2 1 23
open info.smt2
complete info.smt2 1 13
open attribute.smt2
complete attribute.smt2 3 16
