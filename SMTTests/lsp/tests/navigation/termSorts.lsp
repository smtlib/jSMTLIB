# Hover inside a term shows its sort: the innermost term at the position (on a symbol, the symbol's
# sort and declaration, as before)
open terms.smt2
# the assert's term: (> ...) is Bool
hover terms.smt2 4 9
# (+ x 1) is Int
hover terms.smt2 4 12
# a numeral
hover terms.smt2 4 17
# a let is the sort of its body
hover terms.smt2 4 20
# a quantifier is Bool
hover terms.smt2 5 9
# after the quantifier's variables, outside any inner term: the quantifier
hover terms.smt2 5 26
# (to_real ...) is Real
hover terms.smt2 5 30
# a string literal
hover terms.smt2 6 21
# a match is the sort of its cases
hover terms.smt2 9 12
# not in a term: the command only
hover terms.smt2 2 1
