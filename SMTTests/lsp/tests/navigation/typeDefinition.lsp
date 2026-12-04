# Go to type definition: the declaration of the sort of the symbol or term at the position, where the
# document declares it; on a sort name, that sort's declaration; for a theory sort, a message instead
open sorts.smt2
# l (L, line 4); h at its pattern and at a use (U, line 2); pr ((Pair Int), line 14)
typeDefinition sorts.smt2 7 16
typeDefinition sorts.smt2 7 37
typeDefinition sorts.smt2 7 48
typeDefinition sorts.smt2 15 16
# a bound variable (U), at its binder and at a use
typeDefinition sorts.smt2 10 19
typeDefinition sorts.smt2 10 31
# a term, (f h), whose sort is the alias V (line 3)
typeDefinition sorts.smt2 7 45
# a sort name: U in declare-fun goes to U
typeDefinition sorts.smt2 5 17
# theory sorts: no location, but a message naming the theory (n is Int; (bvadd b b) is a bit-vector, built in)
typeDefinition sorts.smt2 11 16
message
typeDefinition sorts.smt2 9 12
message
# definition of a theory sort (Int in declare-const) and of a theory symbol (bvadd): likewise
definition sorts.smt2 11 18
message
definition sorts.smt2 9 13
message
# not in a term
typeDefinition sorts.smt2 1 2
