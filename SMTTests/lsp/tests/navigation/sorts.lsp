# Navigation, hover and semantic tokens for what #230 links: sort names (declared, defined, datatype),
# constructors in match patterns, and the bit-vector operators (shared declarations with no position)
open sorts.smt2
# U in (define-sort V () U), in a selector, in declare-fun, in a quantifier's sort: all go to line 2
definition sorts.smt2 3 19
definition sorts.smt2 4 46
definition sorts.smt2 5 17
definition sorts.smt2 10 22
references sorts.smt2 2 15
# V and L
definition sorts.smt2 5 20
definition sorts.smt2 6 17
# match constructors: nil and cons go to the datatype's constructors on line 4
definition sorts.smt2 7 20
definition sorts.smt2 7 32
references sorts.smt2 4 33
# a selector used in a term
definition sorts.smt2 7 55
# a theory sort, and an indexed one: no location in the document
definition sorts.smt2 11 18
definition sorts.smt2 8 21
# bvadd: no location in the document; its uses refer to one declaration
definition sorts.smt2 9 13
highlight sorts.smt2 9 13
prepareRename sorts.smt2 9 13
hover sorts.smt2 2 15
hover sorts.smt2 5 17
rename sorts.smt2 2 15 Elem
tokens sorts.smt2
# sort parameters: each use goes to its parameter (in define-sort and in a datatype's par)
definition sorts.smt2 12 27
definition sorts.smt2 12 29
references sorts.smt2 12 17
definition sorts.smt2 14 55
definition sorts.smt2 14 66
references sorts.smt2 14 38
rename sorts.smt2 12 17 Elt
