# Navigation follows SMT-LIB scoping as type checking resolved it: declared and defined functions and
# constants, parameters, let and quantified variables, shadowing, and declarations inside push/pop
open nav.smt2
# the use of f on line 4 goes to its declaration on line 2
definition nav.smt2 4 43
# x in (g x 1) on line 5: the declaration on line 3
definition nav.smt2 5 15
# the let's own x on line 6 (inside the body) goes to the let binding, not to line 3
definition nav.smt2 6 29
# the x inside the let's bound expression (f x) is the outer x
definition nav.smt2 6 21
# a parameter, and a quantified variable
definition nav.smt2 4 40
definition nav.smt2 4 45
definition nav.smt2 7 33
# a declaration inside push/pop keeps its links after the pop
definition nav.smt2 10 14
# a theory symbol has no location in the document
definition nav.smt2 5 10
references nav.smt2 3 16
highlight nav.smt2 2 14
references nav.smt2 6 16
