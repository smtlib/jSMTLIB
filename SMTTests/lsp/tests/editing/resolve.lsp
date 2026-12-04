# completionItem/resolve documents a theory symbol with its declarations in the theory file (attributes and
# comments kept) and the theory's name; other items get no documentation
open resolve.smt2
# overloaded, with comments: negation and subtraction
resolve resolve.smt2 3 15 -
# chainable
resolve resolve.smt2 3 15 <=
# from Core, parametric
resolve resolve.smt2 3 15 distinct
# a declared constant
resolve resolve.smt2 3 15 k
