# Signature help in a function application: the head's signatures, with the argument being typed;
# overloaded theory symbols (unary and binary -) give several
open sig.smt2
# after "(f 1 ": the second argument; after "(f ": the first
signature sig.smt2 3 17
signature sig.smt2 3 15
open sigTheory.smt2
# typing the first argument of -: the unary signature is the first with room for it
signature sigTheory.smt2 2 13
open sigNone.smt2
signature sigNone.smt2 2 21
