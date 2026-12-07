# Completion knows sort positions and scopes. Where a sort is expected it offers sort names: the logic's
# theory sorts, the sorts declared or defined so far and still in scope (not Ww, popped), and the sort
# parameters around the cursor. In a term it offers no sort names, but adds datatype constructors and
# selectors. Declarations count only once made, and only while push/pop and reset-assertions leave them.
open compSorts.smt2
# declare-fun: an argument sort, the result sort
complete compSorts.smt2 8 20
complete compSorts.smt2 8 24
# declare-const; define-fun: a parameter's sort, the result sort; its body is a term
complete compSorts.smt2 9 18
complete compSorts.smt2 10 19
complete compSorts.smt2 10 24
complete compSorts.smt2 10 27
# a selector's sort, which may be the datatype being declared
complete compSorts.smt2 4 47
complete compSorts.smt2 4 55
# sort parameters: of par, of define-sort (an argument of Array)
complete compSorts.smt2 11 49
complete compSorts.smt2 12 30
# a quantified variable's sort; the sort of an as
complete compSorts.smt2 13 21
complete compSorts.smt2 13 37
open compScope.smt2
# inside the push: both constants
complete compScope.smt2 5 14
# after the pop: zzInner gone, constructors and selectors added, zzLater not yet declared
complete compScope.smt2 8 14
# no sort names in a term
complete compScope.smt2 8 16
# after reset-assertions: nothing declared
complete compScope.smt2 11 14
open compGlobal.smt2
# with :global-declarations, a pop keeps declarations
complete compGlobal.smt2 6 14
# the theory files' placeholders for literals (NUMERAL, DECIMAL, STRING) are not symbols
complete compScope.smt2 12 14
complete compScope.smt2 12 17
