# Renaming a symbol declared in the document changes its declaration and every use in its scope;
# a theory symbol cannot be renamed, and the new name must be a symbol that is not reserved
open nav.smt2
prepareRename nav.smt2 3 16
rename nav.smt2 3 16 xx
rename nav.smt2 6 16 z
rename nav.smt2 4 13 |the g|
prepareRename nav.smt2 5 10
rename nav.smt2 3 16 assert
rename nav.smt2 3 16 1abc
