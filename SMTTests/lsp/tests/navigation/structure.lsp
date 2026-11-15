# Folding ranges (multi-line commands and comments, push/pop blocks), symbols nested by push level
# (an unpopped level ends with the document), and selection ranges through enclosing lists
open structure.smt2
folding structure.smt2
symbols structure.smt2
# on y in (double y): the symbol, (double y), (> (double y) x), the assert
selection structure.smt2 10 20
