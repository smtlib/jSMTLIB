# Positions in documents with CRLF and with CR line ends: the selection ranges at a symbol and the completion after it
# on the third line; no completion at a column past the end of the text, and at a line past its last one the
# selection is the empty range there
open lineEndsCrlf.smt2
selection lineEndsCrlf.smt2 3 12
complete lineEndsCrlf.smt2 3 13
open lineEndsCr.smt2
selection lineEndsCr.smt2 3 12
complete lineEndsCr.smt2 3 13
complete lineEndsCr.smt2 3 60
selection lineEndsCr.smt2 7 1
