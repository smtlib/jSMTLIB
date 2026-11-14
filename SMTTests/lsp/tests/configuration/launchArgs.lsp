# --relax on the server's command line removes the QF_RDL decimal error. (It should also give a
# warning; that warning is lost to a jSMTLIB defect, see CheckingTest.relaxedDecimalWarning.)
launch --relax
initialize
open rdl.smt2
