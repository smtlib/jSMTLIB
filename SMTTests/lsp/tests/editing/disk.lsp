# A watched .smt2 file that changed on disk: the editor's text of an open document is the document's, so a
# different text on disk changes nothing (here the editor's text has an undeclared d, the file declares it);
# the same text is checked again. A file that cannot be read, or not .smt2, changes nothing.
openAs diskFile.smt2 diskEdited.smt2
changedOnDisk diskFile.smt2
openAs diskSame.smt2 diskSame.smt2
changedOnDisk diskSame.smt2
changedOnDisk noSuchFile.smt2
changedOnDisk notes.txt
