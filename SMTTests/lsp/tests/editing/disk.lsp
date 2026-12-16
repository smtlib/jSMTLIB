# A watched file that changed on disk changes nothing: the server registers no file watchers, and the text of
# an open document is the editor's (here with an undeclared d, where the file on disk declares it)
openAs diskFile.smt2 diskEdited.smt2
changedOnDisk diskFile.smt2
changedOnDisk notes.txt
