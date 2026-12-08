# jSMTLIB documents

LaTeX sources of the two jSMTLIB documents. Edit them on a branch with the code change they describe; at a
release, build the PDFs from the tag and copy them to the gh-pages branch (the website), where the tutorial is
`SMTLIBTutorial.pdf` and the User Guide `jSMTLIBUserGuide.pdf`.

| Folder | Document | Source |
| --- | --- | --- |
| `tutorial/` | *The SMT-LIBv2 Language and Tools: A Tutorial* | `SMTLIBTutorial.tex` |
| `userguide/` | *The jSMTLIB User Guide* (still describes version 0.9.7, 2013) | `SMTLIBUserGuide.tex` |

## Building

`make` here, or `make docs` in `SMT/`, builds both PDFs in their folders; `make tutorial` and `make userguide`
build one, `make clean` removes the PDFs and byproducts. It needs `pdflatex` and `makeindex` (e.g. TeX Live);
not `bibtex`, since the tutorial's bibliography is the checked-in `SMTLIBTutorial.bbl` (its source was a large
private `.bib`) and the User Guide has none.

The tutorial's appendix tables are generated: `supported-solvers.tex` by `make solver-table`
(`tutorial/gen-supported-solvers`, from a [Solvers](https://github.com/smtlib/Solvers) checkout; with `--html`
it also writes the website's `supported-solvers.html`), and `supported-logics.tex` by
`SMTTests/reports/combine-logics-reports.py --tex`.

## History and archive

The sources were recovered in 2026 from David Cok's local paper folders. Each document's git history starts
with its 2013 source, which produced the PDF published from 2013 to 2026. The tutorial's history continues
with the edits made from September to November 2026 on the gh-pages branch (in `tex/` there), replayed here
with their original dates.

Older material, kept unchanged in each `archive/` folder:

- `tutorial/archive/`
  - `SMTLIBTutorial-0.0-draft-2010-12-20.tex`, `SMTLIBTutorial-0.2-draft-2010-12-25.tex`: drafts; the 0.2 draft's
    bibliography `SMTLIBTutorial-0.2-draft-2010-12-25.bbl` and PDF `SMTLIBTutorial-0.2-draft-2010-12-26.pdf`
  - `SMTLIBTutorial-1.0-2011-01-24.tex`, `SMTLIBTutorial-1.0-2011-02-13.pdf`: version 1.0
  - `SMTLIBTutorial-2013-11-23.pdf`: the PDF published from 2013 to 2026
  - `review-Tinelli-2011-01.rtf`: Cesare Tinelli's review of the December 2010 draft, by email
  - `review-typos-2011-02-12.txt`: a reader's typo report on version 1.0 (fixed in the current source)
  - `notes-SMTLIB-issues-2010-09.docx`: early notes on SMT-LIB and implementation issues
  - `example-get-value-2010-12.txt`: an example session
- `userguide/archive/`
  - `SMTLIBUserGuide-0.1-2011-01-01.tex`: version 0.1
  - `SMTLIBUserGuide-2011-01-09.html`: an HTML rendering (TtH) of the January 2011 version
  - `SMTLIBUserGuide-0.9.7-2013-11-23.pdf`: the PDF published from 2013 to 2026
