# Contributing to jSMTLIB

## Questions, bugs and feature requests

- Bugs, feature requests and questions: [GitHub Issues](https://github.com/smtlib/jSMTLIB/issues). For a bug,
  include the jSMTLIB version (`java -jar jSMTLIB.jar --version`), the solver and its version, the command
  line, and the smallest SMT-LIB input that shows the problem.
- Security vulnerabilities: see [SECURITY.md](SECURITY.md); do not open a public issue.

## Code changes

Changes are made by pull request against the `dev` branch. `master` holds releases.

- The build needs a JDK and `make`. In `SMT/`, `make build` builds `jSMTLIB.jar`. It compiles with
  `-Xlint:all`; warnings do not fail the build unless `JSMTLIB_WERROR=1` is set
  (`JSMTLIB_WERROR=1 make build`, likewise for `SMTlsp`; in CI, the `JSMTLIB_WERROR` setting at the top of
  `.github/workflows/build.yml`).
- `make test` (in `SMT/` or `SMTTests/`) runs the JUnit suite against the built jar. By default it runs every
  solver whose binary is present; `SMT_TEST_SOLVERS` chooses the solvers (`SMT_TEST_SOLVERS=test` for just
  jSMTLIB's built-in test solver, which needs no binary). Solver binaries come from the
  [Solvers](https://github.com/smtlib/Solvers) repository, located by `SMT_SOLVER_DIR`
  (see [SMTTests/README.md](SMTTests/README.md)).
- Settings particular to your machine go in `include.mk` at the top of the checkout, which git ignores and
  the Makefiles read if it exists (each Makefile lists, where it reads the file, the variables it uses).
  Write them with `?=`, e.g. `SMT_SOLVER_DIR ?= /path/to/Solvers/Solvers-macos`, so the environment and the
  make command line still override them. The file may be a symlink to one shared by several projects.
- CI builds and tests each push to `dev` and `master` on Linux, macOS and Windows.
- `make codeql` (in `SMT/`) runs CodeQL's security and code-quality queries locally and prints a summary (every finding in `SMT/temp/codeql/results.txt`); it needs the CodeQL CLI and python3.
  CI runs the security queries on each push to `dev` and `master`.
- The SMT-LIB tutorial and the User Guide are LaTeX documents in `SMT/docs/` ([SMT/docs/README.md](SMT/docs/README.md)).
  `make docs` (in `SMT/`) builds their PDFs; it needs `pdflatex` and `makeindex` (e.g. TeX Live). CI does not build them.

## Requirements for a pull request

- **Tests.** Every bug fix comes with a regression test that fails without the fix; every new feature comes
  with tests of it. The full suite passes. Prefer a `.tst` file (an SMT-LIB script with golden output) over a
  `.scr` script, and either over a JUnit test; [SMTTests/README.md](SMTTests/README.md) describes each kind.
- **Conformance.** jSMTLIB follows the [SMT-LIB standard](https://smt-lib.org). A solver adapter makes its
  solver behave as close to the standard as it can, and reports what the solver does not support.
- **An issue.** Reference the issue the change addresses in the commit message or pull request.
- **Style.** Follow the surrounding code: 4-space indentation, no tabs.
- **Licensing.** Contributions are accepted under the project's license (see [LICENSE](LICENSE)).
