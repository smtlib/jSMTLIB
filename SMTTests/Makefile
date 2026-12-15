SHELL = /bin/bash

## Machine-specific settings: ../include.mk, a gitignored file (usually a symlink to a file shared
## by several projects), read if present (see CONTRIBUTING.md). Variables used from it:
##   SMT_SOLVER_DIR   - folder of this platform's solver binaries (default: from ./setup)
##   SMT_TEST_SOLVERS - the solvers the tests run against (default: below)
-include $(dir $(lastword $(MAKEFILE_LIST)))../include.mk

## Class files used for both the JaCoCo runtime agent and the report step.
## Must be the same in both places so that JaCoCo's CRC checks pass at report time.
## Default is the jar; override on the command line if you need .class files instead
## (note: ../SMT/buildRelease no longer populates ../SMT/bin -- it stages compiled
## classes in a temporary directory to avoid colliding with Eclipse's own incremental
## builder, which does still use ../SMT/bin as its output folder -- so this override
## only has classes to point at after an actual Eclipse build of the SMT project):
##   make cov-test cov-report COV_CLASSES=../SMT/bin
COV_CLASSES ?= ../SMT/jSMTLIB.jar

.PHONY: test tests test-only clean script-tests smt-tests junit-tests build cov-test cov-test-by-test cov-analyze-by-test cov-report-by-test cov-clean cov-report cov-show cov-all reports time-solvers ci-cov ci-cov-dev

## Resolve the platform-appropriate solver directory, honouring any value already in the
## environment (CI sets it via GITHUB_ENV before invoking make; developers can export it
## manually to override the default).  setup computes the default from the platform/arch.
ifndef SMT_SOLVER_DIR
  SMT_SOLVER_DIR := $(shell . ./setup && echo "$$SMT_SOLVER_DIR")
endif
export SMT_SOLVER_DIR

## The solvers to test against (space-separated names, read by runjunits/runtests and by
## LogicTests.java/FileTests.java). Default under make: the list below, i.e. every solver, each skipped
## where its binary is missing (runjunits/runtests run alone default to just the built-in "test" solver).
## Override on the command line, in the environment or in ../include.mk, e.g.:
##   make test SMT_TEST_SOLVERS="test z3-4.3 z3_4_8 cvc5"
## yices2 (bare) rather than pinning both yices2-2.6.5/yices2-2.7.0: resolves to whichever
## version jsmtlib.properties designates default for the current platform, avoiding
## doubled test volume/golden upkeep for two versions when one representative suffices.
## Full z3 version lineup is now included -- 4.5.0/4.6.0/4.7.1/4.12.6 were previously
## dropped over inconsistent Solvers-repo availability on some platforms (missing on one
## or both ARM64 builds), but LogicTests.solversFromEnv() now filters any solver whose
## executable isn't present on the current platform out of the run up front (a WARNING,
## not a failure), so a version missing on some platform/arch no longer needs excluding
## from the whole list -- it's just silently skipped there and tested everywhere it exists.
## z3-5.1.0 has no jsmtlib.properties entry at all -- it relies entirely on the
## executable-name-equals-solvername convention plus SMT.startSolver's z3-prefix
## fallback to Solver_z3_recent, so it doubles as ongoing coverage for that fallback.
## bitwuzla and simplify were onboarded and CI-verified clean across all 5 platforms
## (goldens + adapter fixes) and are now part of the regular default list, same as
## every other solver here. altergo (A30) is tested only on the platforms in ALTERGO_PLATFORMS:
## linux-x64, where it was verified, and macos-arm64, a trial; to drop the trial, remove
## macos-arm64 from that list. (Solvers has no alt-ergo binary for the other platforms.)
ALTERGO_PLATFORMS = linux-x64 macos-arm64
ifndef PLATFORM_ARCH
  PLATFORM_ARCH := $(shell . ./setup && echo "$$PLATFORM_ARCH")
endif
SMT_TEST_SOLVERS ?=test z3-4.3 cvc5-1.3.2 z3-4.5.0 z3-4.6.0 z3-4.7.1 z3-4.8.12 z3-4.10.2 z3-4.12.6 z3-4.14.1 z3-4.16.0 z3-5.1.0 yices2 smtinterpol-2.5 bitwuzla simplify $(if $(filter $(PLATFORM_ARCH),$(ALTERGO_PLATFORMS)),altergo)
export SMT_TEST_SOLVERS

## Warns (without stopping) when ../SMT/jSMTLIB.jar is missing or older than a file in ../SMT/src: the tests
## run whatever jar is there and do not rebuild it (make build does)
STALE_JAR_CHECK = if [ ! -f ../SMT/jSMTLIB.jar ]; then echo "WARNING: ../SMT/jSMTLIB.jar does not exist: run make build"; \
	elif [ -n "$$(find ../SMT/src -newer ../SMT/jSMTLIB.jar -type f -print -quit)" ]; then \
	echo "WARNING: ../SMT/jSMTLIB.jar is older than its sources: these tests use the old build (run make build)"; fi

test tests:
	$(MAKE) junit-tests

## Run all tests against only the built-in "test" solver (fast, needs no external
## solver binaries) -- overrides SMT_TEST_SOLVERS regardless of the environment/default.
test-only: SMT_TEST_SOLVERS := test
test-only: junit-tests

script-tests:
	@$(STALE_JAR_CHECK)
	bash ./runscripts

smt-tests:
	@$(STALE_JAR_CHECK)
	bash ./runtests

## Run the smt-tests suite against each solver in SMT_TEST_SOLVERS, one at a time,
## timing how long the full suite takes against each. Every line of output (each test as
## it runs), prefixed with elapsed seconds since that solver's run started, goes to a
## single log time-solvers-logs/time-solvers-<start-timestamp>.log (and matching summary
## file) -- timestamped so a second, concurrently-started run doesn't collide with or
## overwrite the first one's log. The terminal stays quiet during each solver's run
## (tail -f the log if you want to watch it live); only the "=== Timing <solver> ==="
## header and that solver's own concluding SUCCEEDED/FAILURES line are printed there, as
## soon as that solver finishes, and a summary (elapsed time + that line) is printed
## again in full at the end. Override the solver list the same way as SMT_TEST_SOLVERS,
## e.g.:
##   make time-solvers SMT_TEST_SOLVERS="z3-4.16.0 cvc5-1.3.2"
time-solvers:
	@mkdir -p time-solvers-logs
	@ts=$$(date +%Y%m%d-%H%M%S); \
	log=time-solvers-logs/time-solvers-$$ts.log; \
	summary=time-solvers-logs/summary-$$ts.txt; \
	: > "$$log"; \
	for solver in $(SMT_TEST_SOLVERS); do \
		echo "=== Timing $$solver ===" | tee -a "$$log"; \
		start=$$(date +%s); \
		bash ./runtests --solvers "$$solver" 2>&1 \
			| while IFS= read -r line; do printf '[%3ds] %s\n' "$$(($$(date +%s) - start))" "$$line"; done \
			>> "$$log"; \
		end=$$(date +%s); \
		elapsed=$$((end - start)); \
		result=$$(grep -E "SUCCEEDED|FAILURES" "$$log" | tail -1 | sed -E 's/^\[[ 0-9]+s\] //'); \
		echo "[$$elapsed] $$result"; \
		printf '%-20s %6ds   %s\n' "$$solver" "$$elapsed" "$$result" >> "$$summary"; \
	done; \
	echo; echo "=== time-solvers summary ($$log) ==="; cat "$$summary"

junit-tests:
	@$(STALE_JAR_CHECK)
	@bash ./runjunits; status=$$?; $(STALE_JAR_CHECK); exit $$status

clean:
	$(MAKE) -C ../SMT clean
	rm -f tempout scripts/tempout solver.out
	find tests scripts \( -name '*.actual' -o -name '*.actual.tmp' \) -delete
	rm -f bin/org/smtlib/test/UnitTests.class bin/org/smtlib/test/UnitTests\$$*.class
	rm -f reports/*.md
	rm -rf time-solvers-logs
	rm -rf junit-logs solver-logs

## Regenerate the solver capability/options/logics reports (SMTTests/reports/*.md)
## by probing every discovered solver binary directly. Slow (the ALL-logic
## report alone runs ~750 probes across every z3/yices2 version found), so
## it's a separate target rather than part of the default test run.
reports:
	cd reports && python3 ALL-logic-report.py
	cd reports && python3 options-report.py
	cd reports && python3 logics-report.py

build:
	$(MAKE) -C ../SMT build

## Run all tests with JaCoCo coverage instrumentation.
## FileTests and the pure JUnit classes are instrumented via the agent on the
## main JVM; ScriptTests' spawned SMT processes are instrumented because
## runjunits sources setup-coverage before setup, so SMT_CMD carries the agent.
## All coverage is written to cov/junits.exec. Then the language server's tests (lsp/, see
## runlsptests) run with the server JVMs they start instrumented: cov/lsp.exec, and the server's
## classes in cov/lsp-classes. The target fails if either run does.
cov-test:
	COV_CLASSES=$(COV_CLASSES) COV= bash ./runjunits; status=$$?; \
	COV= bash ./runlsptests || { [ $$status -ne 0 ] || status=1; }; exit $$status

## Like cov-test, but split by test case: each JUnit test's coverage (including that of any
## child JVM it spawns) goes to its own cov/by-test/<TestClass>.<method>.exec, with
## cov/by-test/index.tsv mapping each file back to its test (class, JUnit display name,
## PASS/FAIL/SKIP, wall-clock ms). Whatever runs outside any test (class init,
## @Parameters, @BeforeClass) goes to cov/by-test/_outside-tests.exec. See
## PerTestCoverageListener.java and setup-coverage for the mechanism. cov-test and
## cov/junits.exec are untouched. The directory is cleared first: per-test files are
## appended to during a run, so stale ones from an earlier run would silently mix in.
## The language server's tests follow (runlsptests), one class at a time, each test with its own
## file and index row, as for the main suite. The analysis (cov-analyze-by-test) then runs on the
## result, even if some tests failed; the target still fails if the tests did.
cov-test-by-test:
	rm -rf cov/by-test
	COV_CLASSES=$(COV_CLASSES) COV= COV_BY_TEST= bash ./runjunits; status=$$?; \
	COV= COV_BY_TEST= bash ./runlsptests || { [ $$status -ne 0 ] || status=1; }; \
	$(MAKE) cov-analyze-by-test COV_CLASSES=$(COV_CLASSES); exit $$status

## coverage-analyzer (~/projects/jacoco/coverage-analyzer): finds tests that add nothing to
## coverage -- empty, duplicate and subsumed tests, and a minimum-run-time set of tests that
## covers everything the suite covers. Its classpath is its own jar plus the org.jacoco.core
## and ASM jars that ../jacoco's `make copy` vendors into jacoco/lib alongside
## jacocoagent.jar: the very JaCoCo build that recorded the data. That matters here -- the
## customized agent places probes differently from stock JaCoCo, and the analyzer maps
## probes back to source lines by re-deriving that layout from the class files.
COV_ANALYZER_JARS := coverage-analyzer org.jacoco.core asm asm-commons asm-tree
ifeq ($(OS),Windows_NT)
  COV_CP_SEP := ;
else
  COV_CP_SEP := :
endif
COV_EMPTY :=
COV_SPACE := $(COV_EMPTY) $(COV_EMPTY)
COV_ANALYZER_CP := $(subst $(COV_SPACE),$(COV_CP_SEP),$(patsubst %,jacoco/lib/%.jar,$(COV_ANALYZER_JARS)))
## jSMTLIB's own classes only: not the test harness, and not JUnit/Hamcrest, which the agent
## instruments too. Skipped tests are left out. --variants merges the per-solver runs of each
## FileTests/LogicTests case (checkFile["<solver>","<file>"], testLogic["<solver>","<version>"])
## into one unit by dropping the solver parameter: they run the same jSMTLIB code against a
## different external solver, so the analysis is about test cases, not solver runs. ($$ is a
## literal $ in make.) Override to analyze differently, e.g.
##   make cov-analyze-by-test COV_ANALYZER_ARGS="--include 'org.smtlib.**' --granularity line"
COV_ANALYZER_ARGS ?= --include 'org.smtlib.**' --exclude 'org.smtlib.test.**' --exclude 'org.smtlib.lsp.test.**' \
	--exclude-status SKIP \
	--variants '^((?:checkFile|testLogic)\[)"[^"]*",(.*)$$'

## Analyze the data from the last cov-test-by-test run (without re-running the tests):
## summary to the terminal and cov/by-test-report.txt, full results as CSV files in
## cov/by-test-report/. --strip removes this directory's absolute path, which ScriptTests'
## and FileTests' display names carry, from the test names in the report.
cov-analyze-by-test:
	set -o pipefail; java -cp "$(COV_ANALYZER_CP)" com.sigillogic.coverage.analyzer.Main \
		--index cov/by-test/index.tsv --classfiles $(COV_CLASSES) $(LSP_COV_CLASSFILES) --strip "$(CURDIR)/" \
		$(COV_ANALYZER_ARGS) --out cov/by-test-report | tee cov/by-test-report.txt

## Merge every per-test file back into one data set and report it, exactly like
## cov-report does for cov-test -- a check that splitting lost nothing: its totals should
## match cov-report's for the same code and SMT_TEST_SOLVERS.
## A full run's ~17000 files are too many for one command line, so they are merged in batches
## into part files in a temporary directory, which are then merged. The result is written to a
## new file and moved into place: jacococli merge appends to an existing destfile.
cov-report-by-test: cov/report-classes
	parts=$$(mktemp -d) && \
	(cd cov/by-test && find . -maxdepth 1 -name '*.exec' -print0 | PARTS=$$parts xargs -0 -n 1000 sh -c \
		'java -jar "$$0" merge --quiet "$$@" --destfile "$$(mktemp "$$PARTS/part-XXXXXX")"' \
		$(CURDIR)/jacoco/lib/jacococli.jar) && \
	java -jar jacoco/lib/jacococli.jar merge --quiet $$parts/part-* --destfile $$parts/merged.exec && \
	mv -f $$parts/merged.exec cov/by-test-merged.exec
	java -jar jacoco/lib/jacococli.jar report cov/by-test-merged.exec \
		--classfiles $(COV_CLASSES) $(LSP_COV_CLASSFILES) \
		--classfiles cov/report-classes \
		--sourcefiles ../SMT/src $(LSP_COV_SOURCEFILES) \
		--sourcefiles src \
		--html cov/html-by-test \
		--xml cov/coverage-by-test.xml

## Analyzes the data of a build.yml run with coverage=by-test (its analyze-by-test job)
## as one suite across all platforms: CI_BY_TEST_DIR holds each platform's coverage-<label>
## artifact and, in jar/, the jSMTLIB.jar that run tested. Writes index.tsv, report.txt and
## report/*.csv (as cov-analyze-by-test), and a line/branch report of all platforms' merged
## coverage (merged.exec, html/, coverage.xml), all in CI_BY_TEST_DIR. That job runs it;
## to rerun on a downloaded coverage-by-test-<run id> artifact, point CI_BY_TEST_DIR at it.
## A platform's ~11000 files are too many for one command line, so they are merged in batches
## into part files (in a temporary directory), which are then merged. Every merge writes a new
## file, moved into place afterwards: jacococli merge appends to an existing destfile, and it
## copies every session record, so a rerun or a merge with its own output would grow the file.
CI_BY_TEST_DIR ?= cov/ci-by-test
CI_BY_TEST_JAR ?= $(CI_BY_TEST_DIR)/jar/jSMTLIB.jar
cov-analyze-ci-by-test:
	bash ./cov-combine-by-test $(CI_BY_TEST_DIR)
	set -o pipefail; java -cp "$(COV_ANALYZER_CP)" com.sigillogic.coverage.analyzer.Main \
		--index $(CI_BY_TEST_DIR)/index.tsv --classfiles $(CI_BY_TEST_JAR) $(CI_LSP_COV_CLASSFILES) \
		$(COV_ANALYZER_ARGS) --out $(CI_BY_TEST_DIR)/report | tee $(CI_BY_TEST_DIR)/report.txt
	for d in $(CI_BY_TEST_DIR)/coverage-*/cov/by-test; do \
		parts=$$(mktemp -d) && \
		(cd $$d && find . -maxdepth 1 -name '*.exec' -print0 | PARTS=$$parts xargs -0 -n 1000 sh -c \
			'java -jar "$$0" merge --quiet "$$@" --destfile "$$(mktemp "$$PARTS/part-XXXXXX")"' \
			$(CURDIR)/jacoco/lib/jacococli.jar) && \
		java -jar jacoco/lib/jacococli.jar merge --quiet $$parts/part-* --destfile $$parts/merged.exec && \
		mv -f $$parts/merged.exec $$d/../by-test-merged.exec || exit 1; \
	done
	parts=$$(mktemp -d) && \
	java -jar jacoco/lib/jacococli.jar merge --quiet $(CI_BY_TEST_DIR)/coverage-*/cov/by-test-merged.exec \
		--destfile $$parts/merged.exec && \
	mv -f $$parts/merged.exec $(CI_BY_TEST_DIR)/merged.exec
	java -jar jacoco/lib/jacococli.jar report $(CI_BY_TEST_DIR)/merged.exec \
		--classfiles $(CI_BY_TEST_JAR) $(CI_LSP_COV_CLASSFILES) \
		--sourcefiles ../SMT/src $(LSP_COV_SOURCEFILES) \
		--html $(CI_BY_TEST_DIR)/html \
		--xml $(CI_BY_TEST_DIR)/coverage.xml

## The language server's classes (org.smtlib.lsp), when runlsptests has run with coverage: in this
## directory's cov/lsp-classes, or, for a CI run's data, in a platform's artifact (they are the same
## on every platform). Expanded when a recipe runs, so after the tests that write them.
LSP_COV_CLASSFILES = $(if $(wildcard cov/lsp-classes),--classfiles cov/lsp-classes)
CI_LSP_COV_CLASSFILES = $(addprefix --classfiles ,$(firstword $(wildcard $(CI_BY_TEST_DIR)/coverage-*/cov/lsp-classes)))
LSP_COV_SOURCEFILES = --sourcefiles ../SMTlsp/src

## The helper processes that tests launch as stand-in solvers run in their own JVMs, without
## the JaCoCo agent, so they would always show 0%; reports leave them out by reading the test
## classes from a copy without them (jacococli report has no exclude option).
COV_FIXTURES = StubSolver EchoProcess FlatAnswerProcess NonSmtlibErrorProcess LateCommentProcess
COV_FIXTURE_EXCLUDES = $(foreach c,$(COV_FIXTURES),--exclude 'org/smtlib/test/$(c).class' --exclude 'org/smtlib/test/$(c)$$*.class')

cov/report-classes: FORCE
	rm -rf cov/report-classes
	mkdir -p cov/report-classes
	tar -C bin -cf - $(COV_FIXTURE_EXCLUDES) . | tar -C cov/report-classes -xf -

FORCE:

## Remove collected coverage data
cov-clean:
	rm -rf cov

## Generate HTML + XML coverage report from the single exec file produced by cov-test.
## Two --classfiles/--sourcefiles pairs, not one: $(COV_CLASSES) covers org.smtlib itself,
## and the test classes (bin less COV_FIXTURES)/src cover org.smtlib.test/org.smtlib.test.bugs (the JUnit test harness --
## FileTests, LogicTests, etc. -- compiled by cov-test's own runjunits into bin/) --
## jacococli accepts each option repeated, unioning every location given. Test-harness
## code is exercised by the very tests being measured and is worth the same coverage
## visibility as anything under SMT/src (e.g. a change to FileTests/LogicTests should
## show up here too, not just in whether the suite as a whole still passes).
cov-report: cov/report-classes
	java -jar jacoco/lib/jacococli.jar report cov/junits.exec $(wildcard cov/lsp.exec) \
		--classfiles $(COV_CLASSES) $(LSP_COV_CLASSFILES) \
		--classfiles cov/report-classes \
		--sourcefiles ../SMT/src $(LSP_COV_SOURCEFILES) \
		--sourcefiles src \
		--html cov/html \
		--xml cov/coverage.xml

## Open the HTML coverage report in the default browser
cov-show:
	open cov/html/index.html

cov-all:
	-$(MAKE) cov-clean cov-test
	-$(MAKE) cov-report cov-show

## Branch that ci-cov dispatches against; defaults to the repo's main branch. ci-cov-dev
## overrides this to 'dev' (for its own recipe and, per GNU Make's target-specific
## variable propagation, for ci-cov's recipe too when run as ci-cov-dev's prerequisite).
CI_BRANCH ?= master

## Override for the workflow_dispatch 'solvers' input (see .github/workflows/build.yml).
## Defaults to the same full solver list as SMT_TEST_SOLVERS above (spelled out here,
## rather than left blank, so the dispatched run and the "Dispatching..." echo both show
## explicitly what's being tested instead of relying on blank-means-default indirection).
CI_SOLVERS ?= $(SMT_TEST_SOLVERS)

## Launch a workflow_dispatch run of build.yml with coverage=true (see
## .github/actions/jsmtlib-test/action.yml), wait for it to finish, then download every
## per-leg coverage-<label> artifact it produces into cov/ci/. CI itself uploads one
## artifact per matrix leg (macos-arm64, macos-15-x86_64, ubuntu, ubuntu-arm64, windows),
## not a single merged one -- but each leg's raw cov/ci/coverage-<label>/junits.exec is
## then merged HERE, client-side, via jacococli's own merge command, into one
## cov/ci/merged.exec and a single consolidated cov/ci/html/coverage.xml report covering
## every platform's combined coverage -- since each platform exercises different
## solver-adapter code paths (isWindows/isMac branches, per-platform solver availability,
## etc.), a merged view is more useful than 5 separate reports to cross-reference by hand.
## The report step needs --classfiles that exactly match what produced the .exec data
## (JaCoCo compares a class-structure ID and otherwise reports it as uncovered, or not at
## all) -- so this downloads the same jsmtlib-release-<run_id> jar CI built and
## instrumented for this run and reports against that, rather than $(COV_CLASSES)'s local
## build, which has no guaranteed relationship to what actually ran on CI (issue #122: a
## stale/incrementally-built local jar showed long-deleted classes in the report). The
## compiled org.smtlib.test/org.smtlib.test.bugs classes (the JUnit test harness itself --
## FileTests, LogicTests, etc. -- also worth coverage visibility, same as cov-report's
## local --classfiles bin) get the same treatment: each coverage-<label> artifact now also
## carries its own bin/, and any one of them is added alongside the jar (they're expected
## to be identical across platforms, being plain Java bytecode from the same commit).
## Requires the gh CLI, authenticated against this repo (gh auth status).
## Override the dispatched branch or solver list on the command line, e.g.:
##   make ci-cov CI_BRANCH=dev CI_SOLVERS="test cvc5-1.3.2"
## (or just `make ci-cov-dev` -- see below).
## `gh workflow run` doesn't hand back a run id, and GitHub takes a few seconds to list a
## just-dispatched run -- the loop below polls `gh run list` every 5s, up to 12 times
## (~60s total), giving up if the run never shows up. NOTE: inline '#'-comments INSIDE
## this recipe's backslash-continued shell block are unsafe -- macOS's bundled GNU Make
## 3.81 strips them (backslash and all) before honouring line-continuation during real
## execution, silently truncating the whole chain (make -n does NOT reproduce this, so it
## looks fine under a dry run) -- keep recipe-body explanations up here instead.
ci-cov:
	@echo "Dispatching build.yml (coverage=true, solvers=\"$(CI_SOLVERS)\") on branch $(CI_BRANCH)..."
	@gh workflow run build.yml --ref $(CI_BRANCH) -f coverage=true -f solvers="$(CI_SOLVERS)"
	@sleep 5; \
	run_id=""; \
	for i in $$(seq 1 12); do \
		run_id=$$(gh run list --workflow build.yml --branch $(CI_BRANCH) --limit 10 --json databaseId,event --jq '[.[] | select(.event=="workflow_dispatch")][0].databaseId'); \
		[ -n "$$run_id" ] && break; \
		sleep 5; \
	done; \
	if [ -z "$$run_id" ]; then echo "ERROR: could not find the dispatched run"; exit 1; fi; \
	echo "Watching run $$run_id..."; \
	prev=""; \
	while :; do \
		info=$$(gh run view "$$run_id" --json status,conclusion,jobs); \
		rstatus=$$(echo "$$info" | jq -r '.status'); \
		line=$$(echo "$$info" | jq -r '.jobs[] | select(.name | startswith("test ")) | "  \(.name): \(if .status == "completed" then .conclusion else .status end)"'); \
		if [ "$$line" != "$$prev" ]; then echo "$$line"; prev="$$line"; fi; \
		[ "$$rstatus" = "completed" ] && break; \
		sleep 10; \
	done; \
	conclusion=$$(echo "$$info" | jq -r '.conclusion'); \
	echo "Run finished: $$conclusion"; \
	[ "$$conclusion" = "success" ] && status=0 || status=1; \
	echo "Downloading coverage artifacts to cov/ci/..."; \
	rm -rf cov/ci; mkdir -p cov/ci; \
	gh run download "$$run_id" -p 'coverage-*' -D cov/ci; \
	echo "Downloading the jSMTLIB.jar CI built and instrumented for this run..."; \
	gh run download "$$run_id" -n "jsmtlib-release-$$run_id" -D cov/ci/jar; \
	execs=$$(find cov/ci -name junits.exec -o -name lsp.exec); \
	classjar=$$(find cov/ci/jar -name jSMTLIB.jar | head -1); \
	testbin=$$(find cov/ci -type d -name bin | head -1); \
	if [ -z "$$execs" ]; then \
		echo "WARNING: no junits.exec files found in the downloaded artifacts -- skipping merge"; \
	elif [ -z "$$classjar" ]; then \
		echo "WARNING: could not download this run's jSMTLIB.jar (jsmtlib-release-$$run_id) -- skipping merge"; \
	else \
		echo "Merging $$(echo "$$execs" | wc -l | tr -d ' ') per-platform .exec files into one report..."; \
		java -jar jacoco/lib/jacococli.jar merge $$execs --destfile cov/ci/merged.exec; \
		classfiles_args="--classfiles $$classjar"; \
		sourcefiles_args="--sourcefiles ../SMT/src --sourcefiles ../SMTlsp/src"; \
		lspclasses=$$(find cov/ci -type d -name lsp-classes | head -1); \
		if [ -n "$$lspclasses" ]; then classfiles_args="$$classfiles_args --classfiles $$lspclasses"; fi; \
		if [ -n "$$testbin" ]; then \
			rm -rf cov/ci/report-classes; mkdir -p cov/ci/report-classes; \
			tar -C "$$testbin" -cf - $(COV_FIXTURE_EXCLUDES) . | tar -C cov/ci/report-classes -xf -; \
			classfiles_args="$$classfiles_args --classfiles cov/ci/report-classes"; \
			sourcefiles_args="$$sourcefiles_args --sourcefiles src"; \
		else \
			echo "WARNING: no compiled org.smtlib.test bin/ found in the downloaded artifacts -- report will omit test-harness coverage"; \
		fi; \
		java -jar jacoco/lib/jacococli.jar report cov/ci/merged.exec \
			$$classfiles_args \
			$$sourcefiles_args \
			--html cov/ci/html \
			--xml cov/ci/coverage.xml; \
		echo "Consolidated report: cov/ci/html/index.html"; \
	fi; \
	exit $$status

## Same as ci-cov, but against the dev branch instead of the main branch.
ci-cov-dev: CI_BRANCH := dev
ci-cov-dev: ci-cov
