mkfile_path := $(abspath $(lastword $(MAKEFILE_LIST)))
mkfile_dir  := $(dir $(mkfile_path))
TESTROOT    := $(patsubst %/,%,$(mkfile_dir))

## Sibling project roots
LSPROOT     := $(TESTROOT)/../../SMTlsp
SMTROOT     := $(TESTROOT)/../../SMT

SMTLIB_JAR  := $(SMTROOT)/jSMTLIB.jar
LSP_JAR     := $(LSPROOT)/build/smtlib-lsp.jar
LSP_SRCS    := $(shell find $(LSPROOT)/src -name '*.java')

## LSP4J + Gson (same versions as SMTlsp/Makefile)
LSPLIBS       := $(LSPROOT)/libs
LSP4J_CP      := $(LSPLIBS)/org.eclipse.lsp4j-1.0.0.jar:$(LSPLIBS)/org.eclipse.lsp4j.jsonrpc-1.0.0.jar:$(LSPLIBS)/gson-2.11.0.jar

## JUnit 4 (downloaded on first build)
LIBS          := $(TESTROOT)/libs
JUNIT_JAR     := $(LIBS)/junit-4.13.2.jar
HAMCREST_JAR  := $(LIBS)/hamcrest-core-1.3.jar
JUNIT_CP      := $(JUNIT_JAR):$(HAMCREST_JAR)

## Solver executables for the tests that run a real solver (skipped where absent); CI may set it
ifndef SMT_SOLVER_DIR
  SMT_SOLVER_DIR := $(shell cd $(TESTROOT)/.. && . ./setup >/dev/null 2>&1 && cd "$$SMT_SOLVER_DIR" 2>/dev/null && pwd)
endif
export SMT_SOLVER_DIR

JAVAC := javac
JAVA  := java

## Build output
CLASSES    := $(TESTROOT)/build/classes
RESULT_DIR := $(TESTROOT)/build/results

## Source trees: infrastructure in src/, test cases in test/
INFRA_SRCS := $(shell find $(TESTROOT)/src  -name '*.java')
TEST_SRCS  := $(shell find $(TESTROOT)/test -name '*.java')
## The main suite's runner, for its progress log and leak check (#257)
RUNNER_SRCS := $(addprefix $(TESTROOT)/../src/org/smtlib/test/,RunAll.java LoggingRunListener.java LeakCheckListener.java PerTestCoverageListener.java)

## All test classes — each runs in its own JVM for isolation.
TEST_CLASSES := \
  LauncherTest \
  InitializeTest \
  CheckingTest \
  RunSolverTest \
  GoldenTest \
  DiagnosticsTest \
  DocumentSymbolTest \
  WorkspaceSymbolTest \
  HoverTest \
  DocumentLifecycleTest \
  DebouncingTest

LOG_FILES := $(patsubst %,$(RESULT_DIR)/%.log,$(TEST_CLASSES))

.PHONY: all compile libs run-tests run-tests-seq _run-logs clean .FORCE

all: run-tests

## Fetch JUnit and Hamcrest from Maven Central into libs/ if absent, checking each SHA-256 (libs.sha256)
libs:
	bash $(LSPROOT)/fetch-jars $(LIBS) $(TESTROOT)/libs.sha256

## Build the LSP server jar (which contains jSMTLIB) when it is older than its sources or the jSMTLIB jar
$(LSP_JAR): $(LSP_SRCS) $(SMTLIB_JAR)
	$(MAKE) -C $(LSPROOT) jar

## Compile test infrastructure and test cases
compile: libs $(LSP_JAR)
	@mkdir -p $(CLASSES)
	$(JAVAC) \
	    -cp $(LSP4J_CP):$(JUNIT_CP) \
	    -d $(CLASSES) \
	    $(INFRA_SRCS) $(TEST_SRCS) $(RUNNER_SRCS)

## Sentinel used by per-class log targets
$(RESULT_DIR)/.compiled: compile
	@mkdir -p $(RESULT_DIR)
	@touch $@

## Per-class pattern rule — one JVM per test class.
## With coverage (../runlsptests sources ../setup-coverage), the server JVMs the tests start get COV_AGENT
## through lsp.server.javaagent (see ProtocolTestBase.coverageAgent); per test, the test JVM also gets
## COV_MAIN_AGENT, which PerTestCoverageListener needs, and its index rows join the main suite's in cov/by-test.
$(RESULT_DIR)/%.log: $(RESULT_DIR)/.compiled
	@echo "[TEST] $*"
	@_start=$$(date +%s); \
	if ( $(JAVA) $${COV_MAIN_AGENT:+"$$COV_MAIN_AGENT"} $${COV_AGENT:+"-Dlsp.server.javaagent=$$COV_AGENT"} \
	      -cp "$(CLASSES):$(LSP4J_CP):$(JUNIT_CP)" \
	      -Dlsp.server.classpath="$(LSP_JAR)" \
	      -Dlsp.tests.dir="$(TESTROOT)/tests" \
	      org.smtlib.test.RunAll $(RESULT_DIR)/junit-logs/$* \
	      org.smtlib.lsp.test.$* \
	  ) > $@ 2>&1; \
	then \
	  _elapsed=$$(( $$(date +%s) - _start )); \
	  grep -E "^OK|Tests run" $@ | tail -1 | sed "s/^/[PASS] $* ($${_elapsed}s): /"; \
	else \
	  _elapsed=$$(( $$(date +%s) - _start )); \
	  echo "[FAIL] $* ($${_elapsed}s) — log: $@"; \
	  cat $@; \
	  exit 1; \
	fi

## Run all test classes in parallel (default: 4 concurrent JVMs)
JOBS ?= 4

_run-logs: $(LOG_FILES)

run-tests: $(RESULT_DIR)/.compiled
	@$(MAKE) --no-print-directory -j$(JOBS) _run-logs
	@echo "All LSP tests passed."

## Sequential run — useful for debugging
run-tests-seq: $(RESULT_DIR)/.compiled
	@rm -f $(LOG_FILES)
	@$(MAKE) --no-print-directory -j1 _run-logs
	@echo "All LSP tests passed (sequential)."

## Run a single test: make test-DiagnosticsTest
test-%: .FORCE $(RESULT_DIR)/.compiled
	@$(MAKE) --no-print-directory -B $(RESULT_DIR)/$*.log

clean: .FORCE
	rm -rf $(TESTROOT)/build

.FORCE:
