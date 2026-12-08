## Machine-specific settings: ../include.mk, a gitignored file (usually a symlink to a file shared
## by several projects), read if present (see CONTRIBUTING.md). Variables used from it:
##   CODEQL - the CodeQL command for 'make codeql' (default: codeql on the PATH)
-include $(dir $(lastword $(MAKEFILE_LIST)))../include.mk

.PHONY: build release test clean javadoc codeql docs

build:
	./buildRelease

release:
	./buildRelease

## buildRelease holds .buildRelease.lock (a mkdir-based lock, see that script) for its
## whole run. Refuse to clean out from under it -- rm -rf temp/ mid-build would corrupt
## whatever buildRelease is currently compiling/assembling into that same directory.
clean:
	@if [ -d .buildRelease.lock ]; then \
		echo "ERROR: a ./buildRelease build is currently in progress (.buildRelease.lock exists) -- refusing to clean while it's running."; \
		exit 1; \
	fi
	rm -rf bin/ doc/ temp/
	rm -f jSMTLIB.jar jSMTLIB-sources.jar jSMTLIB-javadoc.jar jSMTLIB.tar.gz
	rm -f src/org/smtlib/resources/version.properties

test:
	$(MAKE) -C ../SMTTests test

JAVADOC = $(if $(JAVA_HOME),$(JAVA_HOME)/bin/javadoc,javadoc)
JAR = $(if $(JAVA_HOME),$(JAVA_HOME)/bin/jar,jar)

## The API documentation, in doc/ and as jSMTLIB-javadoc.jar (attached to each release)
javadoc:
	mkdir -p doc
	$(JAVADOC) -d doc \
	    -protected -author -version -use -splitindex \
	    -source 21 -sourcepath src \
	    -Xdoclint:all,-missing \
	    -doctitle "jSMTLIB API documentation" \
	    -subpackages org.smtlib \
	    src/APIExample.java
	$(JAR) cf jSMTLIB-javadoc.jar -C doc .

## The PDFs of the SMT-LIB tutorial and the User Guide, from docs/ (needs pdflatex; see docs/Makefile)
docs:
	$(MAKE) -C docs

## CodeQL's security and code-quality queries on jSMTLIB, run locally (see codeql-local); needs the
## CodeQL CLI on the PATH or CODEQL=<path to codeql>, and python3
CODEQL ?= codeql

codeql:
	CODEQL="$(CODEQL)" ./codeql-local
