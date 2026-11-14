mkfile_path := $(abspath $(lastword $(MAKEFILE_LIST)))
mkfile_dir  := $(dir $(mkfile_path))
LSPROOT     := $(patsubst %/,%,$(mkfile_dir))

## jSMTLIB jar — built by the sibling SMT project
SMTROOT    := $(LSPROOT)/../SMT
SMTLIB_JAR := $(SMTROOT)/jSMTLIB.jar

## Use the system javac/jar (no custom JDK needed for jSMTLIB)
JAVAC := javac
JAR   := jar

## Compiler warnings fail the build only if JSMTLIB_WERROR is set (e.g. make JSMTLIB_WERROR=1), as in SMT/buildRelease
WERROR := $(if $(JSMTLIB_WERROR),-Werror)

## LSP4J jars (downloaded into libs/ on first build)
LIBS          := $(LSPROOT)/libs
LSP4J_JAR     := $(LIBS)/org.eclipse.lsp4j-1.0.0.jar
LSP4J_RPC_JAR := $(LIBS)/org.eclipse.lsp4j.jsonrpc-1.0.0.jar
GSON_JAR      := $(LIBS)/gson-2.11.0.jar
LSP4J_CP      := $(LSP4J_JAR):$(LSP4J_RPC_JAR):$(GSON_JAR)


## Build output
CLASSES := $(LSPROOT)/build/classes
JARFILE := $(LSPROOT)/build/smtlib-lsp.jar

## All Java source files (exclude module-info.java — Eclipse artifact)
JAVASRC := $(shell find $(LSPROOT)/src -name '*.java' ! -name 'module-info.java')

.PHONY: all jar compile libs clean .FORCE

all: jar

## Fetch LSP4J and Gson from Maven Central into libs/ if absent, checking each SHA-256 (libs.sha256)
libs:
	bash $(LSPROOT)/fetch-jars $(LIBS) $(LSPROOT)/libs.sha256

## Compile the LSP server
compile: libs
	@mkdir -p $(CLASSES)
	$(JAVAC) -Xlint:all $(WERROR) \
	    -cp $(SMTLIB_JAR):$(LSP4J_CP) \
	    -d $(CLASSES) \
	    $(JAVASRC)

## Package the server and everything it needs (jSMTLIB, LSP4J, Gson) into one runnable jar.
## Each dependency's manifest, signature and module-info are dropped; its license files go to
## META-INF/licenses/<dependency>/, beside THIRD-PARTY-NOTICES.txt. The stage is build/stage.
jar: compile
	cd $(LSPROOT) && rm -rf build/stage && mkdir -p build/stage/META-INF/licenses
	cd $(LSPROOT)/build/stage && $(JAR) xf $(LSP4J_JAR) && mkdir -p META-INF/licenses/lsp4j \
	    && mv about.html META-INF/licenses/lsp4j/ && rm -f META-INF/MANIFEST.MF META-INF/ECLIPSE_.SF META-INF/ECLIPSE_.RSA
	cd $(LSPROOT)/build/stage && $(JAR) xf $(LSP4J_RPC_JAR) && mkdir -p META-INF/licenses/lsp4j.jsonrpc \
	    && mv about.html META-INF/licenses/lsp4j.jsonrpc/ && rm -f META-INF/MANIFEST.MF META-INF/ECLIPSE_.SF META-INF/ECLIPSE_.RSA
	cd $(LSPROOT)/build/stage && $(JAR) xf $(GSON_JAR) && rm -f META-INF/MANIFEST.MF \
	    && rm -rf META-INF/versions META-INF/proguard META-INF/maven
	cd $(LSPROOT)/build/stage && $(JAR) xf $(SMTLIB_JAR) && mkdir -p META-INF/licenses/jSMTLIB \
	    && mv META-INF/LICENSE META-INF/licenses/jSMTLIB/ && rm -f META-INF/MANIFEST.MF
	cp -R $(CLASSES)/. $(LSPROOT)/build/stage/
	cp $(LSPROOT)/THIRD-PARTY-NOTICES.txt $(LSPROOT)/build/stage/META-INF/
	$(JAR) --create --file=$(JARFILE) \
	       --main-class=org.smtlib.lsp.ServerLauncher \
	       -C $(LSPROOT)/build/stage .

clean: .FORCE
	rm -rf $(LSPROOT)/build

.FORCE:
