package org.smtlib.lsp;

import org.eclipse.lsp4j.*;
import org.eclipse.lsp4j.jsonrpc.ResponseErrorException;
import org.eclipse.lsp4j.jsonrpc.messages.Either;
import org.eclipse.lsp4j.jsonrpc.messages.Either3;
import org.eclipse.lsp4j.jsonrpc.messages.ResponseError;
import org.eclipse.lsp4j.jsonrpc.messages.ResponseErrorCode;
import org.eclipse.lsp4j.services.LanguageClient;
import org.eclipse.lsp4j.services.TextDocumentService;
import org.smtlib.ICommand;
import org.smtlib.IPos;

import java.io.IOException;
import java.net.URI;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.Executors;
import java.util.concurrent.ScheduledExecutorService;
import java.util.concurrent.ScheduledFuture;
import java.util.concurrent.TimeUnit;

/**
 * Handles text document lifecycle for SMT-LIB files.
 *
 * On open/change/save, the document is (re)parsed and diagnostics are published.
 * Document symbols, workspace symbols, hover and code lenses are derived from the parsed AST.
 * Solver runs ({@link Runs}) add their errors to the diagnostics and their check-sat answers to
 * the code lenses, until the document next changes.
 *
 * Changes are debounced by {@value #DEBOUNCE_MS} ms so rapid edits don't
 * trigger unnecessary re-parses.
 */
public final class SMTTextDocumentService implements TextDocumentService {

    private static final long DEBOUNCE_MS = 300;

    private final ConcurrentHashMap<String, ParsedDocument> documents = new ConcurrentHashMap<>();
    private final ConcurrentHashMap<String, ScheduledFuture<?>> pending  = new ConcurrentHashMap<>();
    private final ScheduledExecutorService executor =
            Executors.newSingleThreadScheduledExecutor(r -> {
                var t = new Thread(r, "smtlib-lsp-parser");
                t.setDaemon(true);
                return t;
            });

    private final ServerConfiguration configuration;

    /** The latest text of each open document */
    private final ConcurrentHashMap<String, String> texts = new ConcurrentHashMap<>();
    private final Runs runs;
    private final Explore explore;

    private volatile LanguageClient client;

    public SMTTextDocumentService(ServerConfiguration configuration) {
        this.configuration = configuration;
        this.runs = new Runs(configuration, this);
        this.explore = new Explore(this, runs.executor());
    }

    public void connect(LanguageClient client) {
        this.client = client;
        runs.connect(client);
    }

    /** Exploring the results of the documents' sessions */
    Explore explore() {
        return explore;
    }

    /** The solver runs of the documents */
    Runs runs() {
        return runs;
    }

    /** The latest text of the open document, or null if it is not open */
    String text(String uri) {
        return texts.get(uri);
    }

    /** The document as last parsed, or null if it is not open */
    ParsedDocument parsed(String uri) {
        return documents.get(uri);
    }

    /** The text parsed as the document's (unchecked), under the configuration */
    ParsedDocument parse(String uri, String text) {
        ParsedDocument doc = documents.get(uri);
        if (doc != null && doc.text().equals(text)) return doc;
        try {
            return DocumentParser.parse(uri, text, configuration.args(List.of()), List.of());
        } catch (ServerConfiguration.ConfigurationException e) {
            throw new IllegalStateException(e);   // the configuration was checked when it was set
        }
    }

    /** The number of check-sat commands in the document's text */
    int queryCount(String uri, String text) {
        ParsedDocument doc = documents.get(uri);
        List<ICommand> commands;
        if (doc != null && doc.text().equals(text)) {
            commands = doc.commands();
        } else {
            try {
                commands = DocumentParser.parse(uri, text, configuration.args(List.of()), List.of()).commands();
            } catch (ServerConfiguration.ConfigurationException e) {
                return 0;   // the configuration was checked when it was set
            }
        }
        return (int) commands.stream().filter(SolverRunner::isCheckSat).count();
    }

    /** Checks every open document again (after a configuration change) */
    void recheckAll() {
        texts.forEach(this::scheduleReparse);
    }

    // -----------------------------------------------------------------------
    // Text document notifications
    // -----------------------------------------------------------------------

    @Override
    public void didOpen(DidOpenTextDocumentParams params) {
        String uri  = params.getTextDocument().getUri();
        String text = params.getTextDocument().getText();
        texts.put(uri, text);
        scheduleReparse(uri, text);
    }

    @Override
    public void didChange(DidChangeTextDocumentParams params) {
        String uri = params.getTextDocument().getUri();
        var changes = params.getContentChanges();
        if (changes == null || changes.isEmpty()) return;
        // Full sync: last change entry contains the full document text.
        String text = changes.get(changes.size() - 1).getText();
        texts.put(uri, text);
        runs.forget(uri);
        scheduleReparse(uri, text);
    }

    @Override
    public void didSave(DidSaveTextDocumentParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument cached = documents.get(uri);
        if (cached != null) {
            // Save doesn't provide new text in Full sync; reparse cached text to
            // ensure any save-hook transformations are reflected.
            scheduleReparse(uri, cached.text());
        }
    }

    @Override
    public void didClose(DidCloseTextDocumentParams params) {
        String uri = params.getTextDocument().getUri();
        texts.remove(uri);
        documents.remove(uri);
        runs.forget(uri);
        cancelPending(uri);
        runs.cancelRun(uri);
        runs.closeSession(uri);
        // Clear diagnostics for this document.
        if (client != null)
            client.publishDiagnostics(new PublishDiagnosticsParams(uri, List.of()));
    }

    // -----------------------------------------------------------------------
    // Document symbols
    // -----------------------------------------------------------------------

    @Override
    public CompletableFuture<List<Either<SymbolInformation, DocumentSymbol>>>
            documentSymbol(DocumentSymbolParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument doc = documents.get(uri);
        List<Either<SymbolInformation, DocumentSymbol>> result = new ArrayList<>();
        if (doc != null) {
            for (DocumentSymbol ds : DocumentSymbolProvider.extractTree(doc.commands(), doc.source())) {
                result.add(Either.forRight(ds));
            }
        }
        return CompletableFuture.completedFuture(result);
    }

    // -----------------------------------------------------------------------
    // Hover
    // -----------------------------------------------------------------------

    @Override
    public CompletableFuture<Hover> hover(HoverParams params) {
        String uri = params.getTextDocument().getUri();
        Position pos = params.getPosition();
        ParsedDocument doc = documents.get(uri);
        if (doc == null || doc.source() == null) return CompletableFuture.completedFuture(null);

        ICommand found = commandAt(doc, pos);
        if (found == null) return CompletableFuture.completedFuture(null);

        org.smtlib.SMT smtForPrinting = new org.smtlib.SMT();
        String printed = smtForPrinting.smtConfig.defaultPrinter.toString(found);
        String base = symbolInfo(doc, pos) + "```smt2\n" + printed + "\n```";
        String symbol = TextPositions.symbolAt(doc.text(), TextPositions.offset(doc.text(), pos));
        if (symbol == null || !declaredConstants(doc).contains(symbol)) {
            return CompletableFuture.completedFuture(new Hover(new MarkupContent(MarkupKind.MARKDOWN, base)));
        }
        // after a sat answer, the constant's value in the model of the document's session
        return runs.modelValue(uri, symbol).thenApply(value -> {
            String md = base;
            if (value != null) {
                SolverRunner session = runs.session(uri);
                boolean changed = session != null && !doc.text().equals(session.runText());
                md += "\n\nIn the model of the last run" + (session == null ? "" : " (" + session.solverName() + ")")
                        + (changed ? ", before the document changed" : "") + ":\n```smt2\n" + value + "\n```";
            }
            return new Hover(new MarkupContent(MarkupKind.MARKDOWN, md));
        });
    }

    /** For a linked identifier at the position: its sort and where it is declared, as Markdown; else, in a
     *  term, the innermost term's sort; else "" */
    private static String symbolInfo(ParsedDocument doc, Position pos) {
        SymbolIndex.Occurrence o = doc.index().at(pos);
        if (o == null || o.declaration() == null) return termInfo(doc.index().termAt(pos));
        StringBuilder sb = new StringBuilder("`").append(o.node()).append('`');
        if (o.sort() != null) sb.append(" : `").append(o.sort()).append('`');
        Range d = doc.index().definition(o);
        if (o.node() == o.declaration()) sb.append(", declared here");
        else if (d != null) sb.append(", declared on line ").append(d.getStart().getLine() + 1);
        else sb.append(", from the logic's theories");
        return sb.append("\n\n").toString();
    }

    /** The longest term printed in full in a hover; a longer one is shown by its head */
    private static final int HOVER_TERM_WIDTH = 60;

    /** A term and its sort, as Markdown, or "" for none */
    private static String termInfo(SymbolIndex.Term t) {
        if (t == null) return "";
        String text = t.printed();
        if (text.length() > HOVER_TERM_WIDTH || text.indexOf('\n') >= 0) {
            int end = 1;
            while (end < text.length() && !Character.isWhitespace(text.charAt(end)) && text.charAt(end) != '(') end++;
            text = text.substring(0, end) + " ...)";
        }
        return "`" + text + "` : `" + t.sort() + "`\n\n";
    }

    // -----------------------------------------------------------------------
    // Navigation
    // -----------------------------------------------------------------------

    /** Multi-line commands, multi-line comments, and push/pop blocks */
    @Override
    public CompletableFuture<List<FoldingRange>> foldingRange(FoldingRangeRequestParams params) {
        ParsedDocument doc = documents.get(params.getTextDocument().getUri());
        List<FoldingRange> list = new ArrayList<>();
        if (doc != null) {
            java.util.Deque<Integer> pushes = new java.util.ArrayDeque<>();
            int previousEnd = 0;
            for (ICommand cmd : doc.commands()) {
                if (cmd.pos() == null) continue;
                addCommentFolds(doc.source(), previousEnd, cmd.pos().charStart(), list);
                previousEnd = cmd.pos().charEnd();
                Range r = PositionUtils.toRange(cmd.pos());
                int start = r.getStart().getLine();
                // a range ending at the start of a line (after a comment's line end) ends on the line before
                int end = r.getEnd().getCharacter() == 0 && r.getEnd().getLine() > start
                        ? r.getEnd().getLine() - 1 : r.getEnd().getLine();
                if (cmd instanceof ICommand.Ipush p) {
                    for (int k = 0; k < p.number().intValue(); k++) pushes.push(start);
                } else if (cmd instanceof ICommand.Ipop p) {
                    for (int k = 0; k < p.number().intValue() && !pushes.isEmpty(); k++) {
                        int from = pushes.pop();
                        if (from < end) list.add(new FoldingRange(from, end));
                    }
                }
                if (end > start) {
                    list.add(new FoldingRange(start, end));
                }
            }
            if (doc.source() != null) addCommentFolds(doc.source(), previousEnd, doc.source().chars().length(), list);
        }
        return CompletableFuture.completedFuture(list);
    }

    /** Adds a comment fold for each run of two or more whole comment lines in [from,to) of the source,
     *  which holds only white space and comments (comments are token trivia, not commands, since #92) */
    private static void addCommentFolds(/*@Nullable*/ org.smtlib.ISource source, int from, int to,
            List<FoldingRange> list) {
        if (source == null) return;
        CharSequence chars = source.chars();
        int i = from;
        // the rest of the previous command's line is not a whole comment line
        if (i > 0 && chars.charAt(i - 1) != '\n' && chars.charAt(i - 1) != '\r') {
            while (i < to && chars.charAt(i) != '\n' && chars.charAt(i) != '\r') i++;
        }
        int first = -1;
        int last = -1;
        while (i < to) {
            if (chars.charAt(i) == '\n' || chars.charAt(i) == '\r') {
                i++;
                continue;
            }
            int eol = i;
            while (eol < to && chars.charAt(eol) != '\n' && chars.charAt(eol) != '\r') eol++;
            int line = PositionUtils.toPosition(source, i).getLine();
            boolean comment = chars.subSequence(i, eol).toString().trim().startsWith(";");
            if (comment && first >= 0 && line == last + 1) {
                last = line;
            } else {
                addCommentFold(first, last, list);
                first = comment ? line : -1;
                last = line;
            }
            i = eol;
        }
        addCommentFold(first, last, list);
    }

    private static void addCommentFold(int first, int last, List<FoldingRange> list) {
        if (first < 0 || last <= first) return;
        FoldingRange f = new FoldingRange(first, last);
        f.setKind(FoldingRangeKind.Comment);
        list.add(f);
    }

    /** For each position: the token there, then each enclosing list, innermost first */
    @Override
    public CompletableFuture<List<SelectionRange>> selectionRange(SelectionRangeParams params) {
        String text = texts.get(params.getTextDocument().getUri());
        List<SelectionRange> list = new ArrayList<>();
        if (text != null) {
            org.smtlib.sexpr.ScriptText st = org.smtlib.sexpr.ScriptText.of(new org.smtlib.SMT().smtConfig, text);
            for (Position p : params.getPositions()) list.add(Selections.at(st, text, p));
        }
        return CompletableFuture.completedFuture(list);
    }

    /** The document pretty-printed, keeping its comments; no edit if it is unchanged or has a lexical error */
    @Override
    public CompletableFuture<List<? extends TextEdit>> formatting(DocumentFormattingParams params) {
        String text = texts.get(params.getTextDocument().getUri());
        if (text == null) return CompletableFuture.completedFuture(List.of());
        return CompletableFuture.completedFuture(Formatting.document(formattingConfig(), text));
    }

    /** The top-level commands the range touches, pretty-printed (see Formatting) */
    @Override
    public CompletableFuture<List<? extends TextEdit>> rangeFormatting(DocumentRangeFormattingParams params) {
        String text = texts.get(params.getTextDocument().getUri());
        if (text == null) return CompletableFuture.completedFuture(List.of());
        return CompletableFuture.completedFuture(Formatting.range(formattingConfig(), text, params.getRange()));
    }

    /** A jSMTLIB configuration under the server's arguments, for formatting */
    private org.smtlib.SMT.Configuration formattingConfig() {
        org.smtlib.SMT smt = new org.smtlib.SMT();
        try {
            ServerConfiguration.configure(smt, configuration.args(List.of()), null);
        } catch (ServerConfiguration.ConfigurationException e) {
            // not reached: the configuration was checked when it was set
        }
        return smt.smtConfig;
    }

    /** Completion at the position (see Completions) */
    @Override
    public CompletableFuture<Either<List<CompletionItem>, CompletionList>> completion(CompletionParams params) {
        String uri = params.getTextDocument().getUri();
        String text = texts.get(uri);
        if (text == null) return CompletableFuture.completedFuture(Either.forLeft(List.of()));
        org.smtlib.SMT smt = new org.smtlib.SMT();
        try {
            ServerConfiguration.configure(smt, configuration.args(List.of()), null);
        } catch (ServerConfiguration.ConfigurationException e) {
            // not reached: the configuration was checked when it was set
        }
        int offset = TextPositions.offset(text, params.getPosition());
        if (offset < 0) return CompletableFuture.completedFuture(Either.forLeft(List.of()));
        return CompletableFuture.completedFuture(Either.forLeft(
                Completions.at(smt.smtConfig, uri, text, offset, documents.get(uri))));
    }

    /** Documentation for a theory symbol offered by completion: its declarations in the theory files */
    @Override
    public CompletableFuture<CompletionItem> resolveCompletionItem(CompletionItem item) {
        Object data = item.getData();
        String uri = data instanceof com.google.gson.JsonPrimitive j && j.isString() ? j.getAsString()
                : data instanceof String str ? str : null;
        ParsedDocument doc = uri == null ? null : documents.get(uri);
        String md = doc == null ? null : doc.index().theoryDocumentation(item.getLabel());
        if (md != null) item.setDocumentation(new MarkupContent(MarkupKind.MARKDOWN, md));
        return CompletableFuture.completedFuture(item);
    }

    /** Signature help inside a function application (see SignatureHelps) */
    @Override
    public CompletableFuture<SignatureHelp> signatureHelp(SignatureHelpParams params) {
        String uri = params.getTextDocument().getUri();
        String text = texts.get(uri);
        int offset = text == null ? -1 : TextPositions.offset(text, params.getPosition());
        if (offset < 0) return CompletableFuture.completedFuture(null);
        org.smtlib.SMT smt = new org.smtlib.SMT();
        try {
            ServerConfiguration.configure(smt, configuration.args(List.of()), null);
        } catch (ServerConfiguration.ConfigurationException e) {
            // not reached: the configuration was checked when it was set
        }
        return CompletableFuture.completedFuture(SignatureHelps.at(smt.smtConfig, text, offset, documents.get(uri)));
    }

    /** Semantic tokens for the whole document (see SemanticTokensProvider) */
    @Override
    public CompletableFuture<SemanticTokens> semanticTokensFull(SemanticTokensParams params) {
        String uri = params.getTextDocument().getUri();
        String text = texts.get(uri);
        if (text == null) return CompletableFuture.completedFuture(new SemanticTokens(List.of()));
        org.smtlib.SMT smt = new org.smtlib.SMT();
        try {
            ServerConfiguration.configure(smt, configuration.args(List.of()), null);
        } catch (ServerConfiguration.ConfigurationException e) {
            // not reached: the configuration was checked when it was set
        }
        return CompletableFuture.completedFuture(SemanticTokensProvider.of(smt.smtConfig, text, documents.get(uri)));
    }

    private SymbolIndex.Occurrence occurrence(TextDocumentIdentifier id, Position p) {
        ParsedDocument doc = documents.get(id.getUri());
        return doc == null ? null : doc.index().at(p);
    }

    /** The declaration of the identifier at the position, if it is in the document */
    @Override
    public CompletableFuture<Either<List<? extends Location>, List<? extends LocationLink>>> definition(
            DefinitionParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument doc = documents.get(uri);
        SymbolIndex.Occurrence o = occurrence(params.getTextDocument(), params.getPosition());
        Range r = o == null ? null : doc.index().definition(o);
        if (r == null && o != null) inform(doc.index().definitionNote(o));
        return CompletableFuture.completedFuture(Either.forLeft(r == null ? List.of() : List.of(new Location(uri, r))));
    }

    /** The declaration of the sort of the symbol or term at the position, if it is in the document */
    @Override
    public CompletableFuture<Either<List<? extends Location>, List<? extends LocationLink>>> typeDefinition(
            TypeDefinitionParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument doc = documents.get(uri);
        SymbolIndex.SortTarget t = doc == null ? SymbolIndex.SortTarget.NONE : doc.index().typeDefinition(params.getPosition());
        Range r = t.range();
        if (r == null) inform(t.note());
        return CompletableFuture.completedFuture(Either.forLeft(r == null ? List.of() : List.of(new Location(uri, r))));
    }

    /** Shows the note, if any, as an information message (why a navigation request has no location) */
    private void inform(String note) {
        LanguageClient c = client;
        if (note != null && c != null) c.showMessage(new MessageParams(MessageType.Info, note));
    }

    /** As definition: SMT-LIB does not separate declarations from definitions */
    @Override
    public CompletableFuture<Either<List<? extends Location>, List<? extends LocationLink>>> declaration(
            DeclarationParams params) {
        DefinitionParams d = new DefinitionParams(params.getTextDocument(), params.getPosition());
        return definition(d);
    }

    /** The occurrences of what the identifier at the position names, in the document */
    @Override
    public CompletableFuture<List<? extends Location>> references(ReferenceParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument doc = documents.get(uri);
        SymbolIndex.Occurrence o = occurrence(params.getTextDocument(), params.getPosition());
        List<Location> list = new ArrayList<>();
        if (o != null) {
            boolean decl = params.getContext() == null || params.getContext().isIncludeDeclaration();
            for (Range r : doc.index().references(o, decl)) list.add(new Location(uri, r));
        }
        return CompletableFuture.completedFuture(list);
    }

    @Override
    public CompletableFuture<List<? extends DocumentHighlight>> documentHighlight(DocumentHighlightParams params) {
        ParsedDocument doc = documents.get(params.getTextDocument().getUri());
        SymbolIndex.Occurrence o = occurrence(params.getTextDocument(), params.getPosition());
        List<DocumentHighlight> list = new ArrayList<>();
        if (o != null) {
            for (Range r : doc.index().references(o, true)) list.add(new DocumentHighlight(r, DocumentHighlightKind.Text));
        }
        return CompletableFuture.completedFuture(list);
    }

    /** The range of the identifier at the position, if it names something declared in the document */
    @Override
    public CompletableFuture<Either3<Range, PrepareRenameResult, PrepareRenameDefaultBehavior>> prepareRename(
            PrepareRenameParams params) {
        ParsedDocument doc = documents.get(params.getTextDocument().getUri());
        SymbolIndex.Occurrence o = occurrence(params.getTextDocument(), params.getPosition());
        if (o == null || !doc.index().inDocument(o.declaration())) {
            return CompletableFuture.failedFuture(new ResponseErrorException(new ResponseError(
                    ResponseErrorCode.InvalidRequest, "Only a symbol declared in this document can be renamed", null)));
        }
        return CompletableFuture.completedFuture(Either3.forSecond(new PrepareRenameResult(o.range(), o.node().toString())));
    }

    /** Renames every occurrence of what the identifier at the position names; the new name must be a
     *  symbol that is not a reserved word */
    @Override
    public CompletableFuture<WorkspaceEdit> rename(RenameParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument doc = documents.get(uri);
        SymbolIndex.Occurrence o = occurrence(params.getTextDocument(), params.getPosition());
        if (o == null || !doc.index().inDocument(o.declaration())) {
            return CompletableFuture.failedFuture(new ResponseErrorException(new ResponseError(
                    ResponseErrorCode.InvalidRequest, "Only a symbol declared in this document can be renamed", null)));
        }
        String name = params.getNewName();
        String problem = symbolProblem(name);
        if (problem != null) {
            return CompletableFuture.failedFuture(new ResponseErrorException(new ResponseError(
                    ResponseErrorCode.InvalidParams, problem, null)));
        }
        List<TextEdit> edits = new ArrayList<>();
        for (Range r : doc.index().references(o, true)) edits.add(new TextEdit(r, name));
        return CompletableFuture.completedFuture(new WorkspaceEdit(Map.of(uri, edits)));
    }

    /** Why the text is not a usable new name for a symbol, or null if it is */
    static String symbolProblem(String name) {
        org.smtlib.SMT.Configuration c = new org.smtlib.SMT().smtConfig;
        boolean simple = name.matches("[a-zA-Z~!@$%^&*_+=<>.?/\\-][0-9a-zA-Z~!@$%^&*_+=<>.?/\\-]*");
        boolean quoted = name.length() >= 2 && name.startsWith("|") && name.endsWith("|")
                && name.indexOf('|', 1) == name.length() - 1 && name.indexOf('\\') < 0;
        if (!simple && !quoted) return "Not an SMT-LIB symbol: " + name;
        if (simple && c.isReservedWord(name)) return "A reserved word cannot be a symbol: " + name;
        return null;
    }

    /** The constants the document declares or defines (functions of no arguments), as written */
    private static java.util.Set<String> declaredConstants(ParsedDocument doc) {
        org.smtlib.IPrinter printer = new org.smtlib.SMT().smtConfig.defaultPrinter;
        java.util.Set<String> names = new java.util.HashSet<>();
        for (ICommand cmd : doc.commands()) {
            if (cmd instanceof ICommand.Ideclare_const c) names.add(printer.toString(c.symbol()));
            else if (cmd instanceof ICommand.Ideclare_fun f && f.argSorts().isEmpty()) names.add(printer.toString(f.symbol()));
            else if (cmd instanceof ICommand.Idefine_fun f && f.parameters().isEmpty()) names.add(printer.toString(f.symbol()));
        }
        return names;
    }

    /** The offset just past the check-sat command that starts on the given line of the text, or -1 */
    int checkSatEnd(String uri, String text, int line) {
        ParsedDocument doc = documents.get(uri);
        List<ICommand> commands;
        try {
            commands = doc != null && doc.text().equals(text) ? doc.commands()
                    : DocumentParser.parse(uri, text, configuration.args(List.of()), List.of()).commands();
        } catch (ServerConfiguration.ConfigurationException e) {
            return -1;   // the configuration was checked when it was set
        }
        for (ICommand cmd : commands) {
            if (SolverRunner.isCheckSat(cmd) && cmd.pos() != null
                    && PositionUtils.toRange(cmd.pos()).getStart().getLine() == line) {
                return cmd.pos().charEnd();
            }
        }
        return -1;
    }

    // -----------------------------------------------------------------------
    // Workspace symbols
    // -----------------------------------------------------------------------

    List<WorkspaceSymbol> workspaceSymbols(String queryLower) {
        var result = new ArrayList<WorkspaceSymbol>();
        for (ParsedDocument doc : documents.values()) {
            for (DocumentSymbol ds : DocumentSymbolProvider.extract(doc.commands(), doc.source())) {
                if (queryLower.isEmpty() || ds.getName().toLowerCase().contains(queryLower)) {
                    var ws = new WorkspaceSymbol();
                    ws.setName(ds.getName());
                    ws.setKind(ds.getKind());
                    ws.setLocation(Either.forRight(new WorkspaceSymbolLocation(doc.uri())));
                    result.add(ws);
                }
            }
        }
        return result;
    }

    // -----------------------------------------------------------------------
    // Reparse from disk (for watched-file changes)
    // -----------------------------------------------------------------------

    void reparseFromDisk(String uri) {
        try {
            Path path = Path.of(URI.create(uri));
            String text = Files.readString(path);
            scheduleReparse(uri, text);
        } catch (IOException e) {
            ServerLog.serverLog("Failed to read " + uri + " from disk: " + e.getMessage());
        }
    }

    // -----------------------------------------------------------------------
    // Shutdown
    // -----------------------------------------------------------------------

    public void shutdown() {
        executor.shutdownNow();
        runs.shutdown();
    }

    // -----------------------------------------------------------------------
    // Inlay hints and code actions
    // -----------------------------------------------------------------------

    /** After a sat answer that still applies, each declared constant's value in the model, after its
     *  declaration */
    @Override
    public CompletableFuture<List<InlayHint>> inlayHint(InlayHintParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument doc = documents.get(uri);
        SolverRunner session = runs.session(uri);
        if (doc == null || session == null || !"sat".equals(session.lastAnswer())
                || !doc.text().startsWith(session.runText())) {
            return CompletableFuture.completedFuture(List.of());
        }
        return CompletableFuture.supplyAsync(() -> {
            List<InlayHint> hints = new ArrayList<>();
            org.smtlib.IPrinter printer = new org.smtlib.SMT().smtConfig.defaultPrinter;
            try {
                for (ICommand cmd : doc.commands()) {
                    org.smtlib.IExpr.ISymbol sym = cmd instanceof ICommand.Ideclare_const c ? c.symbol()
                            : cmd instanceof ICommand.Ideclare_fun f && f.argSorts().isEmpty() ? f.symbol() : null;
                    if (sym == null || cmd.pos() == null) continue;
                    Range r = PositionUtils.toRange(cmd.pos());
                    if (!overlaps(r, params.getRange())) continue;
                    String value = explore.constantValue(session, printer.toString(sym));
                    if (value == null) continue;
                    InlayHint h = new InlayHint(r.getEnd(), Either.forLeft("= " + value));
                    h.setPaddingLeft(true);
                    hints.add(h);
                }
            } catch (RuntimeException e) {
                return List.<InlayHint>of();   // no model (e.g. :produce-models not set): no hints
            }
            return hints;
        }, runs.executor());
    }

    private static boolean overlaps(Range a, Range b) {
        return b == null || !(before(a.getEnd(), b.getStart()) || before(b.getEnd(), a.getStart()));
    }

    private static boolean before(Position p, Position q) {
        return p.getLine() < q.getLine() || (p.getLine() == q.getLine() && p.getCharacter() < q.getCharacter());
    }

    /** Naming assertions, so that they can appear in an unsat core: the one at the range, or all */
    @Override
    public CompletableFuture<List<Either<Command, CodeAction>>> codeAction(CodeActionParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument doc = documents.get(uri);
        List<Either<Command, CodeAction>> actions = new ArrayList<>();
        if (doc == null) return CompletableFuture.completedFuture(actions);
        List<ICommand.Iassert> unnamed = new ArrayList<>();
        for (ICommand cmd : doc.commands()) {
            if (cmd instanceof ICommand.Iassert a && a.pos() != null && a.expr().pos() != null && !isNamed(a.expr())) {
                unnamed.add(a);
            }
        }
        if (unnamed.isEmpty()) return CompletableFuture.completedFuture(actions);
        java.util.Set<String> used = new java.util.HashSet<>(
                java.util.Arrays.asList(doc.text().split("[\\s()|]+")));
        List<String> only = params.getContext() == null ? null : params.getContext().getOnly();
        boolean wantRewrite = only == null || only.stream().anyMatch(k -> CodeActionKind.RefactorRewrite.startsWith(k));
        boolean wantSource = only == null || only.stream().anyMatch(k -> CodeActionKind.Source.startsWith(k));
        for (ICommand.Iassert a : unnamed) {
            if (!wantRewrite || !overlaps(PositionUtils.toRange(a.pos()), params.getRange())) continue;
            List<TextEdit> edits = nameEdits(doc, a, java.util.Set.copyOf(used), new java.util.HashSet<>());
            CodeAction ca = new CodeAction("Name this assertion");
            ca.setKind(CodeActionKind.RefactorRewrite);
            ca.setEdit(new WorkspaceEdit(Map.of(uri, edits)));
            actions.add(Either.forRight(ca));
        }
        if (wantSource) {
            List<TextEdit> edits = new ArrayList<>();
            java.util.Set<String> taken = new java.util.HashSet<>();
            for (ICommand.Iassert a : unnamed) edits.addAll(nameEdits(doc, a, used, taken));
            CodeAction ca = new CodeAction("Name all assertions (for unsat cores)");
            ca.setKind(CodeActionKind.Source);
            ca.setEdit(new WorkspaceEdit(Map.of(uri, edits)));
            actions.add(Either.forRight(ca));
        }
        return CompletableFuture.completedFuture(actions);
    }

    /** Whether the term is (! t ... :named n ...) */
    private static boolean isNamed(org.smtlib.IExpr e) {
        if (!(e instanceof org.smtlib.IExpr.IAttributedExpr ae)) return false;
        for (var attr : ae.attributes()) {
            if (":named".equals(attr.keyword().value())) return true;
        }
        return false;
    }

    /** The edits wrapping the assertion's term as (! term :named aN), N its 1-based line, made unique */
    private static List<TextEdit> nameEdits(ParsedDocument doc, ICommand.Iassert a, java.util.Set<String> used,
            java.util.Set<String> taken) {
        Range r = PositionUtils.toRange(a.expr().pos());
        String base = "a" + (r.getStart().getLine() + 1);
        String name = base;
        for (int k = 2; used.contains(name) || taken.contains(name); k++) name = base + "_" + k;
        taken.add(name);
        return List.of(new TextEdit(new Range(r.getStart(), r.getStart()), "(! "),
                new TextEdit(new Range(r.getEnd(), r.getEnd()), " :named " + name + ")"));
    }

    // Code lenses
    // -----------------------------------------------------------------------

    /** A lens on each check-sat that runs the solver; after a run it also shows that check-sat's answer */
    @Override
    public CompletableFuture<List<? extends CodeLens>> codeLens(CodeLensParams params) {
        String uri = params.getTextDocument().getUri();
        ParsedDocument doc = documents.get(uri);
        List<CodeLens> lenses = new ArrayList<>();
        if (doc != null) {
            SolverRunner.Result result = runs.result(uri);
            String run = "Run " + configuration.solverName();
            SolverRunner session = runs.session(uri);
            // the session's last answer still applies, and the text it ran is unchanged
            boolean live = session != null && session.lastAnswer() != null && doc.text().startsWith(session.runText());
            List<ICommand> checks = doc.commands().stream()
                    .filter(c -> SolverRunner.isCheckSat(c) && c.pos() != null).toList();
            for (int k = 0; k < checks.size(); k++) {
                Range range = PositionUtils.toRange(checks.get(k).pos());
                int line = range.getStart().getLine();
                String answer = result == null ? null : result.answers().get(line);
                String title = answer == null ? run : answer + " (" + result.solver() + ")  " + run;
                lenses.add(new CodeLens(range,
                        new Command(title, RunReport.RUN_SOLVER, List.of(Map.of("uri", uri))), null));
                if (k < checks.size() - 1) {
                    lenses.add(new CodeLens(range, new Command("Run to here", RunReport.RUN_SOLVER,
                            List.of(Map.of("uri", uri, "through", line))), null));
                }
                if (live && session.lastAnswerLine() == line) {
                    String query = "sat".equals(session.lastAnswer()) ? "(get-model)"
                            : "unsat".equals(session.lastAnswer()) ? "(get-unsat-core)" : null;
                    if (query != null) {
                        lenses.add(new CodeLens(range, new Command(query.equals("(get-model)") ? "Show model"
                                : "Show unsat core", RunReport.QUERY, List.of(Map.of("uri", uri, "command", query))), null));
                    }
                }
            }
        }
        return CompletableFuture.completedFuture(lenses);
    }

    // -----------------------------------------------------------------------
    // Internal helpers
    // -----------------------------------------------------------------------

    private void scheduleReparse(String uri, String text) {
        cancelPending(uri);
        ScheduledFuture<?> future = executor.schedule(
                () -> doReparse(uri, text), DEBOUNCE_MS, TimeUnit.MILLISECONDS);
        pending.put(uri, future);
    }

    private void cancelPending(String uri) {
        ScheduledFuture<?> old = pending.remove(uri);
        if (old != null) old.cancel(false);
    }

    private void doReparse(String uri, String text) {
        pending.remove(uri);
        if (!text.equals(texts.get(uri))) return;   // closed, or changed again since
        if (check(uri, text)) publish(uri);
    }

    /** Checks the text and records the result as the document's; returns whether it did */
    private boolean check(String uri, String text) {
        ParsedDocument doc;
        try {
            List<String> args = configuration.args(List.of());
            Checker.Checked checked = Checker.checkAndIndex(uri, text, args);
            doc = DocumentParser.parse(uri, text, args, checked.diagnostics(), checked.index());
        } catch (ServerConfiguration.ConfigurationException e) {
            // the configuration was checked when it was set
            ServerLog.serverLog("configuration rejected while checking " + uri + ": " + e.getMessage());
            return false;
        } catch (RuntimeException e) {
            ServerLog.serverLog("failed to check " + uri + ": " + e);
            return false;
        }
        documents.put(uri, doc);
        return true;
    }

    /** Publishes the document's checking diagnostics, and those of the last solver run */
    void publish(String uri) {
        LanguageClient c = client;
        ParsedDocument doc = documents.get(uri);
        if (c == null || doc == null) return;
        if (pull) {
            // the client asks for diagnostics itself: tell it they changed, if it accepts that
            if (pullRefresh) c.refreshDiagnostics();
            return;
        }
        c.publishDiagnostics(new PublishDiagnosticsParams(uri, diagnostics(doc)));
    }

    /** The document's checking diagnostics, and those of its last solver run */
    private List<Diagnostic> diagnostics(ParsedDocument doc) {
        List<Diagnostic> all = new ArrayList<>(doc.diagnostics());
        SolverRunner.Result result = runs.result(doc.uri());
        if (result != null) all.addAll(result.diagnostics());
        return all;
    }

    /** Whether the client pulls diagnostics (textDocument/diagnostic) rather than having them pushed */
    private volatile boolean pull = false;
    /** Whether such a client accepts workspace/diagnostic/refresh */
    private volatile boolean pullRefresh = false;

    void setPull(boolean pull, boolean refresh) {
        this.pull = pull;
        this.pullRefresh = refresh;
    }

    /** The document's diagnostics, checking its latest text first if that has not been checked yet */
    @Override
    public CompletableFuture<DocumentDiagnosticReport> diagnostic(DocumentDiagnosticParams params) {
        String uri = params.getTextDocument().getUri();
        CompletableFuture<DocumentDiagnosticReport> future = new CompletableFuture<>();
        executor.execute(() -> {
            String text = texts.get(uri);
            ParsedDocument doc = documents.get(uri);
            if (text != null && (doc == null || !doc.text().equals(text))) {
                cancelPending(uri);
                check(uri, text);
                doc = documents.get(uri);
            }
            List<Diagnostic> items = doc == null || text == null ? List.of() : diagnostics(doc);
            future.complete(new DocumentDiagnosticReport(new RelatedFullDocumentDiagnosticReport(items)));
        });
        return future;
    }

    /**
     * Finds the innermost command whose position contains the given LSP cursor position.
     * Falls back to the first command if none contains the position exactly.
     */
    private ICommand commandAt(ParsedDocument doc, Position pos) {
        if (doc.source() == null) return null;
        ICommand best = null;
        for (ICommand cmd : doc.commands()) {
            if (cmd instanceof IPos.IPosable p) {
                IPos ipos = p.pos();
                if (ipos != null) {
                    Range r = PositionUtils.toRange(ipos);
                    if (containsPosition(r, pos)) {
                        best = cmd;
                    }
                }
            }
        }
        return best;
    }

    private static boolean containsPosition(Range range, Position pos) {
        Position s = range.getStart();
        Position e = range.getEnd();
        if (pos.getLine() < s.getLine() || pos.getLine() > e.getLine()) return false;
        if (pos.getLine() == s.getLine() && pos.getCharacter() < s.getCharacter()) return false;
        if (pos.getLine() == e.getLine() && pos.getCharacter() > e.getCharacter()) return false;
        return true;
    }

}
