/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Set;

import org.smtlib.IExpr.IIdentifier;
import org.smtlib.IExpr.INumeral;
import org.smtlib.IExpr.IParameterizedIdentifier;
import org.smtlib.IExpr.ISymbol;
import org.smtlib.ISort.IFcnSort;
import org.smtlib.ISort.IParameter;

/** This class manages a symbol table used for storing definitions and looking up ids in expressions.
 *  The table maps names to Entry objects that hold information about the defined symbol.
 *  <p>
 *  Deliberately a concrete class rather than an interface: there is exactly one implementation,
 *  constructed directly by every caller, with no substitutability need to abstract over. See
 *  issue #36. */
public final class SymbolTable {

    /** true if the bit-vector theory has been set */
    // Used only while we have BitVec built in
    public boolean bitVectorTheorySet = false;

    /** true if the RealsInts theory is set (which allows implicit promotion of ints to reals) */
    public boolean realsIntsTheorySet = false;

    /** true if the Ints theory is set */
    public boolean intsTheorySet = false;

    /** true if the FloatingPoint theory has been set */
    // Used only while we have FloatingPoint built in
    public boolean floatingPointTheorySet = false;



    /** The logic that is being used - this value is used to check that
     * expressions, etc., conform to the language restrictions of the current
     * logic.
     */
    public ILogic logicInUse = null;

    /** A reference to the Configuration for this instance of SMT. */
    public SMT.Configuration smtConfig;

    /* The tops of the stack are at the beginning of the lists.  The table 
     * manages a stack of scopes, each stack element holds a scope.  
     * Within a scope, a symbol can be defined with various different arities 
     * (and multiple mappings for a given arity) and different sort arguments. 
     */

    //@ private invariant sorts = sortStack.get(0);
    /** The stack of Sort declaration scopes */
    private List<Map<Content.Name,ISort.IDefinition>> sortStack;
    /** The top-most Sort scope */
    private Map<Content.Name,ISort.IDefinition> sorts;

    //@ private invariant names == symStack.get(0);
    /** The stack of Symbol scopes. Entries for a given name are kept in one flat list (not
     * bucketed by arity): an attributed (:left-assoc etc.) or par-polymorphic entry's
     * declared arity need not match the arity of an actual call it can still be used for, so
     * a per-arity index would have to be bypassed for those cases anyway -- see lookup(). */
    private List<Map<Content.Name,List<Entry>>> symStack;
    /** The top-most Symbol scope */
    private Map<Content.Name,List<Entry>> names;

    /** The names of the function and sort symbols declared by the logic, including its theories,
     *  which binders may not shadow (SMT-LIB Remark 7) */
    private Set<String> logicFunctions = new HashSet<>();
    private Set<String> logicSorts = new HashSet<>();

    /** The stack of datatype scopes, parallel to sortStack: each maps a datatype sort name to
     *  its constructors (in declaration order), in the frame holding the sort itself (#166) */
    private List<Map<Content.Name,List<ISymbol>>> ctorStack;

    /** Thrown internally within lookup() to report, with a specific reason, why a single
     * candidate entry could not be matched against an actual call -- caught per candidate and
     * turned into a reason string, so a failed lookup can report something as specific as the
     * hardcoded per-operator TypeChecker branches this general mechanism is meant to replace,
     * instead of one generic "no matching declaration" message. Not populated with a stack
     * trace: this fires routinely (e.g. once per rejected overload), it is not a bug. */
    private static class NoMatch extends RuntimeException {
        private static final long serialVersionUID = 1L;
        NoMatch(String reason) { super(reason, null, false, false); }
    }

    /** An object that holds all the information about the defined symbol (or aliased definition). */
    public static class Entry {

        /** Constructs a symbol table entry */
        public Entry(IIdentifier name, ISort.IFcnSort sort, /*@Nullable*/ List<IExpr.IAttribute<?>> attrs, /*@Nullable*/ List<ISort.IParameter> parameters) {
            this.name = name;
            this.sort = sort;
            this.attributes = attrs;
            this.parameters = parameters;
            this.definition = null;
        }

        /** The identifier */
        public IIdentifier name;
        /** The Sort of the identifier */ // FIXME _ what about parameter names ?
        public ISort.IFcnSort sort;
        /** Any attributes (null if none), e.g. :left-assoc */
        public /*@Nullable*/ List<IExpr.IAttribute<?>> attributes;
        /** The par-polymorphic parameters declared for this entry (null if this is a plain,
         * monomorphic fun_symbol_decl rather than a par_fun_symbol_decl); sort's argSorts/
         * resultSort may reference these as ISort.IParameter placeholders, to be bound
         * against actual argument sorts by a caller that wants to use this entry. */
        public /*@Nullable*/ List<ISort.IParameter> parameters;
        /** The definition of the symbol, if any */
        public /*@Nullable*/ IExpr definition;
        /** Whether this entry is a :named label */
        public boolean label;
    }

    /** An iterator over all of the Symbols in the symbol scope stack from the top-most scope
     * on down.
     * @author David R. Cok
     */
    public static class Iterator implements java.util.Iterator<Entry> {
        private java.util.Iterator<Map<Content.Name,List<Entry>>> stackIter;
        private /*@Nullable*/ java.util.Iterator<List<Entry>> symIter = null;
        private /*@Nullable*/ java.util.Iterator<Entry> entryIter = null;

        /** Constructs a new iterator, initialized at the beginning */
        public Iterator(SymbolTable sym) {
            stackIter = sym.symStack.iterator();
        }

        /*@AssertNonNullIfTrue({"symIter"})*/
        @Override
        public boolean hasNext() {
            while (entryIter == null || !entryIter.hasNext()) {
                while (symIter == null || !symIter.hasNext()) {
                    if (!stackIter.hasNext()) return false;
                    symIter = stackIter.next().values().iterator();
                }
                entryIter = symIter.next().iterator();
            }
            return true;
        }

        @Override
        public Entry next() {
            if (!hasNext()) throw new NoSuchElementException();
            return entryIter.next();
        }
    }

    /** Constructs an empty symbol table */
    public SymbolTable(SMT.Configuration smtConfig) {
        this.smtConfig = smtConfig;
        clear(false);
    }

    /* A copy constructor, SymbolTable(SymbolTable s), deliberately does not exist here.
     * A previous implementation was a mutation-aliasing trap: it copied the list of stack
     * frames but not the frames themselves, so mutating an already-present scope (not a
     * newly pushed one) through the "copy" silently mutated the original too, and vice
     * versa. Kept for a while as a private, throwing stub (rather than deleted outright) so
     * the trap couldn't resurface silently -- but a stub constructor's field initializers
     * are compiled into it just like any real constructor's, so it permanently showed as
     * partially covered in JaCoCo reports (the stub itself is deliberately never called).
     * Removed for real once that tradeoff stopped being worth it. If a real caller ever
     * needs this, implement it as a genuine deep copy (a fresh HashMap<>(frame) for each
     * frame in sortStack/symStack, not just addAll on the stacks). See issue #29. */

    /** Returns a fresh iterator over the symbol table's contents */
    public Iterator iterator() {
        return new Iterator(this);
    }

    /** Leaves the background frame and an empty primary frame, the state after set-logic;
     *  keepBackground false empties the background frame too. */
    public void clear(boolean keepBackground) {
        if (keepBackground) {
            while (symStack.size() > 1) {
                sortStack.remove(0);
                symStack.remove(0);
                ctorStack.remove(0);
            }
        } else {
            // the logic and its theories go too (#194)
            logicInUse = null;
            bitVectorTheorySet = false;
            realsIntsTheorySet = false;
            intsTheorySet = false;
            floatingPointTheorySet = false;
            logicFunctions.clear();
            logicSorts.clear();
            sortStack = new LinkedList<Map<Content.Name,ISort.IDefinition>>();
            symStack = new LinkedList<Map<Content.Name,List<Entry>>>();
            ctorStack = new LinkedList<Map<Content.Name,List<ISymbol>>>();
            push(); // an empty background frame
        }
        push(); // an empty primary frame
    }

    /** Records a function (sort, if sort is true) symbol declared by the logic or one of its theories */
    public void addLogicSymbol(IIdentifier id, boolean sort) {
        if (id instanceof ISymbol) (sort ? logicSorts : logicFunctions).add(((ISymbol)id).value());
    }

    /** Whether the symbol is a function (sort, if sort is true) symbol of the logic or its theories */
    public boolean isLogicSymbol(ISymbol s, boolean sort) {
        return (sort ? logicSorts : logicFunctions).contains(s.value());
    }

    /** Adds a new empty frame on the top of the symbol table stack. */
    public void push() {
        sortStack.add(0,sorts=new HashMap<Content.Name,ISort.IDefinition>());
        symStack.add(0,names=new HashMap<Content.Name,List<Entry>>());
        ctorStack.add(0,new HashMap<Content.Name,List<ISymbol>>());
    }

    /** Records a datatype's constructors, in the frame its sort was added to
     *  (global = background, else current). */
    public void addDatatypeConstructors(IIdentifier sortName, List<ISymbol> ctors, boolean global) {
        ctorStack.get(global ? ctorStack.size()-1 : 0).put(Content.name(sortName), ctors);
    }

    /** The constructors of the datatype sort with the given identifier, or null if no datatype of
     *  that name is in scope. */
    public /*@Nullable*/ List<ISymbol> datatypeConstructors(IIdentifier sortName) {
        for (Map<Content.Name,List<ISymbol>> frame: ctorStack) {
            List<ISymbol> ctors = frame.get(Content.name(sortName));
            if (ctors != null) return ctors;
        }
        return null;
    }

    /** Combines the top two symbol scopes, removing the current top scope; presumes that there
     * is no shadowing of symbols; the top sort scope is discarded.
     */ // TODO - say more about why this is used/needed; also review this
    public void merge() {
        merge(false);
    }

    /** As {@link #merge()}, adding the top scope's symbols to the background (global) scope if global is true */
    public void merge(boolean global) {
        Map<Content.Name,List<SymbolTable.Entry>> oldnames = names;
        pop();
        // Put everything in oldnames into the current top
        for (List<SymbolTable.Entry> ee: oldnames.values()) {
            for (SymbolTable.Entry entry: ee) {
                // We have already checked that there is no shadowing
                add(entry, global);
            }
        }
    }

    /** Ends the scope a command's definitions were made in (pushed when the command began): merges it
     *  (into the background scope if global) if the command succeeded; otherwise discards it, keeping
     *  its :named labels only if {@link SMT.Configuration#failedCommandDefinesLabels} (#246). */
    public void endCommandScope(boolean succeeded, boolean global) {
        if (succeeded) {
            merge(global);
            return;
        }
        Map<Content.Name,List<Entry>> discarded = names;
        pop();
        if (!smtConfig.failedCommandDefinesLabels) return;
        for (List<Entry> ee: discarded.values()) {
            for (Entry entry: ee) if (entry.label) add(entry, global);
        }
    }

    /** Removes the top frame from the symbol table stack. 
     * The symbol table must have at least one non-background scope or an 
     * InternalException will be thrown.
     */
    public void pop() {
        // The comparison is <= 1 since there is always also the background scope
        if (symStack.size() <= 1) {
            // We throw an InternalException (that is, a bug), since pop should not be called if
            // there are no scopes to pop.
            throw new SMT.InternalException("Invalid pop - no more symbol table scopes to pop");
        }
        sortStack.remove(0);
        symStack.remove(0);
        ctorStack.remove(0);
        sorts = sortStack.get(0);
        names = symStack.get(0);
    }

    /** Adds the given symbol as a sort to the top scope of the sort table;
     * returns false if the given symbol is already in the top scope (and the sort table is unchanged);
     * returns true if the symbol is not already in the top scope.
     * @param symbol the symbol to add
     * @return true if successfully added, false if already present
     */
    public boolean addSortParameter(ISymbol symbol, boolean global) {
        return addSortParameter(smtConfig.sortFactory.createSortParameter(symbol), global);
    }

    /** As addSortParameter(ISymbol, boolean), binding the parameter's name to the given parameter object itself */
    public boolean addSortParameter(ISort.IParameter param, boolean global) {
        ISymbol symbol = param.symbol();
        Map<Content.Name, ISort.IDefinition> target = global ? sortStack.get(sortStack.size()-1) : sorts;
        ISort.IDefinition previous = target.put(Content.name(symbol), param);
        if (previous == null) return true;
        target.put(Content.name(symbol), previous);
        return false;
    }

    /** Adds a new sort declaration to the given frame (global = background, else current).
     *
     * @param identifier the identifier of the new Sort definition
     * @param arity the arity of the new Sort definition
     * @param global if true, add to the background frame; otherwise add to the current frame
     * @return true if successfully added, false if there already is a sort (in any scope) with this identifier
     */
    /** Adds a new sort family definition, with attributes (e.g. :right-assoc; null or empty if
     * none), to the given frame (global = background, else current).
     *
     * @param identifier the identifier of the new Sort definition
     * @param arity the arity of the new Sort definition
     * @param attributes any attributes declared on the sort symbol (null or empty if none)
     * @param global if true, add to the background frame; otherwise add to the current frame
     * @return true if successfully added, false if there already is a sort (in any scope) with this identifier
     */
    public boolean addSortDefinition(IIdentifier identifier, INumeral arity, /*@Nullable*/ List<IExpr.IAttribute<?>> attributes, boolean global) {
        ISort.IDefinition s = lookupSort(identifier);
        if (s != null) return false;
        ISort.IDefinition def = smtConfig.sortFactory.createSortFamily(identifier,arity,attributes);
        (global ? sortStack.get(sortStack.size()-1) : sorts).put(Content.name(identifier), def);
        return true;
    }

    /** Adds a new sort abbreviation definition to the given frame (global = background, else current).
     *
     * @param identifier the name of the new Sort definition
     * @param parameters the names of the parameters of the Sort abbreviation
     * @param definition the expression of the Sort abbreviation
     * @param global if true, add to the background frame; otherwise add to the current frame
     * @return true if successfully added, false if there already is a sort by this name in the target scope
     */
    public boolean addSortDefinition(IIdentifier identifier, List<IParameter> parameters, ISort definition, boolean global) {
        Map<Content.Name, ISort.IDefinition> target = global ? sortStack.get(sortStack.size()-1) : sorts;
        if (target.get(Content.name(identifier)) != null) return false;
        target.put(Content.name(identifier), smtConfig.sortFactory.createSortAbbreviation(identifier,parameters,definition));
        return true;
    }

    /** Looks up the Sort definition with the given name
     * 
     * @param name the name of the Sort definition to find
     * @return null if not found
     */
    /*@Nullable*/
    public ISort.IDefinition lookupSort(IIdentifier name) {
        for (Map<Content.Name,ISort.IDefinition> set: sortStack) {
            ISort.IDefinition s = set.get(Content.name(name));
            if (s != null) return s;
        }

        // FIXME _ improve so this is not hard coded
        if (name instanceof IParameterizedIdentifier) {
            IParameterizedIdentifier pf = (IParameterizedIdentifier)name;
            if (bitVectorTheorySet && Content.same(Utils.BITVEC_SYM, pf.head())) {
                if (pf.indices().size() != 1 || !(pf.indices().get(0) instanceof INumeral)) {
                    return smtConfig.sortFactory.createErrorDefinition(name,pf.indices().size() > 1 ? pf.indices().get(1).pos()
                                    : pf.indices().size() == 1 ? pf.indices().get(0).pos()
                                    : pf.head().pos(),
                            "A bit-vector sort must have exactly one numeral");
                }
                String tooLarge = Utils.indexTooLarge((INumeral) pf.indices().get(0));
                if (tooLarge != null) {
                    return smtConfig.sortFactory.createErrorDefinition(name,pf.indices().get(0).pos(),tooLarge);
                }
                if (((INumeral) pf.indices().get(0)).intValue() == 0) {
                    return smtConfig.sortFactory.createErrorDefinition(name,pf.indices().get(0).pos(),"A bit-vector sort must have a length of at least 1");
                }
                ISort.IDefinition def = smtConfig.sortFactory.createSortFamily(name,smtConfig.exprFactory.numeral(0),null);
                sorts.put(Content.name(name), def);
                return def;
            }
            if (floatingPointTheorySet && Content.same(Utils.FLOATINGPOINT_SYM, pf.head())) {
                if (pf.indices().size() != 2 || !(pf.indices().get(0) instanceof INumeral) || !(pf.indices().get(1) instanceof INumeral)) {
                    return smtConfig.sortFactory.createErrorDefinition(name,pf.indices().size() == 2 && !(pf.indices().get(0) instanceof INumeral) ? pf.indices().get(0).pos()
                                    : pf.indices().size() > 0 ? pf.indices().get(pf.indices().size()-1).pos()
                                    : pf.head().pos(),
                            "A FloatingPoint sort must have exactly two numerals (eb sb)");
                }
                for (int i = 0; i < 2; i++) {
                    String tooLarge = Utils.indexTooLarge((INumeral) pf.indices().get(i));
                    if (tooLarge != null) {
                        return smtConfig.sortFactory.createErrorDefinition(name,pf.indices().get(i).pos(),tooLarge);
                    }
                }
                int eb = ((INumeral) pf.indices().get(0)).intValue();
                int sb = ((INumeral) pf.indices().get(1)).intValue();
                if (eb <= 1 || sb <= 1) {
                    return smtConfig.sortFactory.createErrorDefinition(name,(eb <= 1 ? pf.indices().get(0) : pf.indices().get(1)).pos(),
                            "A FloatingPoint sort must have exponent and significand sizes greater than 1");
                }
                ISort.IDefinition def = smtConfig.sortFactory.createSortFamily(name,smtConfig.exprFactory.numeral(0),null);
                sorts.put(Content.name(name), def);
                return def;
            }
        } else if (floatingPointTheorySet) {
            // Float16/Float32/Float64/Float128 are documented (FloatingPoint.smt2's :notes)
            // as synonyms for specific (_ FloatingPoint eb sb) instances. A first attempt at
            // this just returned the (_ FloatingPoint eb sb) IFamily directly, on the theory
            // that sharing the same IDefinition object would make the two sorts compare equal
            // -- it does not: Sort.Application.expand() short-circuits ("return ss unchanged")
            // the moment definition() is an IFamily, on the assumption an IFamily-backed
            // application is already in its own canonical form, which is false here (the
            // application's own family() is still literally "Float32", not "FloatingPoint").
            // sameSort() calls expand() first, so two IFamily-sharing-but-differently-named
            // applications never compared equal -- declare-fun ... Float32 stopped erroring,
            // but a Float32-sorted value was then never usable anywhere a real
            // (_ FloatingPoint eb sb) value was expected, silently reintroducing the exact
            // "documented synonym that is not really interchangeable" problem this whole
            // mechanism exists to avoid (see Utils.loadTheory's exclusion of these names from
            // the generic :sorts loader, for the same underlying problem there).
            // The fix is to make Float32 a genuine ISort.IAbbreviation for (_ FloatingPoint eb
            // sb) instead (the same kind of definition define-sort produces): expand()'s loop
            // does not short-circuit on an IAbbreviation -- it calls eval() to substitute down
            // to the target sort expression and keeps looping, terminating only once that
            // target's own definition() is an IFamily (true here, since it is pre-resolved
            // below) -- so expand() now actually returns the (_ FloatingPoint eb sb)-shaped
            // application, which compares structurally equal to one written out directly.
            int eb = -1, sb = -1;
            if (Content.same(Utils.FLOAT16, name)) { eb = 5; sb = 11; }
            else if (Content.same(Utils.FLOAT32, name)) { eb = 8; sb = 24; }
            else if (Content.same(Utils.FLOAT64, name)) { eb = 11; sb = 53; }
            else if (Content.same(Utils.FLOAT128, name)) { eb = 15; sb = 113; }
            if (eb > 0) {
                List<IExpr.IIndex> nums = new LinkedList<IExpr.IIndex>();
                nums.add(smtConfig.exprFactory.numeral(eb));
                nums.add(smtConfig.exprFactory.numeral(sb));
                IIdentifier fpId = smtConfig.exprFactory.id(smtConfig.exprFactory.symbol(Utils.FLOATINGPOINT), nums);
                ISort.IDefinition fpDef = lookupSort(fpId); // resolves/caches (_ FloatingPoint eb sb) itself
                ISort.IApplication target = smtConfig.sortFactory.createSortExpression(fpId, new ISort[0]);
                target.definition(fpDef); // pre-resolved so expand()'s loop terminates on this application,
                                           // not an unresolved one -- see comment above
                ISort.IDefinition def = smtConfig.sortFactory.createSortAbbreviation(name, new LinkedList<IParameter>(), target);
                sorts.put(Content.name(name), def);
                return def;
            }
        }

        return null;
    }

    /** Lookup the Symbol with the given identifier and arity, returning its Sort.
     * @param arity the arity of the Symbol
     * @param name the name of the Symbol
     * @return null if not found, the Sort of the Symbol if found
     */
    /*@Nullable*/
    public IFcnSort lookup(int arity, IIdentifier name) {
        Entry e = lookupEntry(arity, name);
        return e == null ? null : e.sort;
    }

    /** As {@link #lookup(int, IIdentifier)}, returning the entry found (#226), or null */
    public /*@Nullable*/ Entry lookupEntry(int arity, IIdentifier name) {
        for (Map<Content.Name,List<Entry>> set: symStack) {
            List<Entry> entrylist = set.get(Content.name(name));
            if (entrylist != null) {
                for (Entry e: entrylist) {
                    if (e.sort.argSorts().length == arity) return e;
                }
            }
        }
        return null;
    }

    /** Lookup the Symbol with the given identifier, returning all of its declared entries
     * (of any arity).
     * @param name the name of the Symbol
     * @return null if not found, the corresponding List&lt;Entry&gt; from the
     * top-most scope in which the identifier is found
     */
    public /*@Nullable*/ List<Entry> lookup(IIdentifier name) {
        for (Map<Content.Name,List<Entry>> set: symStack) {
            List<Entry> entrylist = set.get(Content.name(name));
            if (entrylist != null) return entrylist;
        }
        return null;
    }

    /** Lookup a Symbol with the given name and argument Sorts and result Sort.
     * @param name the name to find
     * @param argSorts the Sorts of the arguments
     * @param resultSort the expected result sort (from an `as` qualifier), or null if none given
     * @param reason if not null and this call returns null because some candidate(s) were
     * found for `name` but none matched, set to a diagnostic message: the one candidate's own
     * specific reason if there was exactly one, or a generic "no match" message listing the
     * available signatures if there was more than one (overloading is rare, so a pile of
     * per-candidate reasons is more noise than help once there's more than one to explain).
     * Left untouched if `name` has no declared candidates at all, or if a match is found.
     * @return the result Sort of the matching declaration, or null if none matches
     */
    // The background scope may overload an identifier with definitions of the same or
    // different arity (but different sort). However, in non-background scopes, no
    // overloading is allowed of any arity in any scope.
    //
    // A candidate entry's declared arity is not necessarily the actual call's arity: a
    // :left-assoc/:right-assoc/:chainable/:pairwise entry is always declared at arity 2 but
    // can be called at arity 2..N (SMT-LIB Sec. 3.6.2's n-ary sugar), so entries are not
    // bucketed by arity -- every candidate for `name` is tried, exact-arity first, then (only
    // if nothing matched and the call has more than two arguments) the 2-arg/attributed
    // fallback. A par-polymorphic entry (entry.parameters != null) is tried via unify()
    // instead of plain equality; either way a mismatch on one candidate just moves on to the
    // next -- overloading means a unification/equality failure is not itself an error.
    /*@Nullable*/
    public ISort lookup(IIdentifier name, List<ISort> argSorts, ISort resultSort, /*@Nullable*/ StringBuilder reason) {
        Match m = lookupMatch(name, argSorts, resultSort, reason);
        return m == null ? null : m.resultSort();
    }

    /** The declaration a use matched, and the use's result sort (#226) */
    public record Match(Entry entry, ISort resultSort) {}

    /** As {@link #lookup(IIdentifier, List, ISort, StringBuilder)}, returning the entry matched with the
     *  result sort (#226), or null */
    public /*@Nullable*/ Match lookupMatch(IIdentifier name, List<ISort> argSorts, ISort resultSort, /*@Nullable*/ StringBuilder reason) {
        int arity = argSorts.size();
        for (Map<Content.Name,List<Entry>> set: symStack) {
            List<Entry> entrylist = set.get(Content.name(name));
            if (entrylist == null) continue;
            // We have a name match. First check for an exact match on arity.
            Entry found = null;
            ISort foundResult = null;
            List<Entry> matches = new LinkedList<Entry>();
            List<Entry> tried = new LinkedList<Entry>();
            List<String> failures = new LinkedList<String>();
            for (Entry entry: entrylist) {
                if (entry.sort.argSorts().length != arity) continue;
                tried.add(entry);
                ISort candidateResult;
                try {
                    candidateResult = matchExact(entry, argSorts, resultSort);
                } catch (NoMatch nm) {
                    failures.add(nm.getMessage());
                    continue;
                }
                // Cases to consider
                //   resultSort != null & just one argument sort match -> return it if the result sort matches
                //       ((as f S) is allowed for a non-overloaded f: SMT-LIB Remark 8)
                //   resultSort != null & multiple argument sort matches -> pick the one that matches on result sort
                //   resultSort == null & and just one argument sort match -> return it
                //   resultSort == null & multiple argument sort matches -> ambiguous
                if (resultSort != null) {
                    if (resultSort.sameSort(candidateResult)) {
                        matches.add(entry);
                        found = entry;
                        foundResult = candidateResult;
                    } else {
                        failures.add(smtConfig.defaultPrinter.toString(name) + " has result sort " + smtConfig.defaultPrinter.toString(candidateResult)
                                + ", expected " + smtConfig.defaultPrinter.toString(resultSort) + " (from the `as` qualifier)");
                    }
                } else {
                    matches.add(entry);
                    found = entry;
                    foundResult = candidateResult;
                }
            }
            if (matches.size() > 1) {
                if (reason != null) reason.append(ambiguity(name, matches));
                return null;
            }
            if (found != null) return new Match(found, foundResult);

            // Check for left-assoc etc.
            if (arity <= 2) {
                setReason(reason, name, tried, failures, entrylist);
                return null;
            }
            for (Entry entry: entrylist) {
                if (entry.sort.argSorts().length != 2) continue;
                tried.add(entry);
                try {
                    ISort assocResult = matchAssociative(entry, argSorts);
                    if (resultSort == null || resultSort.sameSort(assocResult)) return new Match(entry, assocResult);
                    failures.add(smtConfig.defaultPrinter.toString(name) + " has result sort " + smtConfig.defaultPrinter.toString(assocResult)
                            + ", expected " + smtConfig.defaultPrinter.toString(resultSort) + " (from the `as` qualifier)");
                } catch (NoMatch nm) {
                    failures.add(nm.getMessage());
                }
            }
            setReason(reason, name, tried, failures, entrylist);
            return null;
        }
        return null;
    }

    /** Fills in lookup()'s `reason` output as described there, given the candidates actually
     * tried for `name` (same declared arity, or 2-arg-with-an-associativity-attribute, as the
     * call) and each one's failure message (same size and order as `tried`); with exactly one
     * candidate tried, its own message is used as-is. If nothing was even arity-eligible to
     * try (e.g. a 1-argument call to a name only ever declared at arity 2), falls back to
     * listing entrylist -- every declaration that exists for `name`, regardless of arity --
     * so the message still says something useful rather than reducing to the fully generic
     * "unknown symbol" one. */
    private void setReason(/*@Nullable*/ StringBuilder reason, IIdentifier name, List<Entry> tried, List<String> failures, List<Entry> entrylist) {
        if (reason == null) return;
        if (tried.size() == 1) {
            reason.append(failures.get(0));
            return;
        }
        if (tried.isEmpty() && entrylist.size() == 1) {
            // No declared candidate even had an eligible arity to try -- with a single
            // declaration, stating its required arity directly (SMT-LIB Sec. 3.6.2's n-ary
            // sugar means an associativity-attributed 2-arg declaration accepts more) reads
            // more naturally than the generic "no matching declaration" signature listing.
            Entry entry = entrylist.get(0);
            int declaredArity = entry.sort.argSorts().length;
            reason.append("The function symbol ")
                .append(smtConfig.defaultPrinter.toString(name))
                .append(" takes ")
                .append(numberWord(declaredArity));
            if (hasAttribute(entry,":left-assoc") || hasAttribute(entry,":right-assoc")
                    || hasAttribute(entry,":chainable") || hasAttribute(entry,":pairwise")) {
                reason.append(" or more arguments");
            } else {
                reason.append(declaredArity == 1 ? " argument" : " arguments");
            }
            return;
        }
        List<Entry> toList = tried.isEmpty() ? entrylist : tried;
        reason.append("No matching declaration for function symbol ")
            .append(smtConfig.defaultPrinter.toString(name))
            .append(". Available signatures: ");
        boolean first = true;
        for (Entry entry: toList) {
            if (!first) reason.append("; ");
            first = false;
            reason.append(signature(entry));
        }
    }

    /** Returns an error message if more than one constant (arity 0) named `name` is declared,
     *  so that a bare use of it needs an `as` qualifier; otherwise null. */
    public /*@Nullable*/ String ambiguousConstant(IIdentifier name) {
        List<Entry> entrylist = lookup(name);
        if (entrylist == null) return null;
        List<Entry> constants = new LinkedList<Entry>();
        for (Entry entry: entrylist) {
            if (entry.sort.argSorts().length == 0) constants.add(entry);
        }
        return constants.size() > 1 ? ambiguity(name, constants) : null;
    }

    /** The message for a use of `name` that more than one declaration matches. */
    private String ambiguity(IIdentifier name, List<Entry> matches) {
        StringBuilder sb = new StringBuilder();
        sb.append("Ambiguous use of ").append(smtConfig.defaultPrinter.toString(name))
            .append(", which matches more than one declaration (qualify it with as): ");
        boolean first = true;
        for (Entry entry: matches) {
            if (!first) sb.append("; ");
            first = false;
            sb.append(signature(entry));
        }
        return sb.toString();
    }

    private static final String[] NUMBER_WORDS = {
        "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"
    };

    /** Spells out small non-negative integers (e.g. for "takes two arguments"); falls back to
     * the numeral itself beyond the spelled-out range. */
    private static String numberWord(int n) {
        return (n >= 0 && n < NUMBER_WORDS.length) ? NUMBER_WORDS[n] : String.valueOf(n);
    }

    /** A human-readable rendering of an entry's declared signature, e.g. "(select (Array A B)
     * A) -> B :pairwise", for listing candidates in a "no matching declaration" message. */
    private String signature(Entry entry) {
        StringBuilder sb = new StringBuilder();
        sb.append("(").append(smtConfig.defaultPrinter.toString(entry.name));
        for (ISort s: entry.sort.argSorts()) {
            sb.append(" ").append(smtConfig.defaultPrinter.toString(s));
        }
        sb.append(") -> ").append(smtConfig.defaultPrinter.toString(entry.sort.resultSort()));
        if (entry.attributes != null) {
            for (IExpr.IAttribute<?> a: entry.attributes) {
                sb.append(" ").append(a.keyword().value());
            }
        }
        return sb.toString();
    }

    /** Tries a single candidate entry, already known to have the actual call's arity, as an
     * exact match: plain structural equality for a monomorphic entry, unification for a
     * par-polymorphic one (substituting any discovered parameter bindings into the declared
     * result sort). Returns the concrete result sort on success; throws NoMatch, naming the
     * specific argument and sorts involved, on mismatch. A par entry's result sort is also
     * unified with resultSort (from an `as` qualifier, or null), which is the only way to bind
     * a parameter that no argument determines, e.g. E in (as nil (Lst E)). */
    private ISort matchExact(Entry entry, List<ISort> argSorts, /*@Nullable*/ ISort resultSort) {
        ISort[] declaredArgs = entry.sort.argSorts();
        if (entry.parameters == null || entry.parameters.isEmpty()) {
            for (int i = 0; i < declaredArgs.length; i++) {
                if (!declaredArgs[i].sameSort(argSorts.get(i))) {
                    throw new NoMatch("Argument " + (i+1) + " of " + smtConfig.defaultPrinter.toString(entry.name)
                            + " has sort " + smtConfig.defaultPrinter.toString(argSorts.get(i))
                            + ", expected " + smtConfig.defaultPrinter.toString(declaredArgs[i]));
                }
            }
            return entry.sort.resultSort();
        }
        Map<ISort.IParameter,ISort> bindings = new HashMap<ISort.IParameter,ISort>();
        for (int i = 0; i < declaredArgs.length; i++) {
            try {
                bindings = unify(declaredArgs[i], argSorts.get(i), bindings);
            } catch (NoMatch nm) {
                throw new NoMatch("Argument " + (i+1) + " of " + smtConfig.defaultPrinter.toString(entry.name)
                        + " " + nm.getMessage());
            }
        }
        if (resultSort != null) {
            try {
                bindings = unify(entry.sort.resultSort(), resultSort, bindings);
            } catch (NoMatch nm) {
                throw new NoMatch(smtConfig.defaultPrinter.toString(entry.name) + " has result sort "
                        + smtConfig.defaultPrinter.toString(entry.sort.resultSort().substitute(bindings))
                        + ", expected " + smtConfig.defaultPrinter.toString(resultSort) + " (from the `as` qualifier)");
            }
        }
        ISort result = entry.sort.resultSort().substitute(bindings);
        // A parameter bound to a sort that is itself a parameter (e.g. A, from a variable of sort A
        // in a quantifier over A) is determined; only an unbound one is not
        if (!bindings.keySet().containsAll(parametersIn(entry.sort.resultSort(), new LinkedList<ISort.IParameter>()))) {
            throw new NoMatch("The sort of " + smtConfig.defaultPrinter.toString(entry.name)
                    + " is not determined by its arguments; qualify it with as");
        }
        return result;
    }

    /** Tries a single 2-arg candidate entry, carrying an associativity attribute, against an
     * actual call with more than two arguments -- the SMT-LIB Sec. 3.6.2 n-ary sugar for
     * :left-assoc ((f t1 t2 t3) = (f (f t1 t2) t3)), :right-assoc ((f t1 t2 t3) =
     * (f t1 (f t2 t3))), and :chainable/:pairwise (every argument must independently match
     * the declared, shared argument sort). A monomorphic entry is matched with plain
     * equality; a par entry unifies at each fold step, which can rebind its parameters
     * differently every time -- needed for e.g. HO-Core's @, where each curry step's ->
     * domain/codomain differ. Returns the concrete result sort on success; throws NoMatch,
     * naming the specific argument and sorts involved, if this entry's attribute doesn't
     * apply at all or the sorts don't match at some fold step. */
    private ISort matchAssociative(Entry entry, List<ISort> argSorts) {
        ISort left = entry.sort.argSorts()[0];
        ISort right = entry.sort.argSorts()[1];
        ISort declaredResult = entry.sort.resultSort();
        boolean isPar = entry.parameters != null;
        String nm = smtConfig.defaultPrinter.toString(entry.name);
        if (hasAttribute(entry,":left-assoc")) {
            java.util.Iterator<ISort> it = argSorts.iterator();
            ISort acc = it.next();
            for (int i = 1; it.hasNext(); i++) {
                ISort next = it.next();
                // acc is argument 1 on the first step, then the application to arguments 1..i
                String accWhere = i == 1 ? "argument 1" : "the application to arguments 1-" + i;
                String nextWhere = "argument " + (i+1);
                if (isPar) {
                    Map<ISort.IParameter,ISort> bindings;
                    try {
                        bindings = unify(left, acc, new HashMap<ISort.IParameter,ISort>());
                    } catch (NoMatch e) {
                        throw assocMismatch("Left", nm, accWhere, e.getMessage());
                    }
                    try {
                        bindings = unify(right, next, bindings);
                    } catch (NoMatch e) {
                        throw assocMismatch("Left", nm, nextWhere, e.getMessage());
                    }
                    acc = declaredResult.substitute(bindings);
                } else {
                    if (!acc.sameSort(left)) throw assocMismatch("Left", nm, accWhere, sortMismatch(acc, left));
                    if (!next.sameSort(right)) throw assocMismatch("Left", nm, nextWhere, sortMismatch(next, right));
                    acc = declaredResult;
                }
            }
            return acc;
        } else if (hasAttribute(entry,":right-assoc")) {
            int n = argSorts.size();
            java.util.ListIterator<ISort> it = argSorts.listIterator(n);
            ISort acc = it.previous();
            for (int i = n - 2; it.hasPrevious(); i--) {
                ISort next = it.previous();
                // acc is argument n on the first step, then the application to arguments i+2..n
                String accWhere = i == n - 2 ? "argument " + n : "the application to arguments " + (i+2) + "-" + n;
                String nextWhere = "argument " + (i+1);
                if (isPar) {
                    Map<ISort.IParameter,ISort> bindings;
                    try {
                        bindings = unify(left, next, new HashMap<ISort.IParameter,ISort>());
                    } catch (NoMatch e) {
                        throw assocMismatch("Right", nm, nextWhere, e.getMessage());
                    }
                    try {
                        bindings = unify(right, acc, bindings);
                    } catch (NoMatch e) {
                        throw assocMismatch("Right", nm, accWhere, e.getMessage());
                    }
                    acc = declaredResult.substitute(bindings);
                } else {
                    if (!next.sameSort(left)) throw assocMismatch("Right", nm, nextWhere, sortMismatch(next, left));
                    if (!acc.sameSort(right)) throw assocMismatch("Right", nm, accWhere, sortMismatch(acc, right));
                    acc = declaredResult;
                }
            }
            return acc;
        } else if (hasAttribute(entry,":chainable") || hasAttribute(entry,":pairwise")) {
            int i = 0;
            if (isPar) {
                Map<ISort.IParameter,ISort> bindings = new HashMap<ISort.IParameter,ISort>();
                for (ISort actual: argSorts) {
                    i++;
                    try {
                        bindings = unify(left, actual, bindings);
                    } catch (NoMatch e) {
                        throw new NoMatch("Chained/pairwise application of " + nm + " fails at argument " + i + ": " + e.getMessage());
                    }
                }
                return declaredResult.substitute(bindings);
            } else {
                for (ISort actual: argSorts) {
                    i++;
                    if (!actual.sameSort(left)) {
                        throw new NoMatch("Chained/pairwise application of " + nm + " fails at argument " + i
                                + ": has sort " + smtConfig.defaultPrinter.toString(actual)
                                + ", expected " + smtConfig.defaultPrinter.toString(left));
                    }
                }
                return declaredResult;
            }
        }
        throw new NoMatch(nm + " does not accept more than two arguments");
    }

    /** Whether the constant name (as lookup(0, name) finds it) is polymorphic in a sort parameter of its
     *  sort, so that a use of it must give its sort with as (SMT-LIB 2.7, 3.6.3) */
    public boolean undeterminedConstant(IIdentifier name) {
        for (Map<Content.Name,List<Entry>> set: symStack) {
            List<Entry> entrylist = set.get(Content.name(name));
            if (entrylist == null) continue;
            for (Entry e: entrylist) {
                if (e.sort.argSorts().length != 0) continue;
                if (e.parameters == null || e.parameters.isEmpty()) return false;
                for (ISort.IParameter p: parametersIn(e.sort.resultSort(), new LinkedList<ISort.IParameter>())) {
                    if (e.parameters.contains(p)) return true;
                }
                return false;
            }
        }
        return false;
    }

    /** Whether the sort contains a sort parameter. */
    public static boolean containsParameter(ISort sort) {
        return !parametersIn(sort, new LinkedList<ISort.IParameter>()).isEmpty();
    }

    /** Adds to found, in order of first occurrence, the (declared) sort parameters the sort contains, including
     *  those a sort name stands for (declare-sort-parameter); returns found. */
    public static List<ISort.IParameter> parametersIn(ISort sort, List<ISort.IParameter> found) {
        if (sort instanceof ISort.IApplication) sort = ((ISort.IApplication) sort).expand();
        if (sort instanceof ISort.IParameter) {
            ISort.IParameter p = ((ISort.IParameter) sort).declared();
            if (!found.contains(p)) found.add(p);
        } else if (sort instanceof ISort.IApplication) {
            for (ISort p: ((ISort.IApplication) sort).parameters()) parametersIn(p, found);
        }
        return found;
    }

    /** The signature of the arity-n function name, instantiated so that its result sort is
     * resultSort (a par entry's parameters are bound by unification), or null if there is no
     * such function or its result sort cannot be resultSort. Used for constructor patterns,
     * whose sort comes from the match scrutinee. */
    public /*@Nullable*/ IFcnSort lookupInstance(int arity, IIdentifier name, ISort resultSort) {
        for (Map<Content.Name,List<Entry>> set: symStack) {
            List<Entry> entrylist = set.get(Content.name(name));
            if (entrylist == null) continue;
            for (Entry e: entrylist) {
                if (e.sort.argSorts().length != arity) continue;
                if (e.parameters == null) {
                    if (resultSort.sameSort(e.sort.resultSort())) return e.sort;
                    continue;
                }
                try {
                    return (IFcnSort) e.sort.substitute(unify(e.sort.resultSort(), resultSort, new HashMap<ISort.IParameter,ISort>()));
                } catch (NoMatch nm) {
                    // try the next entry
                }
            }
            return null;
        }
        return null;
    }

    /** Attempts to unify a (possibly parameter-containing) declared sort against a concrete
     * actual sort, extending the given bindings with any newly-discovered parameter
     * bindings. Returns the (possibly extended) bindings on success -- a new map is returned
     * rather than mutating the argument in place, so callers must use the return value.
     * Throws NoMatch, describing the specific mismatch, if the two cannot be unified (a
     * structural mismatch, or a parameter that would need two different bindings). */
    private Map<ISort.IParameter,ISort> unify(ISort declared, ISort actual, Map<ISort.IParameter,ISort> bindings) {
        // Application.sameSort() always expands both sides before comparing (folding e.g. a ->
        // sort still in its flat, un-folded :right-assoc-sugar form -- see the comment on
        // Sort.Application.expand()); unify() does its own structural walk instead of
        // delegating to sameSort(), so it needs the same normalization explicitly, or a still-
        // flat actual sort (e.g. a declare-fun's raw, un-folded stored sort) silently fails to
        // unify against a canonically-shaped declared pattern like (-> A B).
        if (actual instanceof ISort.IApplication) actual = ((ISort.IApplication) actual).expand();
        if (declared instanceof ISort.IApplication) declared = ((ISort.IApplication) declared).expand();
        if (declared instanceof ISort.IParameter) {
            ISort bound = bindings.get(((ISort.IParameter) declared).declared());
            if (bound == null) {
                Map<ISort.IParameter,ISort> next = new HashMap<ISort.IParameter,ISort>(bindings);
                next.put(((ISort.IParameter) declared).declared(), actual);
                return next;
            }
            if (!bound.sameSort(actual)) {
                throw new NoMatch("has sort " + smtConfig.defaultPrinter.toString(actual)
                        + ", expected " + smtConfig.defaultPrinter.toString(bound) + " (to match an earlier argument)");
            }
            return bindings;
        }
        // A nullary sort (e.g. Int) is a sort, not a family: compared by equality below
        if (declared instanceof ISort.IApplication && !((ISort.IApplication) declared).parameters().isEmpty()) {
            ISort.IApplication da = (ISort.IApplication) declared;
            if (!(actual instanceof ISort.IApplication) || !Content.same(da.family(), ((ISort.IApplication)actual).family())) {
                throw new NoMatch("has sort " + smtConfig.defaultPrinter.toString(actual)
                        + ", expected sort family " + smtConfig.defaultPrinter.toString(da.family()));
            }
            ISort.IApplication aa = (ISort.IApplication) actual;
            List<ISort> dparams = da.parameters();
            List<ISort> aparams = aa.parameters();
            if (dparams.size() != aparams.size()) {
                throw new NoMatch("has sort " + smtConfig.defaultPrinter.toString(actual)
                        + ", expected sort family " + smtConfig.defaultPrinter.toString(da.family()));
            }
            Map<ISort.IParameter,ISort> current = bindings;
            for (int i = 0; i < dparams.size(); i++) {
                current = unify(dparams.get(i), aparams.get(i), current);
            }
            return current;
        }
        if (!declared.sameSort(actual)) {
            throw new NoMatch("has sort " + smtConfig.defaultPrinter.toString(actual)
                    + ", expected " + smtConfig.defaultPrinter.toString(declared));
        }
        return bindings;
    }

    /** The NoMatch for an n-ary associative application that fails at the given argument or
     * nested application. */
    private NoMatch assocMismatch(String direction, String nm, String where, String reason) {
        return new NoMatch(direction + "-associative application of " + nm + " fails at " + where + ": " + reason);
    }

    private String sortMismatch(ISort actual, ISort expected) {
        return "has sort " + smtConfig.defaultPrinter.toString(actual)
                + ", expected " + smtConfig.defaultPrinter.toString(expected);
    }

    /** Returns true if the entry contains a value for the given attribute name (e.g.
     *  ":left-assoc"). Deliberately takes the name as a String and compares against each
     *  attribute's keyword by value rather than requiring callers to build/compare IKeyword
     *  objects: every call site here passes a literal attribute name, and the list scanned is
     *  always tiny, so there is no correctness or performance benefit to keyword-object lookup
     *  -- just more ceremony at each call site. See issue #36. */
    /** The function attributes with predefined meaning (SMT-LIB 3.7) */
    static public final List<String> ASSOC_ATTRIBUTES = List.of(":left-assoc", ":right-assoc", ":chainable", ":pairwise");

    /** Checks an entry's :left-assoc, :right-assoc, :chainable and :pairwise attributes (#217):
     *  each takes no value, at most one is present, and the rank fits it -- (A B A), (A B B) or
     *  (A A Bool). For a par entry, the result must unify with argument 1 (or 2) of a copy with
     *  fresh parameters, which accepts HO-Core's (@ (-> A B) A B :left-assoc). Other attributes
     *  are user-defined and allowed. Returns an error message, or null if all is well. */
    public /*@Nullable*/ String checkAttributes(Entry entry) {
        if (entry.attributes == null) return null;
        String nm = smtConfig.defaultPrinter.toString(entry.name);
        String found = null;
        for (IExpr.IAttribute<?> a: entry.attributes) {
            String kw = a.keyword().value();
            if (!ASSOC_ATTRIBUTES.contains(kw)) continue;
            if (a.attrValue() != null) return "The " + kw + " attribute takes no value (declaration of " + nm + ")";
            if (found != null) return "The declaration of " + nm + " has more than one of :left-assoc, :right-assoc, :chainable and :pairwise";
            found = kw;
        }
        if (found == null) return null;
        ISort[] args = entry.sort.argSorts();
        if (args.length != 2) return "The " + found + " attribute of " + nm + " needs exactly two argument sorts";
        ISort result = entry.sort.resultSort();
        boolean ok;
        String form;
        if (found.equals(":left-assoc") || found.equals(":right-assoc")) {
            boolean left = found.equals(":left-assoc");
            form = left ? "(A B A)" : "(A B B)";
            ISort arg = args[left ? 0 : 1];
            if (entry.parameters == null || entry.parameters.isEmpty()) {
                ok = result.sameSort(arg);
            } else {
                Map<ISort.IParameter,ISort> fresh = new HashMap<ISort.IParameter,ISort>();
                for (ISort.IParameter p: entry.parameters) fresh.put(p, smtConfig.sortFactory.createSortParameter(p.symbol()));
                ok = unifiable(result, arg.substitute(fresh), new HashMap<ISort.IParameter,ISort>());
            }
        } else {
            form = "(A A Bool)";
            ok = args[0].sameSort(args[1]) && result.isBool();
        }
        return ok ? null : "The " + found + " attribute of " + nm + " needs a rank of the form " + form;
    }

    /** Two-sided unification of sorts (parameters on either side), extending the substitution s */
    private boolean unifiable(ISort a, ISort b, Map<ISort.IParameter,ISort> s) {
        a = resolve(a, s);
        b = resolve(b, s);
        if (a instanceof ISort.IParameter) return a.sameSort(b) || bind((ISort.IParameter) a, b, s);
        if (b instanceof ISort.IParameter) return bind((ISort.IParameter) b, a, s);
        if (a instanceof ISort.IApplication && b instanceof ISort.IApplication) {
            ISort.IApplication aa = (ISort.IApplication) a;
            ISort.IApplication bb = (ISort.IApplication) b;
            if (!Content.same(aa.family(), bb.family()) || aa.parameters().size() != bb.parameters().size()) return false;
            for (int i = 0; i < aa.parameters().size(); i++) {
                if (!unifiable(aa.parameters().get(i), bb.parameters().get(i), s)) return false;
            }
            return true;
        }
        return a.sameSort(b);
    }

    private static ISort resolve(ISort x, Map<ISort.IParameter,ISort> s) {
        while (true) {
            if (x instanceof ISort.IApplication) x = ((ISort.IApplication) x).expand();
            if (!(x instanceof ISort.IParameter) || !s.containsKey(((ISort.IParameter) x).declared())) return x;
            x = s.get(((ISort.IParameter) x).declared());
        }
    }

    private static boolean bind(ISort.IParameter p, ISort t, Map<ISort.IParameter,ISort> s) {
        if (occurs(p, t, s)) return false;
        s.put(p.declared(), t);
        return true;
    }

    private static boolean occurs(ISort.IParameter p, ISort t, Map<ISort.IParameter,ISort> s) {
        t = resolve(t, s);
        if (t.sameSort(p)) return true;   // a parameter, or a use of it (#231)
        if (t instanceof ISort.IApplication) {
            for (ISort c: ((ISort.IApplication) t).parameters()) if (occurs(p, c, s)) return true;
        }
        return false;
    }

    private boolean hasAttribute(Entry entry, String attr) {
        if (entry.attributes != null) {
            for (IExpr.IAttribute<?> a: entry.attributes) {
                if (a.keyword().value().equals(attr)) return true;
            }
        }
        return false;
    }

    /** Adds the given entry to the symbol table.
     * @param entry the Entry to add
     */
    public void add(Entry entry, boolean global) {
        // A declaration over sort parameters (declare-sort-parameter) is polymorphic in them:
        // each use instantiates them (SMT-LIB 2.7, 3.6.3)
        if (entry.parameters == null) {
            List<ISort.IParameter> params = new LinkedList<ISort.IParameter>();
            for (ISort s: entry.sort.argSorts()) parametersIn(s, params);
            parametersIn(entry.sort.resultSort(), params);
            if (!params.isEmpty()) entry.parameters = params;
        }
        Map<Content.Name,List<Entry>> lnames = names;
        if (global) {
            lnames = symStack.get(symStack.size()-1);
        }
        List<Entry> entrylist = lnames.get(Content.name(entry.name));
        if (entrylist == null) {
            entrylist = new LinkedList<Entry>();
            lnames.put(Content.name(entry.name),entrylist);
        }
        entrylist.add(entry);
    }

    /** Adds the given entry to the symbol table; if overload is false and the 
     * identifier in the entry is already in the table,
     * the method returns false (without changing the symbol table); 
     * otherwise the entry is added and the
     * method returns true
     * 
     * @param entry the Entry to add
     */
    public boolean add(Entry entry, boolean global, boolean overload) {
        // Check if the entry is already present in any scope;
        // return false if it is.  Allow overloading if overload is true.
        if (!overload) {
            for (Map<Content.Name,List<Entry>> set: symStack) {
                if (set.get(Content.name(entry.name)) != null) {
                    return false;
                }
            }
        }
        // Symbol is not present or overloading is allowed, so add it
        add(entry, global);
        return true;
    }
}
