package org.smtlib;

/** This interface represents the general class of attribute values; 
 * that is, it is the super-interface of any class that may be an attribute value;
 * in the abstract syntax it has no particular structure, though it does include
 * true, false, string literals, numerals, and various pre-defined constants.
 * <p>
 * The standard form of a compound (parenthesized) value is an {@link org.smtlib.sexpr.ISexpr.ISeq}, which is
 * what the parser produces (#187). The one exception is the {@code :pattern} attribute of an annotated term,
 * whose value is an {@link IExpr.IPatternTerms} ({@link IExpr.IFactory#patternTerms}); the type checker
 * rejects an s-expression there. The API also accepts other values, such as a term, which print as the same
 * text. Consumers (printer, type checker, solver adapters) rely on no structure in a compound value other
 * than a :pattern: they only print it.
 */
public interface IAttributeValue extends IResponse, IPos.IPosable {
    @Override default boolean isOK()    { return false; }
    @Override default boolean isError() { return false; }
}
