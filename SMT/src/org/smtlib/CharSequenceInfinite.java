/*
 * This file is part of the SMT project.
 * Copyright 2010 David R. Cok
 * Created August 2010
 */
package org.smtlib;

import java.io.IOException;
import java.nio.CharBuffer;

/** This class implements a CharSequence that obtains its characters from a source of characters
 * of unknown length; it also provides some functionality to retain the characters and compute line numbers.  
 * <P>
 * The characters 
 * read are held in an internal char array, whose size grows as needed; it starts as initialSize and
 * is expanded to currentSize*sizeMultiple + sizeIncrease whenever needed, up to maxBufferSize; input
 * longer than that is an error.
 * <P>
 * The CharSequenceReader is an unconventional CharSequence in that its length() is not known; 
 * whether this will cause problems
 * in some uses of the CharSequenceReader is unknown.  The user should not use the value of length()
 * directly; it seems to work in the ways it is called from Pattern.matcher.
 * @author David R. Cok
 *
 */
public abstract class CharSequenceInfinite implements CharSequence {

    /** This interface is used to create prompters.  A CharSequenceInfinite object needs on occasion to
     * obtain new input, which it does by calling readChars().  readChars() invokes the prompter to 
     * communicate to the source of input that more data is needed.  As an example, if the input comes from
     * interactive input, the prompter may print out prompt characters.
     */
    public static interface IPrompter {
        /** Implement this call-back to do whatever user actions are needed to
         * cause more input to be available.
         */
        void prompt();
    }

    /** The prompter object */
    public /*@Nullable*/ IPrompter prompter = null;

    /** Constructor for a new instance
     * 
     * @param initialSize the beginning size of the internal char array
     * @param sizeIncrease the amount to add to the current size of the internal char array when the array needs expanding
     * @param sizeMultiple the factor by which to multiply the current size of the internal char array when it needs expanding
     */
    //@ requires initialSize > 0 && sizeIncrease >= 0 && sizeMultiple >= 1;
    //@ requires !(sizeIncrease == 0 && sizeMultiple == 1)
    public CharSequenceInfinite(int initialSize, int sizeIncrease, double sizeMultiple) {
        this.sizeIncrease = sizeIncrease;
        this.sizeMultiple = sizeMultiple;
        buf = new char[initialSize];
        this.amountRead = 0;
        this.length = Integer.MAX_VALUE;
    }

    /** The amount by which to increase the internal char array when needed */
    //@ invariant sizeIncrease >= 0;
    protected int sizeIncrease;

    /** The factor by which to increase the size of the internal char array when needed */
    //@ invariant sizeMultiple >= 1 && (sizeIncrease==0 ==> sizeMultiple > 1);
    protected double sizeMultiple;

    /** The largest array the JVM can be relied on to allocate (as in the JDK's own collections) */
    public static final int MAX_BUFFER_SIZE = Integer.MAX_VALUE - 8;

    /** The largest the internal char array may grow; input beyond it is an error (#192 item 14) */
    //@ invariant maxBufferSize > 0;
    protected int maxBufferSize = MAX_BUFFER_SIZE;

    /** The internal char array that holds characters as they are read */
    protected char /*@NonNull*/[] buf;

    /** The number of characters read so far (and in the char array) */
    //@ invariant amountRead >= 0 && amountRead <= buf.length;
    protected int amountRead;

    /** The implicit length of the CharSequence; note that this length may change as characters are read */
    //@ invariant length >= 0 && length >= amountRead;
    protected int length;

    /** Whether the end of input has been reached; length is then the number of characters in the input */
    protected boolean atEnd = false;

    /** Thrown by charAt for an index at or beyond the end of input, once it is known; every character of the
     *  input, whatever its value, is data (#240) */
    public static class EndOfInputException extends IndexOutOfBoundsException {
        private static final long serialVersionUID = 1L;

        /** Creates an exception for an attempt to read at {@code index}. */
        public EndOfInputException(int index) {
            super("Index " + index + " is at or beyond the end of input");
        }
    }

    //@ constraint (\forall int i; 0 <= i < \old(amountRead); \old(buf[i]) == buf[i]);
    //@ constraint amountRead >= \old(amountRead);

    /** Returns the char at the given index; this may block while input is read if the char has
     * not been read before.  An IOException that occurs while reading input is converted to an
     * undeclared RuntimeException. An index at or beyond the end of input throws EndOfInputException;
     * length() is then the length of the input.
     */
    //@ requires index >= 0;
    //@ assigns buf, buf[amountRead..], amountRead, length, atEnd;
    //@ ensures index < amountRead;
    //@ signals (EndOfInputException) atEnd && index >= length;
    @Override
    public char charAt(int index) {
        if (index >= amountRead) {
            if (atEnd) throw new EndOfInputException(index);
            if (index >= buf.length) {
                // We need +1 because one needs a buffer of at least size 2 to include index=1
                // We add an additional +1 for slack
                // (in long, as index + 2 can exceed Integer.MAX_VALUE)
                expandBuffer(index + 2L);
            }
            try {
                while (amountRead <= index) {
                    if (!readChars()){
                        atEnd = true;
                        length = amountRead;
                        throw new EndOfInputException(index);
                    }
                }
            } catch (IOException e) {
                // Note: we catch IOException and turn it into a RuntimeException
                // (so it does not have to be declared) because the inherited 
                // signature for charAt(int) does not declare any thrown exceptions
                throw new RuntimeException(e);
            }
        }
        return buf[index];
    }

    /** Reads more characters into the buffer; may block until some are read;
     * returns false if end of input has been reached,
     * in which case no additional chars should have been read.  Does not expand the
     * buffer, so the buffer must have extra space in it when readChars() is called.
     * @return true if characters were read, false if no chars were read and end of input was reached
     */
    //@ requires buf.length > amountRead;
    //@ modifies buf,buf[amountRead..],amountRead;
    //@ ensures \result => amountRead > \old(amountRead);
    //@ ensures !\result ==> amountRead == \old(amountRead);
    //@ ensures buf[0..\old(amountRead)-1] == \old(buf[0..amountRead-1]);
    abstract protected boolean readChars() throws java.io.IOException ;

    /** This expands the buffer to be at least as large as the argument, and at most maxBufferSize; the
     * buffer is expanded even if it is already of adequate size. The growth is computed in double and
     * long and capped before narrowing to int, so it cannot overflow.
     *
     * @param newSize minimum size of the expanded buffer
     */
    //@ requires newSize > 0;
    //@ modifies buf;
    //@ ensures buf.length >= newSize && buf.length > \old(buf.length) && buf.length <= maxBufferSize;
    //@ ensures (\forall int i; 0<=i && i<amountRead; buf[i] == \old(buf[i]));
    //@ signals (RuntimeException) newSize > maxBufferSize;
    private void expandBuffer(long newSize) {
        if (newSize > maxBufferSize) {
            throw new RuntimeException(new IOException("The input is longer than the allowed maximum of "
                    + maxBufferSize + " characters"));
        }
        long newlength = buf.length;
        do {
            double grown = Math.ceil(newlength*sizeMultiple + sizeIncrease);
            // +100 if sizeMultiple and sizeIncrease do not grow it; at most maxBufferSize
            newlength = Math.min(maxBufferSize, grown > newlength ? (long) grown : newlength + 100);
        } while (newSize > newlength);
        char[] nbuf = new char[Math.toIntExact(newlength)]; // throws, rather than wraps, if the cap ever exceeds int
        System.arraycopy(buf,0,nbuf,0,amountRead);
        buf = nbuf;
    }

    /** Returns the length of the CharSequence; for this implementation, the return value is at
     * least as great as the unknown length of the CharSequence.  The value is correct once the
     * end of input has been reached.
     * @return the length of the CharSequence
     */
    @Override
    public int length() {
        return this.length;
    }

    /** Returns a subsequence of this CharSequence, of length end-start.
     * CAUTION: This method can wrap a portion of the internal char array, but then
     * the char array can be expanded, allocating a new char array - so just don't rely on
     * changes to the sub-sequence to be reflected in the parent array.
     * @param start the starting index of the subsequence
     * @param end one past the last character included in the subsequence
     * 
     */
    @Override
    public CharSequence subSequence(int start, int end) {
        if (end > start) charAt(end-1); // Just to be sure it has been read
        return CharBuffer.wrap(buf,start,end-start);
    }
}
