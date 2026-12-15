package org.smtlib.test;

import org.junit.Assert;
import org.junit.Test;
import org.smtlib.IPos;
import org.smtlib.ISource;
import org.smtlib.impl.Pos;

/** Pos.span: the range from the start of one position to the end of another (#207 B3) */
public class PosSpanTests {

    private final ISource src = new Pos.Source("(a b c)", null);

    @Test
    public void spansFirstToLast() {
        IPos span = Pos.span(new Pos(1, 2, src), new Pos(5, 6, src));
        Assert.assertEquals(1, span.charStart());
        Assert.assertEquals(6, span.charEnd());
        Assert.assertSame(src, span.source());
    }

    @Test
    public void onePosition() {
        IPos p = new Pos(3, 4, src);
        IPos span = Pos.span(p, p);
        Assert.assertEquals(3, span.charStart());
        Assert.assertEquals(4, span.charEnd());
        Assert.assertSame(src, span.source());
    }

    @Test
    public void unknownEndIsUnknownSpan() {
        Assert.assertNull(Pos.span(null, new Pos(5, 6, src)));
        Assert.assertNull(Pos.span(new Pos(1, 2, src), null));
    }
}
