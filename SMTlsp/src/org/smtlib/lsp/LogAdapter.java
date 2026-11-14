package org.smtlib.lsp;

import org.smtlib.IResponse;
import org.smtlib.Log;

/** A {@link Log.IListener} that ignores everything; subclasses override what they need */
class LogAdapter implements Log.IListener {
    @Override public void logOut(String msg) {}
    @Override public void logOutNoln(String msg) {}
    @Override public void logOut(IResponse result) {}
    @Override public void logError(String msg) {}
    @Override public void logError(IResponse.IError result) {}
    @Override public void logDiag(String msg) {}
    @Override public void indent(String chars) {}
}
