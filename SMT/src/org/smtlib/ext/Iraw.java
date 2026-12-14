/*
 * This file is part of the SMT project.
 * Copyright 2026 David R. Cok
 */
package org.smtlib.ext;

import org.smtlib.ICommand;

/** The raw command: text sent to the solver unchanged (#173) */
public interface Iraw extends ICommand {
    /** The text sent to the solver */
    String text();
}
