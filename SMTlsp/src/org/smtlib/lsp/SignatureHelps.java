package org.smtlib.lsp;

import org.eclipse.lsp4j.ParameterInformation;
import org.eclipse.lsp4j.SignatureHelp;
import org.eclipse.lsp4j.SignatureInformation;
import org.eclipse.lsp4j.jsonrpc.messages.Either;
import org.smtlib.SMT;

import java.util.ArrayList;
import java.util.List;

/**
 * Signature help inside a function application: the signatures of the application's head (from the
 * symbol table at the end of checking), written "(f S1 S2) R", with the argument being typed active
 */
final class SignatureHelps {

    private SignatureHelps() {}

    static SignatureHelp at(SMT.Configuration config, String text, int offset, ParsedDocument doc) {
        if (doc == null) return null;
        Completions.Context ctx = Completions.context(config, text, offset);
        if (ctx.open().isEmpty()) return null;
        Completions.Open inner = ctx.open().peek();
        if (inner.head == null) return null;
        List<List<String>> sigs = doc.index().signatures(inner.head);
        if (sigs.isEmpty()) return null;
        // the argument being typed: as many elements follow the head (a partly typed atom is not yet one)
        int arg = Math.max(0, inner.elements.size() - 1);
        List<SignatureInformation> infos = new ArrayList<>();
        int active = -1;   // the first signature with room for the argument being typed
        for (int i = 0; i < sigs.size(); i++) {
            List<String> sig = sigs.get(i);
            int n = sig.size() - 1;
            StringBuilder label = new StringBuilder("(").append(inner.head);
            List<ParameterInformation> params = new ArrayList<>();
            for (int k = 0; k < n; k++) {
                label.append(' ');
                int start = label.length();
                label.append(sig.get(k));
                ParameterInformation p = new ParameterInformation();
                p.setLabel(Either.forRight(new org.eclipse.lsp4j.jsonrpc.messages.Tuple.Two<>(start, label.length())));
                params.add(p);
            }
            label.append(") ").append(sig.get(n));
            SignatureInformation info = new SignatureInformation(label.toString());
            info.setParameters(params);
            infos.add(info);
            if (active < 0 && arg < n) active = i;
        }
        return new SignatureHelp(infos, Math.max(active, 0), arg);
    }
}
