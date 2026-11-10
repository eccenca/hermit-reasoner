package org.semanticweb.HermiT.tableau;

/**
 * Thrown by a test whose model has grown past the limit set with Tableau.setLargeModelLimit: most of its tree nodes
 * are in subtrees of nodes that were blocked only after they were expanded. The reasoner then repeats the
 * computation with individual reuse, which builds no such subtrees.
 */
public class LargeModelException extends RuntimeException {
    private static final long serialVersionUID=-1306391856278741592L;

    /**
     * @param message message
     */
    public LargeModelException(String message) {
        super(message);
    }
}
