package org.semanticweb.HermiT.bugs;

import static org.junit.Assert.assertNotEquals;
import static org.junit.Assert.assertTrue;

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.OWLOntologyCreationException;
import org.semanticweb.owlapi.util.Version;

/**
 * The version was hard-coded as 1.4.1.513, also in later releases; it now comes from the project's
 * version (0.0.0.0 if that can't be read).
 */
public class ReasonerVersionTest {

    @Test
    public void shouldReportTheProjectVersion() throws OWLOntologyCreationException {
        Version version = new Reasoner(new Configuration(), OWLManager.createOWLOntologyManager().createOntology()).getReasonerVersion();
        // Version has no equals()
        String numbers = version.getMajor() + "." + version.getMinor() + "." + version.getPatch() + "." + version.getBuild();
        assertNotEquals("1.4.1.513", numbers);
        assertTrue(numbers, numbers.startsWith("1.4."));
    }
}
