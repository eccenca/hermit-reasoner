/* Copyright 2026 by eccenca GmbH

   This file is part of HermiT.

   HermiT is free software: you can redistribute it and/or modify
   it under the terms of the GNU Lesser General Public License as published by
   the Free Software Foundation, either version 3 of the License, or
   (at your option) any later version.

   HermiT is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU Lesser General Public License for more details.

   You should have received a copy of the GNU Lesser General Public License
   along with HermiT.  If not, see <http://www.gnu.org/licenses/>.
*/
package org.semanticweb.HermiT.bugs;

import static org.junit.Assert.assertTrue;

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyCreationException;
import org.semanticweb.owlapi.reasoner.InferenceType;

/**
 * After a test on the model of the ABox fell back to a test from scratch, the next tests were done
 * from scratch, and on this random ontology an instance test from scratch took 70 million
 * iterations (more than 2 minutes), where it took few on the model. A test from scratch instead of
 * one on the model, and a test on the model, are now done the other way after four times the
 * iterations of building the model, plus 10,000.
 */
public class ABoxModelTestLimitTest {

    @Test(timeout = 60000)
    public void shouldRealiseWithinAMinute() throws OWLOntologyCreationException {
        OWLOntology o = OWLManager.createOWLOntologyManager()
            .loadOntologyFromOntologyDocument(getClass().getResourceAsStream("abox-model-test-limit.ofn"));
        Reasoner reasoner = new Reasoner(new Configuration(), o);
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY, InferenceType.CLASS_ASSERTIONS);
        assertTrue(reasoner.isConsistent());
        reasoner.dispose();
    }
}
