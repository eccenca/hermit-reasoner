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

import static org.junit.Assert.assertEquals;

import java.util.Arrays;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import org.junit.Test;
import org.semanticweb.HermiT.ReasonerFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.InferenceType;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

/**
 * Realisation took the types of the node an individual was merged into as known types of the
 * individual, also when the merge was one of several choices: i14 is i21 or i9, and the model
 * that merged it with i9 (or i21) made i9 (or i21) a C7 and a C12, which isn't entailed. Which of
 * the two depended on hash order, so the result varied between runs.
 */
public class NondeterministicMergeTypesTest {

    private static final String NS = "urn:test#";

    @Test
    public void shouldNotTakeTheTypesOfANondeterministicMergeAsKnown() throws OWLOntologyCreationException {
        for (int run = 0; run < 10; run++) {
            OWLOntologyManager man = OWLManager.createOWLOntologyManager();
            OWLDataFactory df = man.getOWLDataFactory();
            OWLOntology ont = man.createOntology(IRI.create("urn:test"));
            OWLClass c7 = df.getOWLClass(IRI.create(NS + "C7"));
            OWLClass c12 = df.getOWLClass(IRI.create(NS + "C12"));
            OWLNamedIndividual i9 = df.getOWLNamedIndividual(IRI.create(NS + "i9"));
            OWLNamedIndividual i14 = df.getOWLNamedIndividual(IRI.create(NS + "i14"));
            OWLNamedIndividual i21 = df.getOWLNamedIndividual(IRI.create(NS + "i21"));
            ont.add(df.getOWLSubClassOfAxiom(c12, df.getOWLObjectOneOf(i21, i9)));
            ont.add(df.getOWLSubClassOfAxiom(c7, c12));
            ont.add(df.getOWLClassAssertionAxiom(c7, i14));
            OWLReasoner reasoner = new ReasonerFactory().createReasoner(ont);
            reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY, InferenceType.CLASS_ASSERTIONS);
            assertEquals(set("C12", "C7", "Thing"), types(reasoner, i14));
            assertEquals(set("Thing"), types(reasoner, i9));
            assertEquals(set("Thing"), types(reasoner, i21));
        }
    }

    private static Set<String> set(String... names) {
        return new TreeSet<>(Arrays.asList(names));
    }

    private static Set<String> types(OWLReasoner reasoner, OWLNamedIndividual individual) {
        return reasoner.getTypes(individual, false).entities().map(c -> c.getIRI().getShortForm())
            .collect(Collectors.toCollection(TreeSet::new));
    }
}
