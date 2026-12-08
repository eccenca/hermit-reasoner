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

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.model.DLOntology;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;

/**
 * The DL clauses, facts and individuals of the same ontology came in a different order in every
 * run: OWLAPI's collections of axioms, and HermiT's hash sets of its own objects, which had
 * identity hash codes. The search, and so the time a test takes, depends on this order; with
 * linked individuals it varied by more than an order of magnitude between runs.
 */
public class DeterministicOrderTest {

    private static final String NS = "urn:test#";

    @Test
    public void shouldGiveTheSameOrderForTheSameOntology() throws OWLOntologyCreationException {
        String first = order();
        for (int run = 0; run < 5; run++)
            assertEquals(first, order());
    }

    private static String order() throws OWLOntologyCreationException {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        OWLObjectProperty p = df.getOWLObjectProperty(IRI.create(NS + "p"));
        for (int i = 0; i < 30; i++) {
            OWLClass c = df.getOWLClass(IRI.create(NS + "C" + i));
            OWLClass d = df.getOWLClass(IRI.create(NS + "C" + (i + 1)));
            ont.add(df.getOWLSubClassOfAxiom(c, df.getOWLObjectUnionOf(d, df.getOWLObjectSomeValuesFrom(p, d))));
            OWLNamedIndividual a = df.getOWLNamedIndividual(IRI.create(NS + "a" + i));
            ont.add(df.getOWLClassAssertionAxiom(c, a));
            ont.add(df.getOWLObjectPropertyAssertionAxiom(p, a, df.getOWLNamedIndividual(IRI.create(NS + "a" + (i + 1)))));
        }
        DLOntology dlOntology = new Reasoner(new Configuration(), ont).getDLOntology();
        return dlOntology.getDLClauses() + "\n" + dlOntology.getPositiveFacts() + "\n" + dlOntology.getAllIndividuals();
    }
}
