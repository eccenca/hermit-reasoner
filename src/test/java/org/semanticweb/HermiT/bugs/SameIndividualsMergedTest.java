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
 * Individuals were only tested for being the same as the one they were merged into in the first
 * model: i3 and i8 were both merged into i20, which may be i8 or i17, so i3 = i20 and i8 = i20
 * were tested and don't hold, but i3 = i8 (i3 is a C4 and a C8, so i8, as i17 isn't a C8) wasn't.
 */
public class SameIndividualsMergedTest {

    private static final String NS = "urn:test#";

    @Test
    public void shouldFindTheSameIndividualsMergedIntoTheSameNode() throws OWLOntologyCreationException {
        for (boolean precompute : new boolean[] { true, false }) {
            for (int run = 0; run < 10; run++) {
                OWLOntologyManager man = OWLManager.createOWLOntologyManager();
                OWLDataFactory df = man.getOWLDataFactory();
                OWLOntology ont = man.createOntology(IRI.create("urn:test"));
                OWLClass c1 = df.getOWLClass(IRI.create(NS + "C1"));
                OWLClass c4 = df.getOWLClass(IRI.create(NS + "C4"));
                OWLClass c8 = df.getOWLClass(IRI.create(NS + "C8"));
                OWLClass c9 = df.getOWLClass(IRI.create(NS + "C9"));
                OWLClass c10 = df.getOWLClass(IRI.create(NS + "C10"));
                OWLClass c12 = df.getOWLClass(IRI.create(NS + "C12"));
                OWLClass c14 = df.getOWLClass(IRI.create(NS + "C14"));
                OWLObjectProperty q = df.getOWLObjectProperty(IRI.create(NS + "q"));
                OWLNamedIndividual i3 = df.getOWLNamedIndividual(IRI.create(NS + "i3"));
                OWLNamedIndividual i8 = df.getOWLNamedIndividual(IRI.create(NS + "i8"));
                OWLNamedIndividual i17 = df.getOWLNamedIndividual(IRI.create(NS + "i17"));
                OWLNamedIndividual i20 = df.getOWLNamedIndividual(IRI.create(NS + "i20"));
                ont.add(df.getOWLSubClassOfAxiom(c1, c4));
                ont.add(df.getOWLEquivalentClassesAxiom(c12, df.getOWLObjectUnionOf(df.getOWLObjectComplementOf(c9), df.getOWLObjectSomeValuesFrom(q, c14))));
                ont.add(df.getOWLSubClassOfAxiom(c12, df.getOWLObjectIntersectionOf(df.getOWLObjectIntersectionOf(c4, c8), df.getOWLObjectSomeValuesFrom(q, c10))));
                ont.add(df.getOWLSubClassOfAxiom(c4, df.getOWLObjectOneOf(i17, i8)));
                ont.add(df.getOWLClassAssertionAxiom(df.getOWLObjectComplementOf(c8), i17));
                ont.add(df.getOWLClassAssertionAxiom(c1, i20));
                ont.add(df.getOWLClassAssertionAxiom(df.getOWLObjectSomeValuesFrom(q, c14), i3));
                OWLReasoner reasoner = new ReasonerFactory().createReasoner(ont);
                if (precompute)
                    reasoner.precomputeInferences(InferenceType.SAME_INDIVIDUAL);
                assertEquals(set("i3", "i8"), same(reasoner, i3));
                assertEquals(set("i3", "i8"), same(reasoner, i8));
                assertEquals(set("i20"), same(reasoner, i20));
                assertEquals(set("i17"), same(reasoner, i17));
                reasoner.dispose();
            }
        }
    }

    @Test
    public void shouldNotTakeTheInstancesOfAnEnumerationForTheSame() throws OWLOntologyCreationException {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        OWLClass color = df.getOWLClass(IRI.create(NS + "Color"));
        ont.add(df.getOWLEquivalentClassesAxiom(color, df.getOWLObjectOneOf(df.getOWLNamedIndividual(IRI.create(NS + "red")),
            df.getOWLNamedIndividual(IRI.create(NS + "green")), df.getOWLNamedIndividual(IRI.create(NS + "blue")))));
        for (int i = 0; i < 50; i++)
            ont.add(df.getOWLClassAssertionAxiom(color, df.getOWLNamedIndividual(IRI.create(NS + "x" + i))));
        OWLReasoner reasoner = new ReasonerFactory().createReasoner(ont);
        reasoner.precomputeInferences(InferenceType.SAME_INDIVIDUAL);
        for (OWLNamedIndividual individual : ont.getIndividualsInSignature())
            assertEquals(set(individual.getIRI().getShortForm()), same(reasoner, individual));
    }

    private static Set<String> set(String... names) {
        return new TreeSet<>(Arrays.asList(names));
    }

    private static Set<String> same(OWLReasoner reasoner, OWLNamedIndividual individual) {
        return reasoner.getSameIndividuals(individual).entities().map(i -> i.getIRI().getShortForm())
            .collect(Collectors.toCollection(TreeSet::new));
    }
}
