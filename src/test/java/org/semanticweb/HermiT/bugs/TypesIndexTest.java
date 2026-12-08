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

import java.util.stream.Collectors;
import java.util.stream.Stream;

import org.junit.Test;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.InferenceType;

/**
 * The search for the types of an individual, and the check whether it is already known below a
 * concept, go through the concepts it has been added to as a known or possible instance, instead
 * of through the whole hierarchy: with many concepts, e.g. 8,000 subclasses of one class with an
 * instance each, realisation took time quadratic in their number.
 */
public class TypesIndexTest {

    private static final String NS = "urn:test#";
    private static final int SUBCLASSES = 300;

    private final OWLOntologyManager man = OWLManager.createOWLOntologyManager();
    private final OWLDataFactory df = man.getOWLDataFactory();

    private OWLClass c(String name) {
        return df.getOWLClass(IRI.create(NS + name));
    }

    private OWLNamedIndividual i(String name) {
        return df.getOWLNamedIndividual(IRI.create(NS + name));
    }

    private static String names(Stream<? extends OWLEntity> entities) {
        return entities.map(e -> e.getIRI().getShortForm()).sorted().collect(Collectors.joining(" "));
    }

    private OWLOntology wideOntology() throws OWLOntologyCreationException {
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        ont.add(df.getOWLSubClassOfAxiom(c("A"), c("Top")));
        for (int k = 0; k < SUBCLASSES; k++) {
            ont.add(df.getOWLSubClassOfAxiom(c("C" + k), c("A")));
            ont.add(df.getOWLClassAssertionAxiom(c("C" + k), i("i" + k)));
        }
        // D is equivalent to C7, so their node has one representative
        ont.add(df.getOWLEquivalentClassesAxiom(c("D"), c("C7")));
        ont.add(df.getOWLClassAssertionAxiom(c("D"), i("d")));
        // several types, asserted at different levels
        ont.add(df.getOWLClassAssertionAxiom(c("C1"), i("both")));
        ont.add(df.getOWLClassAssertionAxiom(c("C2"), i("both")));
        ont.add(df.getOWLClassAssertionAxiom(c("A"), i("both")));
        ont.add(df.getOWLClassAssertionAxiom(c("A"), i("onlyA")));
        // only possible instances of C3 and C4: a model makes it an instance of one of them
        ont.add(df.getOWLClassAssertionAxiom(df.getOWLObjectUnionOf(c("C3"), c("C4")), i("x")));
        // the same as i5
        ont.add(df.getOWLSameIndividualAxiom(i("s"), i("i5")));
        return ont;
    }

    @Test
    public void shouldGiveTheTypesOfIndividualsOfManySubclasses() throws OWLOntologyCreationException {
        Reasoner reasoner = new Reasoner(new org.semanticweb.HermiT.Configuration(), wideOntology());
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY, InferenceType.CLASS_ASSERTIONS);
        assertEquals("C42", names(reasoner.getTypes(i("i42"), true).entities()));
        assertEquals("A C42 Thing Top", names(reasoner.getTypes(i("i42"), false).entities()));
        assertEquals("C1 C2", names(reasoner.getTypes(i("both"), true).entities()));
        assertEquals("A", names(reasoner.getTypes(i("onlyA"), true).entities()));
        assertEquals("A", names(reasoner.getTypes(i("x"), true).entities()));
        assertEquals("C5", names(reasoner.getTypes(i("s"), true).entities()));
        assertEquals("C7 D", names(reasoner.getTypes(i("d"), true).entities()));
        assertEquals("C7 D", names(reasoner.getTypes(i("i7"), true).entities()));
        assertEquals("onlyA x", names(reasoner.getInstances(c("A"), true).entities()));
        assertEquals(SUBCLASSES + 5, reasoner.getInstances(c("A"), false).entities().count());
        assertEquals("both i1", names(reasoner.getInstances(c("C1"), true).entities()));
        assertEquals("d i7", names(reasoner.getInstances(c("D"), false).entities()));
        reasoner.dispose();
    }

    @Test
    public void shouldGiveTheTypesWithoutPrecomputing() throws OWLOntologyCreationException {
        // getTypes initialises the instances itself, from the hierarchy of the known subsumptions
        Reasoner reasoner = new Reasoner(new org.semanticweb.HermiT.Configuration(), wideOntology());
        assertEquals("A C3 Thing Top", names(reasoner.getTypes(i("i3"), false).entities()));
        assertEquals("A Thing Top", names(reasoner.getTypes(i("x"), false).entities()));
        assertEquals("C1 C2", names(reasoner.getTypes(i("both"), true).entities()));
        reasoner.dispose();
    }

    @Test
    public void shouldGiveTheTypesOfAnIndividualInALongChainOfSubclasses() throws OWLOntologyCreationException {
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        for (int k = 0; k < 200; k++)
            ont.add(df.getOWLSubClassOfAxiom(c("C" + k), c("C" + (k + 1))));
        ont.add(df.getOWLClassAssertionAxiom(c("C0"), i("a")));
        ont.add(df.getOWLClassAssertionAxiom(c("C150"), i("a")));
        ont.add(df.getOWLClassAssertionAxiom(c("C100"), i("b")));
        Reasoner reasoner = new Reasoner(new org.semanticweb.HermiT.Configuration(), ont);
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY, InferenceType.CLASS_ASSERTIONS);
        assertEquals("C0", names(reasoner.getTypes(i("a"), true).entities()));
        assertEquals(202, reasoner.getTypes(i("a"), false).entities().count());
        assertEquals("C100", names(reasoner.getTypes(i("b"), true).entities()));
        assertEquals("a b", names(reasoner.getInstances(c("C120"), false).entities()));
        assertEquals("b", names(reasoner.getInstances(c("C100"), true).entities()));
        reasoner.dispose();
    }
}
