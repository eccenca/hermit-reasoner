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
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.util.ArrayList;
import java.util.List;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.InferenceType;

/**
 * A DisjointClasses or DifferentIndividuals axiom with many members is turned into a tree of about
 * 3n disjunctions with fresh classes instead of a disjunction or inequality for each pair, n(n-1)/2
 * of them: 2,000 disjoint classes took 31 seconds for the consistency check, 2,000 different
 * individuals 13 seconds. The fresh classes are internal and never part of a result.
 */
public class DisjointnessTreeTest {

    private static final String NS = "urn:test#";
    private static final int MEMBERS = 20;

    private final OWLOntologyManager man = OWLManager.createOWLOntologyManager();
    private final OWLDataFactory df = man.getOWLDataFactory();

    private OWLClass c(String name) {
        return df.getOWLClass(IRI.create(NS + name));
    }

    private OWLNamedIndividual i(String name) {
        return df.getOWLNamedIndividual(IRI.create(NS + name));
    }

    private OWLObjectProperty p(String name) {
        return df.getOWLObjectProperty(IRI.create(NS + name));
    }

    private static String names(Stream<? extends OWLEntity> entities) {
        return entities.map(e -> e.getIRI().getShortForm()).sorted().collect(Collectors.joining(" "));
    }

    private Reasoner reasoner(OWLOntology ontology) {
        return new Reasoner(new Configuration(), ontology);
    }

    private OWLOntology disjointClasses() throws OWLOntologyCreationException {
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        List<OWLClassExpression> members = new ArrayList<>();
        for (int k = 0; k < MEMBERS; k++)
            members.add(c("C" + k));
        ont.add(df.getOWLDisjointClassesAxiom(members));
        return ont;
    }

    @Test
    public void shouldMakeEveryTwoOfManyClassesDisjoint() throws OWLOntologyCreationException {
        OWLOntology ont = disjointClasses();
        ont.add(df.getOWLSubClassOfAxiom(c("D"), df.getOWLObjectIntersectionOf(c("C3"), c("C17"))));
        ont.add(df.getOWLSubClassOfAxiom(c("E"), c("C3")));
        ont.add(df.getOWLSubClassOfAxiom(c("F"), df.getOWLObjectIntersectionOf(c("C4"), c("C5"))));
        Reasoner reasoner = reasoner(ont);
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertEquals("D F", names(reasoner.getUnsatisfiableClasses().entities().filter(e -> !e.isOWLNothing())));
        assertTrue(reasoner.isSatisfiable(c("E")));
        assertTrue(reasoner.isEntailed(df.getOWLDisjointClassesAxiom(c("C2"), c("C9"))));
        assertTrue(reasoner.isEntailed(df.getOWLDisjointClassesAxiom(c("C0"), c("C19"))));
        assertTrue(reasoner.isEntailed(df.getOWLDisjointClassesAxiom(c("C2"), c("E"))));
        assertFalse(reasoner.isEntailed(df.getOWLDisjointClassesAxiom(c("C3"), c("E"))));
        // no inference beyond the disjointness, and no fresh class in the hierarchy
        assertEquals("C0 C1 C10 C11 C12 C13 C14 C15 C16 C17 C18 C19 C2 C3 C4 C5 C6 C7 C8 C9",
            names(reasoner.getSubClasses(df.getOWLThing(), true).entities()));
        reasoner.dispose();
    }

    @Test
    public void shouldFindTheInconsistencyOfAnIndividualOfTwoDisjointClasses() throws OWLOntologyCreationException {
        OWLOntology ont = disjointClasses();
        ont.add(df.getOWLClassAssertionAxiom(c("C5"), i("a")));
        ont.add(df.getOWLClassAssertionAxiom(c("C11"), i("b")));
        Reasoner reasoner = reasoner(ont);
        assertTrue(reasoner.isConsistent());
        assertEquals("C5", names(reasoner.getTypes(i("a"), true).entities()));
        assertEquals("C5 Thing", names(reasoner.getTypes(i("a"), false).entities()));
        assertTrue(reasoner.isEntailed(df.getOWLDifferentIndividualsAxiom(i("a"), i("b"))));
        reasoner.dispose();
        ont.add(df.getOWLSameIndividualAxiom(i("a"), i("b")));
        reasoner = reasoner(ont);
        assertFalse(reasoner.isConsistent());
        reasoner.dispose();
    }

    @Test
    public void shouldMakeManyClassExpressionsDisjoint() throws OWLOntologyCreationException {
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        List<OWLClassExpression> members = new ArrayList<>();
        for (int k = 0; k < 12; k++)
            members.add(df.getOWLObjectSomeValuesFrom(p("p"), c("A" + k)));
        ont.add(df.getOWLDisjointClassesAxiom(members));
        ont.add(df.getOWLSubClassOfAxiom(c("D"), df.getOWLObjectIntersectionOf(members.get(1), members.get(10))));
        ont.add(df.getOWLSubClassOfAxiom(c("E"), members.get(1)));
        Reasoner reasoner = reasoner(ont);
        assertFalse(reasoner.isSatisfiable(c("D")));
        assertTrue(reasoner.isSatisfiable(c("E")));
        assertTrue(reasoner.isEntailed(df.getOWLSubClassOfAxiom(members.get(3), df.getOWLObjectComplementOf(members.get(7)))));
        reasoner.dispose();
    }

    @Test
    public void shouldKeepManyIndividualsDifferent() throws OWLOntologyCreationException {
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        List<OWLIndividual> individuals = new ArrayList<>();
        for (int k = 0; k < MEMBERS; k++)
            individuals.add(i("i" + k));
        ont.add(df.getOWLDifferentIndividualsAxiom(individuals));
        ont.add(df.getOWLFunctionalObjectPropertyAxiom(p("f")));
        ont.add(df.getOWLObjectPropertyAssertionAxiom(p("f"), i("x"), i("i3")));
        ont.add(df.getOWLObjectPropertyAssertionAxiom(p("f"), i("x"), i("other")));
        ont.add(df.getOWLClassAssertionAxiom(c("A"), i("i3")));
        Reasoner reasoner = reasoner(ont);
        assertTrue(reasoner.isConsistent());
        // f is functional, so other is i3, which is different from the other members
        assertEquals("i3 other", names(reasoner.getSameIndividuals(i("other")).entities()));
        assertEquals("i0", names(reasoner.getSameIndividuals(i("i0")).entities()));
        assertTrue(reasoner.isEntailed(df.getOWLDifferentIndividualsAxiom(i("i0"), i("i19"))));
        assertTrue(reasoner.isEntailed(df.getOWLDifferentIndividualsAxiom(i("other"), i("i7"))));
        assertFalse(reasoner.isEntailed(df.getOWLDifferentIndividualsAxiom(i("x"), i("i7"))));
        // the fresh classes are not types
        assertEquals("A", names(reasoner.getTypes(i("other"), true).entities()));
        assertEquals("Thing", names(reasoner.getTypes(i("i0"), true).entities()));
        reasoner.dispose();
        // and two of them can't be the same
        ont.add(df.getOWLObjectPropertyAssertionAxiom(p("f"), i("x"), i("i12")));
        reasoner = reasoner(ont);
        assertFalse(reasoner.isConsistent());
        reasoner.dispose();
    }
}
