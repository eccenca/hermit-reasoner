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
 * Realisation passed the individuals that aren't instances of a class on to its parents as
 * possible instances, and gave all parents that had no instances yet the same set: checking the
 * first of them emptied the set for the others, which then never checked them. Here i6 can be a
 * C3 in the first model, so its asserted C8 was a possible type passed on from C3 to C2, C6, C7
 * and C8, and it lost C8 if C2 or C7 came first, depending on hash order. (The types of i4 and i10
 * can vary for another reason, a nondeterministic merge with i6, so they aren't checked here.)
 */
public class SharedPossibleInstancesTest {

    private static final String NS = "urn:test#";

    @Test
    public void shouldCheckThePossibleInstancesOfEveryParent() throws OWLOntologyCreationException {
        for (int run = 0; run < 50; run++) {
            OWLOntologyManager man = OWLManager.createOWLOntologyManager();
            OWLDataFactory df = man.getOWLDataFactory();
            OWLOntology ont = man.createOntology(IRI.create("urn:test"));
            OWLClass c1 = df.getOWLClass(IRI.create(NS + "C1"));
            OWLClass c2 = df.getOWLClass(IRI.create(NS + "C2"));
            OWLClass c3 = df.getOWLClass(IRI.create(NS + "C3"));
            OWLClass c5 = df.getOWLClass(IRI.create(NS + "C5"));
            OWLClass c6 = df.getOWLClass(IRI.create(NS + "C6"));
            OWLClass c7 = df.getOWLClass(IRI.create(NS + "C7"));
            OWLClass c8 = df.getOWLClass(IRI.create(NS + "C8"));
            OWLObjectProperty p = df.getOWLObjectProperty(IRI.create(NS + "p"));
            OWLObjectProperty q = df.getOWLObjectProperty(IRI.create(NS + "q"));
            OWLObjectProperty s = df.getOWLObjectProperty(IRI.create(NS + "s"));
            OWLNamedIndividual i4 = df.getOWLNamedIndividual(IRI.create(NS + "i4"));
            OWLNamedIndividual i6 = df.getOWLNamedIndividual(IRI.create(NS + "i6"));
            OWLNamedIndividual i10 = df.getOWLNamedIndividual(IRI.create(NS + "i10"));
            ont.add(df.getOWLSubObjectPropertyOfAxiom(p, s));
            ont.add(df.getOWLInverseObjectPropertiesAxiom(p, q));
            ont.add(df.getOWLEquivalentClassesAxiom(c3, df.getOWLObjectHasValue(q, i4)));
            ont.add(df.getOWLEquivalentClassesAxiom(c3, df.getOWLObjectMaxCardinality(1, p)));
            ont.add(df.getOWLSubClassOfAxiom(c3, df.getOWLObjectIntersectionOf(c2, df.getOWLObjectIntersectionOf(c6, c7))));
            ont.add(df.getOWLSubClassOfAxiom(c3, df.getOWLObjectAllValuesFrom(q, c3)));
            ont.add(df.getOWLEquivalentClassesAxiom(c6, df.getOWLObjectAllValuesFrom(s, c8)));
            ont.add(df.getOWLSubClassOfAxiom(c6, df.getOWLObjectAllValuesFrom(s, df.getOWLObjectUnionOf(c1, c5))));
            ont.add(df.getOWLClassAssertionAxiom(df.getOWLObjectUnionOf(c1, c2), i10));
            ont.add(df.getOWLClassAssertionAxiom(df.getOWLObjectIntersectionOf(c5, c8), i6));
            OWLReasoner reasoner = new ReasonerFactory().createReasoner(ont);
            reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY, InferenceType.CLASS_ASSERTIONS);
            assertEquals(set("C5", "C8", "Thing"), types(reasoner, i6));
            reasoner.dispose();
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
