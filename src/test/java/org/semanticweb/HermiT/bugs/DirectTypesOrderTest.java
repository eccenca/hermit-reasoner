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
 * The direct types of an individual are found by a breadth-first search up the class hierarchy,
 * which skips a class that has a type found before below it. On another path, it could reach
 * owl:Thing before C5, the only direct type of i3, so it gave owl:Thing as a direct type too,
 * depending on hash order.
 */
public class DirectTypesOrderTest {

    private static final String NS = "urn:test#";

    @Test
    public void shouldGiveOnlyTheLowestTypesAsDirect() throws OWLOntologyCreationException {
        for (int run = 0; run < 20; run++) {
            OWLOntologyManager man = OWLManager.createOWLOntologyManager();
            OWLDataFactory df = man.getOWLDataFactory();
            OWLOntology ont = man.createOntology(IRI.create("urn:test"));
            OWLObjectProperty p = df.getOWLObjectProperty(IRI.create(NS + "p"));
            OWLObjectProperty q = df.getOWLObjectProperty(IRI.create(NS + "q"));
            OWLObjectProperty s = df.getOWLObjectProperty(IRI.create(NS + "s"));
            OWLClass c0 = cls(df, "C0"), c4 = cls(df, "C4"), c5 = cls(df, "C5"), c8 = cls(df, "C8"), c10 = cls(df, "C10");
            OWLNamedIndividual i3 = df.getOWLNamedIndividual(IRI.create(NS + "i3"));
            OWLNamedIndividual i7 = df.getOWLNamedIndividual(IRI.create(NS + "i7"));
            ont.add(df.getOWLInverseObjectPropertiesAxiom(p, q));
            ont.add(df.getOWLEquivalentClassesAxiom(c5, df.getOWLObjectSomeValuesFrom(p, c4)));
            ont.add(df.getOWLEquivalentClassesAxiom(c8,
                df.getOWLObjectAllValuesFrom(s, df.getOWLObjectAllValuesFrom(s, c0))));
            ont.add(df.getOWLSubClassOfAxiom(c8, c0));
            ont.add(df.getOWLSubClassOfAxiom(c8, c5));
            ont.add(df.getOWLClassAssertionAxiom(df.getOWLObjectIntersectionOf(c10, c4), i7));
            ont.add(df.getOWLObjectPropertyAssertionAxiom(q, i7, i3));
            OWLReasoner reasoner = new ReasonerFactory().createReasoner(ont);
            reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY, InferenceType.CLASS_ASSERTIONS);
            Set<String> direct = reasoner.getTypes(i3, true).entities().map(c -> c.getIRI().getShortForm())
                .collect(Collectors.toCollection(TreeSet::new));
            assertEquals(new TreeSet<>(Arrays.asList("C5")), direct);
        }
    }

    private static OWLClass cls(OWLDataFactory df, String name) {
        return df.getOWLClass(IRI.create(NS + name));
    }
}
