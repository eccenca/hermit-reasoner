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
 * The types of an individual are searched up the class hierarchy from the bottom; the search
 * checked whether a node is above a type found with a list and by collecting all descendants of
 * the node, for every individual, which took most of the time of realisation. The types of
 * individuals in a tree of classes stay the same.
 */
public class TypesInClassTreeTest {

    private static final String NS = "urn:test#";

    @Test
    public void shouldGiveTheTypesOfIndividualsInATreeOfClasses() throws OWLOntologyCreationException {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        // C, C_0, C_1, C_0_0, ... down to depth 4, individuals in the 8 lowest classes
        addTree(ont, df, "C", 1);
        for (int i = 0; i < 40; i++) {
            String leaf = "C_" + (i % 2) + "_" + (i / 2 % 2) + "_" + (i / 4 % 2);
            ont.add(df.getOWLClassAssertionAxiom(cls(df, leaf), df.getOWLNamedIndividual(IRI.create(NS + "i" + i))));
        }
        OWLReasoner reasoner = new ReasonerFactory().createReasoner(ont);
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY, InferenceType.CLASS_ASSERTIONS);
        for (int i = 0; i < 40; i++) {
            OWLNamedIndividual ind = df.getOWLNamedIndividual(IRI.create(NS + "i" + i));
            String a = "C_" + (i % 2), b = a + "_" + (i / 2 % 2), leaf = b + "_" + (i / 4 % 2);
            assertEquals(set(leaf), names(reasoner.getTypes(ind, true).entities()));
            assertEquals(set("C", a, b, leaf, "Thing"), names(reasoner.getTypes(ind, false).entities()));
        }
    }

    private static void addTree(OWLOntology ont, OWLDataFactory df, String name, int depth) {
        if (depth == 4)
            return;
        for (int b = 0; b < 2; b++) {
            ont.add(df.getOWLSubClassOfAxiom(cls(df, name + "_" + b), cls(df, name)));
            addTree(ont, df, name + "_" + b, depth + 1);
        }
    }

    private static OWLClass cls(OWLDataFactory df, String name) {
        return df.getOWLClass(IRI.create(NS + name));
    }

    private static Set<String> set(String... names) {
        return new TreeSet<>(java.util.Arrays.asList(names));
    }

    private static Set<String> names(java.util.stream.Stream<OWLClass> classes) {
        return classes.map(c -> c.getIRI().getShortForm()).collect(Collectors.toCollection(TreeSet::new));
    }
}
