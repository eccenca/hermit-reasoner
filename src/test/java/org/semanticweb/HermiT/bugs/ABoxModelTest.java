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
import static org.junit.Assert.assertTrue;
import static org.junit.Assume.assumeFalse;

import java.util.Map;
import java.util.TreeMap;
import java.util.stream.Collectors;

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.ReasonerFactory;
import org.semanticweb.HermiT.monitor.TableauMonitorAdapter;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.InferenceType;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

/**
 * With nominals, every test loaded the whole ABox and made the choices for all individuals again.
 * Tests now start from a model of the ABox that is built once, and are done from scratch if a clash
 * depends on a choice of that model.
 */
public class ABoxModelTest {

    private static final String NS = "urn:test#";
    private static final int PIZZAS = 200;

    @Test
    public void shouldClassifyWithoutLoadingTheABoxForEveryTest() throws OWLOntologyCreationException {
        // the verification does every test from scratch too
        assumeFalse(Boolean.getBoolean("org.semanticweb.HermiT.verifyABoxModel"));
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        OWLClass pizza = df.getOWLClass(IRI.create(NS + "Pizza"));
        OWLClass topping = df.getOWLClass(IRI.create(NS + "Topping"));
        OWLClass meat = df.getOWLClass(IRI.create(NS + "Meat"));
        OWLClass vegetable = df.getOWLClass(IRI.create(NS + "Vegetable"));
        OWLClass vegetarian = df.getOWLClass(IRI.create(NS + "VegetarianPizza"));
        OWLClass nonVegetarian = df.getOWLClass(IRI.create(NS + "NonVegetarianPizza"));
        OWLClass italian = df.getOWLClass(IRI.create(NS + "ItalianPizza"));
        OWLObjectProperty has = df.getOWLObjectProperty(IRI.create(NS + "has"));
        OWLObjectProperty from = df.getOWLObjectProperty(IRI.create(NS + "from"));
        OWLNamedIndividual italy = df.getOWLNamedIndividual(IRI.create(NS + "italy"));
        ont.add(df.getOWLSubClassOfAxiom(meat, topping));
        ont.add(df.getOWLSubClassOfAxiom(vegetable, topping));
        ont.add(df.getOWLDisjointClassesAxiom(meat, vegetable));
        ont.add(df.getOWLEquivalentClassesAxiom(vegetarian, df.getOWLObjectIntersectionOf(pizza, df.getOWLObjectAllValuesFrom(has, vegetable))));
        ont.add(df.getOWLEquivalentClassesAxiom(nonVegetarian, df.getOWLObjectIntersectionOf(pizza, df.getOWLObjectComplementOf(vegetarian))));
        ont.add(df.getOWLEquivalentClassesAxiom(italian, df.getOWLObjectIntersectionOf(pizza, df.getOWLObjectHasValue(from, italy))));
        for (int i = 0; i < PIZZAS; i++) {
            OWLNamedIndividual p = df.getOWLNamedIndividual(IRI.create(NS + "p" + i));
            OWLNamedIndividual t = df.getOWLNamedIndividual(IRI.create(NS + "t" + i));
            ont.add(df.getOWLClassAssertionAxiom(pizza, p));
            ont.add(df.getOWLClassAssertionAxiom(i % 2 == 0 ? meat : vegetable, t));
            ont.add(df.getOWLObjectPropertyAssertionAxiom(has, p, t));
            if (i % 3 == 0)
                ont.add(df.getOWLObjectPropertyAssertionAxiom(from, p, italy));
        }
        ClearCounter counter = new ClearCounter();
        Configuration configuration = new Configuration();
        configuration.monitor = counter;
        Reasoner reasoner = new Reasoner(configuration, ont);
        assertTrue(reasoner.isConsistent());
        int tests = counter.tests;
        int clears = counter.clears;
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertTrue("no tests", counter.tests - tests >= 2);
        assertEquals("clears for " + (counter.tests - tests) + " tests", 0, counter.clears - clears);
        for (OWLClass c : new OWLClass[] { vegetarian, nonVegetarian, italian })
            assertTrue(c + " should be a pizza", reasoner.getSuperClasses(c, false).containsEntity(pizza));
        assertTrue(reasoner.getSubClasses(topping, true).containsEntity(meat));
        reasoner.dispose();
    }

    @Test
    public void shouldUseNewNodesAfterATestFromScratch() throws OWLOntologyCreationException {
        // a test on the model of the ABox that had to be done from scratch then used the nodes of the
        // first attempt, which were no longer in the tableau, and failed with an exception
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLOntology ont = man.loadOntologyFromOntologyDocument(getClass().getResourceAsStream("abox-model-fallback.ofn"));
        OWLReasoner reasoner = new ReasonerFactory().createReasoner(ont);
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY, InferenceType.CLASS_ASSERTIONS);
        Map<String, String> types = new TreeMap<>();
        ont.individualsInSignature().forEach(i -> types.put(i.getIRI().getShortForm(), reasoner.getTypes(i, false).entities()
            .map(c -> c.getIRI().getShortForm()).sorted().collect(Collectors.joining(" "))));
        assertEquals("C0 C12 C3 C6 Thing", types.get("i1"));
        assertEquals("C0 C11 C7 C8 C9 Thing", types.get("i3"));
        assertEquals("C0 C12 C3 C6 Thing", types.get("i4"));
        assertEquals("C0 C7 C8 C9 Thing", types.get("i7"));
        assertEquals("C11 C3 Thing", types.get("i19"));
        assertEquals("Thing", types.get("i20"));
        assertEquals(22, types.size());
        reasoner.dispose();
    }

    private static class ClearCounter extends TableauMonitorAdapter {
        private static final long serialVersionUID = 1L;
        int clears;
        int tests;

        @Override
        public void tableauCleared() {
            clears++;
        }

        @Override
        public void isSatisfiableStarted(org.semanticweb.HermiT.tableau.ReasoningTaskDescription description) {
            tests++;
        }
    }
}
