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

import java.io.InputStream;
import java.util.Map;
import java.util.TreeMap;
import java.util.stream.Collectors;
import java.util.zip.GZIPInputStream;

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.ReasonerFactory;
import org.semanticweb.HermiT.monitor.TableauMonitorAdapter;
import org.semanticweb.HermiT.tableau.ReasoningTaskDescription;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.InferenceType;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

/**
 * The model of the ABox makes every pizza a possible instance of every defined class whose
 * definition it can choose to satisfy, e.g. a vegetarian pizza, and every possible instance was
 * tested on its own, on the whole ABox. A model that avoids the possible types refutes or settles
 * most of them, and the rest of each class are tested together.
 */
public class PossibleInstancesTest {

    private static final String NS = "urn:test#";
    private static final int PIZZAS = 200;

    @Test
    public void shouldSettlePossibleInstancesWithoutTestingEach() throws OWLOntologyCreationException {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        OWLClass pizza = df.getOWLClass(IRI.create(NS + "Pizza"));
        OWLClass meat = df.getOWLClass(IRI.create(NS + "Meat"));
        OWLClass vegetable = df.getOWLClass(IRI.create(NS + "Vegetable"));
        OWLClass vegetarian = df.getOWLClass(IRI.create(NS + "VegetarianPizza"));
        OWLClass nonVegetarian = df.getOWLClass(IRI.create(NS + "NonVegetarianPizza"));
        OWLClass italian = df.getOWLClass(IRI.create(NS + "ItalianPizza"));
        OWLClass interesting = df.getOWLClass(IRI.create(NS + "InterestingPizza"));
        OWLObjectProperty has = df.getOWLObjectProperty(IRI.create(NS + "has"));
        OWLObjectProperty from = df.getOWLObjectProperty(IRI.create(NS + "from"));
        OWLNamedIndividual italy = df.getOWLNamedIndividual(IRI.create(NS + "italy"));
        ont.add(df.getOWLDisjointClassesAxiom(meat, vegetable));
        ont.add(df.getOWLEquivalentClassesAxiom(vegetarian, df.getOWLObjectIntersectionOf(pizza, df.getOWLObjectAllValuesFrom(has, vegetable))));
        ont.add(df.getOWLEquivalentClassesAxiom(nonVegetarian, df.getOWLObjectIntersectionOf(pizza, df.getOWLObjectComplementOf(vegetarian))));
        ont.add(df.getOWLEquivalentClassesAxiom(italian, df.getOWLObjectIntersectionOf(pizza, df.getOWLObjectHasValue(from, italy))));
        ont.add(df.getOWLEquivalentClassesAxiom(interesting, df.getOWLObjectIntersectionOf(pizza, df.getOWLObjectMinCardinality(2, has))));
        for (int i = 0; i < PIZZAS; i++) {
            OWLNamedIndividual p = df.getOWLNamedIndividual(IRI.create(NS + "p" + i));
            ont.add(df.getOWLClassAssertionAxiom(pizza, p));
            for (int j = 0; j <= i % 2; j++) {
                OWLNamedIndividual t = df.getOWLNamedIndividual(IRI.create(NS + "t" + i + "_" + j));
                ont.add(df.getOWLClassAssertionAxiom(i % 3 == 0 && j == 0 ? meat : vegetable, t));
                ont.add(df.getOWLObjectPropertyAssertionAxiom(has, p, t));
            }
            if (i % 5 == 0)
                ont.add(df.getOWLObjectPropertyAssertionAxiom(from, p, italy));
        }
        InstanceTestCounter counter = new InstanceTestCounter();
        Configuration configuration = new Configuration();
        configuration.monitor = counter;
        Reasoner reasoner = new Reasoner(configuration, ont);
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY, InferenceType.CLASS_ASSERTIONS);
        Map<String, String> types = new TreeMap<>();
        ont.individualsInSignature().filter(i -> i.getIRI().getShortForm().startsWith("p"))
            .forEach(i -> types.put(i.getIRI().getShortForm(), reasoner.getTypes(i, false).entities()
                .map(c -> c.getIRI().getShortForm()).sorted().collect(Collectors.joining(" "))));
        assertTrue(counter.instanceTests + " instance tests", counter.instanceTests <= 5);
        // a meat topping, from Italy
        assertEquals("ItalianPizza NonVegetarianPizza Pizza Thing", types.get("p0"));
        // one vegetable topping: neither vegetarian nor not, as it may have others
        assertEquals("Pizza Thing", types.get("p2"));
        // a meat and a vegetable topping, which are different
        assertEquals("InterestingPizza NonVegetarianPizza Pizza Thing", types.get("p3"));
        // two vegetable toppings, which may be the same
        assertEquals("Pizza Thing", types.get("p1"));
        assertEquals("ItalianPizza Pizza Thing", types.get("p5"));
        assertEquals(PIZZAS, types.size());
        reasoner.dispose();
    }

    @Test
    public void shouldSettlePossibleInstancesOfDefinedSubclasses() throws Exception {
        // 400 pizzas of the pizza ontology with toppings, reasoned on as eccenca-reasoner does: a
        // pizza with a fish topping was a possible meaty pizza; avoiding only that type, the model
        // still chose non-vegetarian, which leads to it, and the pizzas that are non-vegetarian in
        // every model were tested one by one when their possible type was refuted, 100 of them
        OWLOntology ont;
        try (InputStream in = new GZIPInputStream(getClass().getResourceAsStream("pizzas-400.nt.gz"))) {
            ont = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(in);
        }
        InstanceTestCounter counter = new InstanceTestCounter();
        Configuration configuration = new Configuration();
        configuration.monitor = counter;
        Reasoner reasoner = new Reasoner(configuration, ont);
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        reasoner.precomputeInferences(InferenceType.OBJECT_PROPERTY_HIERARCHY);
        Map<String, String> types = new TreeMap<>();
        ont.individualsInSignature().forEach(i -> types.put(i.getIRI().getShortForm(), reasoner.getTypes(i, false).entities()
            .map(c -> c.getIRI().getFragment()).sorted().collect(Collectors.joining(" "))));
        assertTrue(counter.instanceTests + " instance tests", counter.instanceTests <= 5);
        // as JFact gives them
        assertEquals("DomainConcept Food Pizza Thing", types.get("pizza0"));
        assertEquals("CheeseyPizza DomainConcept Food InterestingPizza Pizza Thing", types.get("pizza1"));
        assertEquals("DomainConcept Food InterestingPizza NonVegetarianPizza Pizza Thing", types.get("pizza2"));
        assertEquals("DomainConcept Food NonVegetarianPizza Pizza Thing", types.get("pizza3"));
        assertEquals("DomainConcept Food Pizza Thing", types.get("pizza108"));
        reasoner.dispose();
    }

    @Test
    public void shouldNotTakeWhatATestAssumesAsKnown() throws OWLOntologyCreationException {
        // a type that followed from the negated type a test assumed, without a choice, was taken as
        // known for a refuted possible instance: e.g. i18 was given C5 and the classes above it
        OWLOntology ont = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(getClass().getResourceAsStream("possible-types-assumed.ofn"));
        OWLReasoner reasoner = new ReasonerFactory().createReasoner(ont);
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY, InferenceType.CLASS_ASSERTIONS);
        Map<String, String> types = new TreeMap<>();
        ont.individualsInSignature().forEach(i -> types.put(i.getIRI().getShortForm(), reasoner.getTypes(i, false).entities()
            .map(c -> c.getIRI().getShortForm()).sorted().collect(Collectors.joining(" "))));
        assertEquals("Thing", types.get("i18"));
        assertEquals("C1 C10 C5 C6 C7 C8 C9 Thing", types.get("i15"));
        assertEquals("C1 C10 C2 C5 C6 C7 C8 C9 Thing", types.get("i8"));
        assertEquals("C6 C7 Thing", types.get("i17"));
        assertEquals("C0 C11 Thing", types.get("i22"));
        assertEquals(26, types.size());
        reasoner.dispose();
    }

    private static class InstanceTestCounter extends TableauMonitorAdapter {
        private static final long serialVersionUID = 1L;
        int instanceTests;

        @Override
        public void isSatisfiableStarted(ReasoningTaskDescription description) {
            if (description.getMessagePattern().startsWith("class instance"))
                instanceTests++;
        }
    }
}
