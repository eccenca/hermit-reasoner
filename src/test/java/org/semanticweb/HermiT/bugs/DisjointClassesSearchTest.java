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

import java.util.stream.Collectors;

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.monitor.TableauMonitorAdapter;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyCreationException;
import org.semanticweb.owlapi.reasoner.InferenceType;

/**
 * The classes disjoint with a class C were found by classifying the complement of C as a query
 * concept, whose definition, an additional ontology, applied to every individual: with nominals,
 * the model of the ABox was built again with it for every class, e.g. with a disjunction at every
 * pizza for a class like NonVegetarianPizza, which didn't finish for 100 pizzas. They are now found
 * by testing whether a fresh individual can be an instance of C and of another class, on the model
 * of the ABox.
 */
public class DisjointClassesSearchTest {

    private static final String NS = "urn:test#";

    private static OWLOntology ontology(String... axioms) throws OWLOntologyCreationException {
        return OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new StringDocumentSource(String.join("\n",
            "Prefix(:=<" + NS + ">)", "Ontology(<urn:test>", String.join("\n", axioms), ")")));
    }

    private static String disjoint(Reasoner reasoner, String name) {
        return reasoner.getDisjointClasses(OWLManager.getOWLDataFactory().getOWLClass(IRI.create(NS + name))).entities()
            .filter(c -> !c.isOWLNothing()).map(c -> c.getIRI().getShortForm()).sorted().collect(Collectors.joining(" "));
    }

    @Test
    public void shouldFindTheDisjointClasses() throws OWLOntologyCreationException {
        Reasoner reasoner = new Reasoner(new Configuration(), ontology(
            "DisjointClasses(:A :B)", "SubClassOf(:A1 :A)", "SubClassOf(:B1 :B)", "SubClassOf(:B2 :B1)",
            "EquivalentClasses(:NotA ObjectComplementOf(:A))", "SubClassOf(:AB :A)", "SubClassOf(:AB :E)",
            "SubClassOf(:E :F)", "Declaration(Class(:G))", "EquivalentClasses(:Empty ObjectIntersectionOf(:A :B))",
            "EquivalentClasses(:Everything ObjectUnionOf(:A :NotA))"));
        // Empty is unsatisfiable, so disjoint with every class
        assertEquals("B B1 B2 Empty NotA", disjoint(reasoner, "A"));
        assertEquals("B B1 B2 Empty NotA", disjoint(reasoner, "A1"));
        assertEquals("A A1 AB Empty", disjoint(reasoner, "B2"));
        assertEquals("A A1 AB Empty", disjoint(reasoner, "NotA"));
        assertEquals("Empty", disjoint(reasoner, "G"));
        assertEquals("Empty", disjoint(reasoner, "F"));
        assertEquals("B B1 B2 Empty NotA", disjoint(reasoner, "AB"));
        // equivalent to owl:Thing: disjoint with the unsatisfiable classes, as owl:Thing
        assertEquals("Empty", disjoint(reasoner, "Everything"));
        reasoner.dispose();
    }

    @Test
    public void shouldNotBuildTheModelOfTheABoxForEveryClass() throws OWLOntologyCreationException {
        // the verification does every test from scratch too
        assumeFalse(Boolean.getBoolean("org.semanticweb.HermiT.verifyABoxModel"));
        StringBuilder abox = new StringBuilder();
        for (int i = 0; i < 50; i++)
            abox.append("ClassAssertion(:Pizza :p" + i + ")\nObjectPropertyAssertion(:has :p" + i + " :t" + i + ")\nClassAssertion(" + (i % 2 == 0 ? ":Meat" : ":Vegetable") + " :t" + i + ")\n");
        OWLOntology ontology = ontology("DisjointClasses(:Pizza :Topping)", "SubClassOf(:Meat :Topping)", "SubClassOf(:Vegetable :Topping)",
            "DisjointClasses(:Meat :Vegetable)", "EquivalentClasses(:VegetarianPizza ObjectIntersectionOf(:Pizza ObjectAllValuesFrom(:has :Vegetable)))",
            "EquivalentClasses(:NonVegetarianPizza ObjectIntersectionOf(:Pizza ObjectComplementOf(:VegetarianPizza)))",
            "EquivalentClasses(:FromItaly ObjectHasValue(:from :italy))", "ObjectPropertyAssertion(:from :p0 :italy)", abox.toString());
        int[] clears = { 0 };
        Configuration configuration = new Configuration();
        configuration.monitor = new TableauMonitorAdapter() {
            private static final long serialVersionUID = 1L;

            @Override
            public void tableauCleared() {
                clears[0]++;
            }
        };
        Reasoner reasoner = new Reasoner(configuration, ontology);
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        int before = clears[0];
        assertEquals("Meat Topping Vegetable VegetarianPizza", disjoint(reasoner, "NonVegetarianPizza"));
        assertEquals("Meat NonVegetarianPizza Topping Vegetable", disjoint(reasoner, "VegetarianPizza"));
        assertEquals("NonVegetarianPizza Pizza Vegetable VegetarianPizza", disjoint(reasoner, "Meat"));
        ontology.classesInSignature().forEach(c -> reasoner.getDisjointClasses(c));
        assertTrue("clears: " + (clears[0] - before), clears[0] - before <= 1);
        reasoner.dispose();
    }
}
