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
import static org.junit.Assume.assumeFalse;

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.monitor.TableauMonitorAdapter;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.InferenceType;

/**
 * The symmetry, asymmetry, transitivity and reflexivity of an object property were tested with an
 * additional ontology, which, with nominals, made each test go over the whole ABox from scratch and
 * the next test build the model of the ABox again. A simple property's characteristics are now
 * tested with role facts on the model of the ABox. The others are tested with one additional
 * ontology for all properties, with facts only, so that its model of the ABox is built once.
 */
public class PropertyCharacteristicsTest {

    private static final String NS = "urn:test#";

    private final OWLDataFactory df = OWLManager.getOWLDataFactory();

    private OWLObjectProperty p(String name) {
        return df.getOWLObjectProperty(IRI.create(NS + name));
    }

    private OWLClass c(String name) {
        return df.getOWLClass(IRI.create(NS + name));
    }

    private OWLOntology ontology() throws OWLOntologyCreationException {
        OWLOntology ont = OWLManager.createOWLOntologyManager().createOntology(IRI.create("urn:test"));
        // nominals, so that tests start from the model of the ABox
        OWLNamedIndividual italy = df.getOWLNamedIndividual(IRI.create(NS + "italy"));
        ont.add(df.getOWLEquivalentClassesAxiom(c("Italian"), df.getOWLObjectHasValue(p("from"), italy)));
        for (int i = 0; i < 20; i++) {
            OWLNamedIndividual x = df.getOWLNamedIndividual(IRI.create(NS + "x" + i));
            ont.add(df.getOWLClassAssertionAxiom(df.getOWLObjectUnionOf(c("A"), c("B")), x));
            ont.add(df.getOWLObjectPropertyAssertionAxiom(p("plain"), x, df.getOWLNamedIndividual(IRI.create(NS + "x" + (i + 1) % 20))));
            if (i % 3 == 0)
                ont.add(df.getOWLObjectPropertyAssertionAxiom(p("from"), x, italy));
        }
        ont.add(df.getOWLDisjointClassesAxiom(c("A"), c("B")));
        // stated
        ont.add(df.getOWLSymmetricObjectPropertyAxiom(p("symmetric")));
        ont.add(df.getOWLAsymmetricObjectPropertyAxiom(p("asymmetric")));
        ont.add(df.getOWLReflexiveObjectPropertyAxiom(p("reflexive")));
        // entailed: its own inverse is symmetric
        ont.add(df.getOWLInverseObjectPropertiesAxiom(p("ownInverse"), p("ownInverse")));
        // entailed: from A to B, which are disjoint, so it is asymmetric and (vacuously) transitive
        ont.add(df.getOWLObjectPropertyDomainAxiom(p("aToB"), c("A")));
        ont.add(df.getOWLObjectPropertyRangeAxiom(p("aToB"), c("B")));
        // entailed: a super-property of a reflexive one is reflexive
        ont.add(df.getOWLSubObjectPropertyOfAxiom(p("reflexive"), p("aboveReflexive")));
        // not simple: tested with the shared additional ontology
        ont.add(df.getOWLTransitiveObjectPropertyAxiom(p("transitive")));
        ont.add(df.getOWLSubObjectPropertyOfAxiom(p("transitive"), p("aboveTransitive")));
        return ont;
    }

    @Test
    public void shouldGiveTheCharacteristics() throws OWLOntologyCreationException {
        Reasoner reasoner = new Reasoner(new Configuration(), ontology());
        assertTrue(reasoner.isConsistent());
        String[] properties = { "plain", "from", "symmetric", "asymmetric", "reflexive", "ownInverse", "aToB", "aboveReflexive", "transitive", "aboveTransitive" };
        String[] symmetric = { "symmetric", "ownInverse" };
        String[] asymmetric = { "asymmetric", "aToB" };
        String[] transitive = { "aToB", "transitive" };
        String[] reflexive = { "reflexive", "aboveReflexive" };
        for (String name : properties) {
            OWLObjectProperty property = p(name);
            assertEquals("symmetric " + name, contains(symmetric, name), reasoner.isEntailed(df.getOWLSymmetricObjectPropertyAxiom(property)));
            assertEquals("asymmetric " + name, contains(asymmetric, name), reasoner.isEntailed(df.getOWLAsymmetricObjectPropertyAxiom(property)));
            assertEquals("transitive " + name, contains(transitive, name), reasoner.isEntailed(df.getOWLTransitiveObjectPropertyAxiom(property)));
            assertEquals("reflexive " + name, contains(reflexive, name), reasoner.isEntailed(df.getOWLReflexiveObjectPropertyAxiom(property)));
            // and through the inverse
            assertEquals("symmetric inverse of " + name, contains(symmetric, name), reasoner.isEntailed(df.getOWLSymmetricObjectPropertyAxiom(property.getInverseProperty())));
            assertEquals("transitive inverse of " + name, contains(transitive, name), reasoner.isEntailed(df.getOWLTransitiveObjectPropertyAxiom(property.getInverseProperty())));
        }
        reasoner.dispose();
    }

    @Test
    public void shouldTestSimplePropertiesOnTheModelOfTheABox() throws OWLOntologyCreationException {
        // the verification does every test from scratch too
        assumeFalse(Boolean.getBoolean("org.semanticweb.HermiT.verifyABoxModel"));
        ClearCounter counter = new ClearCounter();
        Configuration configuration = new Configuration();
        configuration.monitor = counter;
        Reasoner reasoner = new Reasoner(configuration, ontology());
        assertTrue(reasoner.isConsistent());
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        int clears = counter.clears;
        for (String name : new String[] { "plain", "symmetric", "asymmetric", "reflexive", "ownInverse", "aToB" }) {
            OWLObjectProperty property = p(name);
            reasoner.isEntailed(df.getOWLSymmetricObjectPropertyAxiom(property));
            reasoner.isEntailed(df.getOWLAsymmetricObjectPropertyAxiom(property));
            reasoner.isEntailed(df.getOWLTransitiveObjectPropertyAxiom(property));
            reasoner.isEntailed(df.getOWLReflexiveObjectPropertyAxiom(property));
            reasoner.isEntailed(df.getOWLFunctionalObjectPropertyAxiom(property));
            reasoner.isEntailed(df.getOWLIrreflexiveObjectPropertyAxiom(property));
        }
        // at most one build of the model of the ABox
        assertTrue("clears: " + (counter.clears - clears), counter.clears - clears <= 1);
        reasoner.dispose();
    }

    private static boolean contains(String[] names, String name) {
        for (String n : names)
            if (n.equals(name))
                return true;
        return false;
    }

    private static class ClearCounter extends TableauMonitorAdapter {
        private static final long serialVersionUID = 1L;
        int clears;

        @Override
        public void tableauCleared() {
            clears++;
        }
    }

    @Test
    public void shouldTestAllPropertiesWithOneModelOfTheABox() throws OWLOntologyCreationException {
        // the verification does every test from scratch too
        assumeFalse(Boolean.getBoolean("org.semanticweb.HermiT.verifyABoxModel"));
        ClearCounter counter = new ClearCounter();
        Configuration configuration = new Configuration();
        configuration.monitor = counter;
        Reasoner reasoner = new Reasoner(configuration, ontology());
        assertTrue(reasoner.isConsistent());
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        int clears = counter.clears;
        for (String name : new String[] { "plain", "symmetric", "reflexive", "aToB", "transitive", "aboveTransitive" })
            for (OWLObjectPropertyExpression property : new OWLObjectPropertyExpression[] { p(name), p(name).getInverseProperty() }) {
                reasoner.isEntailed(df.getOWLFunctionalObjectPropertyAxiom(property));
                reasoner.isEntailed(df.getOWLInverseFunctionalObjectPropertyAxiom(property));
                reasoner.isEntailed(df.getOWLSymmetricObjectPropertyAxiom(property));
                reasoner.isEntailed(df.getOWLAsymmetricObjectPropertyAxiom(property));
                reasoner.isEntailed(df.getOWLReflexiveObjectPropertyAxiom(property));
                reasoner.isEntailed(df.getOWLIrreflexiveObjectPropertyAxiom(property));
                reasoner.isEntailed(df.getOWLTransitiveObjectPropertyAxiom(property));
                // as OWLAPI's generator checks for trivially transitive properties
                reasoner.isSatisfiable(df.getOWLObjectSomeValuesFrom(property, df.getOWLObjectSomeValuesFrom(property, df.getOWLThing())));
            }
        // one build of the model of the ABox with the additional ontology of the characteristics,
        // also for the properties that aren't simple
        assertTrue("clears: " + (counter.clears - clears), counter.clears - clears <= 1);
        reasoner.dispose();
    }

    @Test
    public void shouldDecideExistentialChainsWithRoleFacts() throws OWLOntologyCreationException {
        Reasoner reasoner = new Reasoner(new Configuration(), ontology());
        // aToB goes from A to B, which are disjoint: aToB some (aToB some Thing) is unsatisfiable
        assertFalse(reasoner.isSatisfiable(df.getOWLObjectSomeValuesFrom(p("aToB"), df.getOWLObjectSomeValuesFrom(p("aToB"), df.getOWLThing()))));
        assertTrue(reasoner.isSatisfiable(df.getOWLObjectSomeValuesFrom(p("aToB"), df.getOWLThing())));
        assertTrue(reasoner.isSatisfiable(df.getOWLObjectSomeValuesFrom(p("transitive"), df.getOWLObjectSomeValuesFrom(p("transitive"), df.getOWLThing()))));
        assertTrue(reasoner.isSatisfiable(df.getOWLObjectSomeValuesFrom(p("aToB").getInverseProperty(), df.getOWLObjectSomeValuesFrom(p("aToB"), df.getOWLThing()))));
        reasoner.dispose();
    }
}
