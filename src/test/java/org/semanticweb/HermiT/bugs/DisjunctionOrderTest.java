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

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.monitor.TableauMonitorAdapter;
import org.semanticweb.HermiT.tableau.BranchingPoint;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.*;

/**
 * Ground disjunctions were processed oldest first. Here every p is first taken for a V, which makes
 * its m a T, and the disjunction for that T was only processed after the choices for all other p,
 * where it failed: backjumping to the choice for that p undid the work for all p after it, so the
 * number of branching points grew quadratically with the number of p. With the newest disjunction
 * processed first, the choice for a p fails before the next p is looked at.
 */
public class DisjunctionOrderTest {

    private static final String NS = "urn:test#";
    private static final int INDIVIDUALS = 200;

    @Test
    public void shouldNotRedoTheChoicesForOtherIndividuals() throws OWLOntologyCreationException {
        OWLOntologyManager man = OWLManager.createOWLOntologyManager();
        OWLDataFactory df = man.getOWLDataFactory();
        OWLOntology ont = man.createOntology(IRI.create("urn:test"));
        OWLClass p = df.getOWLClass(IRI.create(NS + "P"));
        OWLClass v = df.getOWLClass(IRI.create(NS + "V"));
        OWLClass t = df.getOWLClass(IRI.create(NS + "T"));
        OWLClass a = df.getOWLClass(IRI.create(NS + "A"));
        OWLClass b = df.getOWLClass(IRI.create(NS + "B"));
        OWLClass m = df.getOWLClass(IRI.create(NS + "M"));
        OWLObjectProperty has = df.getOWLObjectProperty(IRI.create(NS + "has"));
        ont.add(df.getOWLEquivalentClassesAxiom(v, df.getOWLObjectIntersectionOf(p, df.getOWLObjectAllValuesFrom(has, t))));
        ont.add(df.getOWLSubClassOfAxiom(t, df.getOWLObjectUnionOf(a, b)));
        ont.add(df.getOWLDisjointClassesAxiom(m, a));
        ont.add(df.getOWLDisjointClassesAxiom(m, b));
        for (int i = 0; i < INDIVIDUALS; i++) {
            OWLNamedIndividual pi = df.getOWLNamedIndividual(IRI.create(NS + "p" + i));
            OWLNamedIndividual mi = df.getOWLNamedIndividual(IRI.create(NS + "m" + i));
            ont.add(df.getOWLClassAssertionAxiom(p, pi));
            ont.add(df.getOWLClassAssertionAxiom(m, mi));
            ont.add(df.getOWLObjectPropertyAssertionAxiom(has, pi, mi));
        }
        BranchingPointCounter counter = new BranchingPointCounter();
        Configuration configuration = new Configuration();
        configuration.monitor = counter;
        Reasoner reasoner = new Reasoner(configuration, ont);
        assertTrue(reasoner.isConsistent());
        assertTrue(counter.branchingPoints + " branching points", counter.branchingPoints < 10 * INDIVIDUALS);
        reasoner.dispose();
    }

    /**
     * With few individuals, the ground disjunctions are taken in the order they were derived. Taken newest
     * first after those with a tree node, the choices for the nodes that existentials and the nominal
     * introduction rule make came before the choices for the individuals, and this consistency check,
     * reduced from a random ontology, didn't finish (HermiT 1.4.5.519: 50 ms).
     */
    @Test(timeout=5000)
    public void shouldTakeTheDisjunctionsInOrderWithFewIndividuals() throws OWLOntologyCreationException {
        String[] axioms={
            "Declaration(Class(:C0))",
            "Declaration(Class(:C1))",
            "Declaration(Class(:C2))",
            "Declaration(Class(:C3))",
            "Declaration(Class(:C4))",
            "Declaration(Class(:C5))",
            "Declaration(Class(:C6))",
            "Declaration(Class(:C7))",
            "Declaration(Class(:C8))",
            "Declaration(Class(:C9))",
            "Declaration(Class(:C10))",
            "Declaration(ObjectProperty(:p))",
            "Declaration(ObjectProperty(:q))",
            "Declaration(NamedIndividual(:i0))",
            "Declaration(NamedIndividual(:i1))",
            "Declaration(NamedIndividual(:i2))",
            "Declaration(NamedIndividual(:i3))",
            "Declaration(NamedIndividual(:i4))",
            "Declaration(NamedIndividual(:i5))",
            "SubClassOf(:C9 ObjectUnionOf(ObjectUnionOf(:C0 ObjectComplementOf(:C8)) :C4))",
            "SubClassOf(:C1 ObjectHasValue(:p :i1))",
            "SubClassOf(:C4 :C1)",
            "SubClassOf(:C0 ObjectIntersectionOf(:C7 :C1))",
            "EquivalentClasses(:C1 ObjectSomeValuesFrom(:q ObjectComplementOf(:C3)))",
            "EquivalentClasses(:C9 ObjectUnionOf(ObjectComplementOf(:C8) :C8))",
            "EquivalentClasses(:C8 ObjectComplementOf(:C4))",
            "InverseObjectProperties(:p :q)",
            "ClassAssertion(ObjectMinCardinality(3 :q) :i5)",
            "ClassAssertion(ObjectOneOf(:i0 :i4) :i1)",
            "ClassAssertion(ObjectMaxCardinality(2 :q) :i0)",
            "ObjectPropertyAssertion(:p :i3 :i0)",
            "ClassAssertion(ObjectIntersectionOf(ObjectMaxCardinality(2 :p) ObjectComplementOf(:C1)) :i4)",
            "ObjectPropertyAssertion(:q :i0 :i0)",
            "ObjectPropertyAssertion(:p :i5 :i1)"
        };
        OWLOntology ont=OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new StringDocumentSource(
            "Prefix(:=<urn:f#>) Ontology(<urn:test> "+String.join(" ",axioms)+")"));
        Reasoner reasoner=new Reasoner(new Configuration(),ont);
        assertFalse(reasoner.isConsistent());
        reasoner.dispose();
    }

    private static class BranchingPointCounter extends TableauMonitorAdapter {
        private static final long serialVersionUID = 1L;
        int branchingPoints;

        @Override
        public void pushBranchingPointStarted(BranchingPoint branchingPoint) {
            branchingPoints++;
        }
    }
}
