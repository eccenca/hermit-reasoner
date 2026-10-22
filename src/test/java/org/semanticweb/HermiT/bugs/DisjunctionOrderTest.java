package org.semanticweb.HermiT.bugs;

import static org.junit.Assert.assertTrue;

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.monitor.TableauMonitorAdapter;
import org.semanticweb.HermiT.tableau.BranchingPoint;
import org.semanticweb.owlapi.apibinding.OWLManager;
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

    private static class BranchingPointCounter extends TableauMonitorAdapter {
        private static final long serialVersionUID = 1L;
        int branchingPoints;

        @Override
        public void pushBranchingPointStarted(BranchingPoint branchingPoint) {
            branchingPoints++;
        }
    }
}
