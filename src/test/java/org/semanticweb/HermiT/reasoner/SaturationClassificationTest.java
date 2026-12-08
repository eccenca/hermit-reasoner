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
package org.semanticweb.HermiT.reasoner;

import java.util.HashSet;
import java.util.Set;

import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Prefixes;
import org.semanticweb.HermiT.hierarchy.SaturationClassification;
import org.semanticweb.HermiT.hierarchy.SaturationClassification.Approximation;
import org.semanticweb.HermiT.model.AtomicConcept;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.reasoner.InferenceType;

@SuppressWarnings("javadoc")
public class SaturationClassificationTest extends AbstractReasonerTest {

    public SaturationClassificationTest(String name) {
        super(name);
    }

    /**
     * Classifies the loaded ontology by tableau tests and by saturation, and checks that the hierarchies are the
     * same and that the saturation was used.
     *
     * @return the hierarchy as text
     */
    protected String assertSameAsTableau() {
        Configuration tableau=new Configuration();
        tableau.useSaturation=false;
        createReasoner(tableau,null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        String expected=getHierarchiesAsText();
        createReasoner();
        assertTrue(SaturationClassification.isSupported(m_reasoner.getDLOntology()));
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        String actual=getHierarchiesAsText();
        assertEquals(expected,actual);
        return actual;
    }

    /** The two r-successors of an A are one, as r is functional: it is a B and a C, so a D. */
    public void testFunctionalMerge() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(:A ObjectSomeValuesFrom(:r :C)) "
            +"FunctionalObjectProperty(:r) SubClassOf(ObjectIntersectionOf(:B :C) :D) SubClassOf(ObjectSomeValuesFrom(:r :D) :E)");
        assertSameAsTableau();
        assertSubsumedBy("A","E",true);
    }

    /**
     * Three r-successors through a functional r are one: the merged successors replace the ones they came from,
     * and the classes stay satisfiable.
     */
    public void testFunctionalMergeOfThree() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(:A ObjectSomeValuesFrom(:r :C)) "
            +"SubClassOf(:A ObjectSomeValuesFrom(:r :D)) FunctionalObjectProperty(:r) "
            +"SubClassOf(ObjectIntersectionOf(:B :C :D) :F) SubClassOf(ObjectSomeValuesFrom(:r :F) :G)");
        assertSameAsTableau();
        assertSubsumedBy("A","G",true);
    }

    /**
     * The r-predecessor of the r-successor of an E is a D, as r is inverse functional: it is the E, so E is a D.
     * A C isn't a D: C is unsatisfiable.
     */
    public void testMergeWithPredecessor() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:C ObjectComplementOf(:D)) SubClassOf(:C ObjectSomeValuesFrom(:r :A)) "
            +"SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:r) :D)) InverseFunctionalObjectProperty(:r) "
            +"SubClassOf(:E ObjectSomeValuesFrom(:r :A))");
        assertSameAsTableau();
        assertSatisfiable("C",false);
        assertSubsumedBy("E","D",true);
    }

    /**
     * The inverse-s-successor of the r-successor of an A is its r-predecessor, as s is a subproperty of the inverse
     * functional r: the A is a C, and the edge to its successor gets s, so the A is an F.
     */
    public void testMergeWithPredecessorAddsRoles() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:s) :C)) "
            +"SubObjectPropertyOf(:s :r) InverseFunctionalObjectProperty(:r) SubClassOf(ObjectSomeValuesFrom(:s :B) :F)");
        assertSameAsTableau();
        assertSubsumedBy("A","C",true);
        assertSubsumedBy("A","F",true);
    }

    /** Existentials and universals over a transitive property reach beyond the successors. */
    public void testTransitiveProperty() throws Exception {
        loadOntologyWithAxioms("TransitiveObjectProperty(:p) SubClassOf(:A ObjectSomeValuesFrom(:p :B)) "
            +"SubClassOf(:B ObjectSomeValuesFrom(:p :C)) SubClassOf(ObjectSomeValuesFrom(:p :C) :D) "
            +"SubClassOf(:A ObjectAllValuesFrom(:p :G)) SubClassOf(ObjectIntersectionOf(:G :C) :H) SubClassOf(ObjectSomeValuesFrom(:p :H) :K)");
        assertSameAsTableau();
        assertSubsumedBy("A","D",true);
        assertSubsumedBy("A","K",true);
        assertSubsumedBy("B","K",false);
    }

    /** An unsatisfiable successor makes its predecessors unsatisfiable. */
    public void testUnsatisfiableSuccessor() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(:B ObjectSomeValuesFrom(:s :C)) "
            +"SubClassOf(:C owl:Nothing) SubClassOf(:D :E)");
        assertSameAsTableau();
        assertSatisfiable("A",false);
        assertSatisfiable("B",false);
        assertSatisfiable("D",true);
    }

    /** A DL-clause with two neighbours, one through r and one through s. */
    public void testTwoNeighbours() throws Exception {
        loadOntologyWithAxioms("SubClassOf(ObjectIntersectionOf(:X ObjectSomeValuesFrom(:r :Y) ObjectSomeValuesFrom(:s :Z)) :Q) "
            +"SubClassOf(:A :X) SubClassOf(:A ObjectSomeValuesFrom(:r :Y)) SubClassOf(:A ObjectSomeValuesFrom(:s :Z)) "
            +"SubClassOf(:B :X) SubClassOf(:B ObjectSomeValuesFrom(:r :Y))");
        assertSameAsTableau();
        assertSubsumedBy("A","Q",true);
        assertSubsumedBy("B","Q",false);
    }

    /**
     * The successor of an A reads a concept that the A gets only from the successor: the edge moves to the context
     * of the larger core.
     */
    public void testPredecessorConceptFromTheSuccessor() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(ObjectSomeValuesFrom(:r :B) :M) "
            +"SubClassOf(ObjectIntersectionOf(:B ObjectSomeValuesFrom(ObjectInverseOf(:r) :M)) :N) "
            +"SubClassOf(ObjectSomeValuesFrom(:r :N) :P)");
        assertSameAsTableau();
        assertSubsumedBy("A","P",true);
        assertSubsumedBy("B","N",false);
    }

    /** At least two successors are one successor without at-most restrictions. */
    public void testAtLeastTwo() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:A ObjectMinCardinality(2 :r :B)) SubClassOf(ObjectSomeValuesFrom(:r :B) :C)");
        assertSameAsTableau();
        assertSubsumedBy("A","C",true);
    }

    /** Every element is its own part through a reflexive property: an A has a part that is a B, and a D is an E. */
    public void testReflexiveProperty() throws Exception {
        loadOntologyWithAxioms("ReflexiveObjectProperty(:partOf) SubClassOf(:A :B) "
            +"SubClassOf(ObjectSomeValuesFrom(:partOf :B) :C) SubClassOf(:D ObjectAllValuesFrom(:partOf :E))");
        assertSameAsTableau();
        assertSubsumedBy("A","C",true);
        assertSubsumedBy("D","E",true);
    }

    /** A part-of graph with definitions, as in ReasonerCoreBlockingTest. */
    public void testPartOfGraph() throws Exception {
        loadOntologyWithAxioms(ReasonerCoreBlockingTest.partOfGraph(25,3,1));
        assertSameAsTableau();
    }

    /**
     * The subsumers of the lower approximation hold, and those that hold are subsumers in the upper approximation:
     * disjunctions, an at-most-two restriction and an at-least-two restriction with at-most restrictions.
     */
    public void testApproximations() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D) "
            +"SubClassOf(:E ObjectIntersectionOf(:A ObjectSomeValuesFrom(:r :F))) SubClassOf(ObjectSomeValuesFrom(:r :D) :G) "
            +"SubClassOf(:H ObjectMaxCardinality(2 :s :K)) SubClassOf(:H ObjectSomeValuesFrom(:s ObjectIntersectionOf(:K :L))) "
            +"SubClassOf(:M ObjectMinCardinality(2 :s :K)) SubClassOf(:M ObjectMaxCardinality(1 :s :K)) SubClassOf(:F :D)");
        Configuration tableau=new Configuration();
        tableau.useSaturation=false;
        createReasoner(tableau,null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        Set<AtomicConcept> elements=new HashSet<>();
        for (AtomicConcept concept : m_reasoner.getDLOntology().getAllAtomicConcepts())
            if (!Prefixes.isInternalIRI(concept.getIRI()))
                elements.add(concept);
        SaturationClassification lower=new SaturationClassification(m_reasoner.getDLOntology(),Approximation.LOWER);
        SaturationClassification upper=new SaturationClassification(m_reasoner.getDLOntology(),Approximation.UPPER);
        lower.saturate(elements);
        upper.saturate(elements);
        boolean lowerDiffers=false;
        for (AtomicConcept element : elements) {
            OWLClass owlClass=m_dataFactory.getOWLClass(IRI.create(element.getIRI()));
            boolean unsatisfiable=!m_reasoner.isSatisfiable(owlClass);
            Set<AtomicConcept> subsumers=new HashSet<>();
            m_reasoner.getSuperClasses(owlClass,false).entities().forEach(c -> subsumers.add(AtomicConcept.create(c.getIRI().toString())));
            m_reasoner.getEquivalentClasses(owlClass).entities().forEach(c -> subsumers.add(AtomicConcept.create(c.getIRI().toString())));
            subsumers.retainAll(elements);
            Set<AtomicConcept> lowerSubsumers=lower.getSubsumers(element);
            Set<AtomicConcept> upperSubsumers=upper.getSubsumers(element);
            if (lowerSubsumers==null)
                assertTrue(element.toString(),unsatisfiable);
            else if (!unsatisfiable) {
                lowerSubsumers.retainAll(elements);
                assertTrue(element.toString(),subsumers.containsAll(lowerSubsumers));
                lowerDiffers|=!lowerSubsumers.containsAll(subsumers);
            }
            if (upperSubsumers!=null) {
                assertFalse(element.toString(),unsatisfiable);
                assertTrue(element.toString(),upperSubsumers.containsAll(subsumers));
            }
        }
        // A is a D only through the disjunction
        assertTrue(lowerDiffers);
    }

    /** A disjunction isn't supported: the tableau classifies. */
    public void testDisjunctionNotSupported() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D)");
        createReasoner();
        assertFalse(SaturationClassification.isSupported(m_reasoner.getDLOntology()));
        assertSubsumedBy("A","D",true);
    }
}
