package org.semanticweb.HermiT.reasoner;

import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.hierarchy.SaturationClassification;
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

    /** A part-of graph with definitions, as in ReasonerCoreBlockingTest. */
    public void testPartOfGraph() throws Exception {
        loadOntologyWithAxioms(ReasonerCoreBlockingTest.partOfGraph(25,3,1));
        assertSameAsTableau();
    }

    /** A disjunction isn't supported: the tableau classifies. */
    public void testDisjunctionNotSupported() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D)");
        createReasoner();
        assertFalse(SaturationClassification.isSupported(m_reasoner.getDLOntology()));
        assertSubsumedBy("A","D",true);
    }
}
