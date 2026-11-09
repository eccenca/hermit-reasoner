package org.semanticweb.HermiT.reasoner;

import org.semanticweb.HermiT.Configuration;
import org.semanticweb.owlapi.reasoner.InferenceType;
@SuppressWarnings("javadoc")
public class ReasonerIndividualReuseTest extends ReasonerTest {

    public ReasonerIndividualReuseTest(String name) {
        super(name);
    }

    @Override
    protected Configuration getConfiguration() {
        Configuration configuration = super.getConfiguration();
        configuration.existentialStrategyType = Configuration.ExistentialStrategyType.INDIVIDUAL_REUSE;
        return configuration;
    }

    /**
     * Expanding an existential with individual reuse pushes a branching point while the search for existentials
     * goes through the nodes. Backtracking to it lost the nodes after the one being expanded, so that a model of the
     * ABox was accepted with existentials not expanded, and the classification missed C6 SubClassOf C3. From the
     * property test corpus (p22_0390).
     */
    public void testBacktrackingDuringExistentialExpansion() throws Exception {
        String axioms="SubObjectPropertyOf(:p :r) EquivalentObjectProperties(:q :p) ObjectPropertyDomain(:p :C3) "
                + "SymmetricObjectProperty(:r) ObjectPropertyDomain(:r :C6) SymmetricObjectProperty(:s) AsymmetricObjectProperty(:q) "
                + "SubClassOf(:C0 ObjectMaxCardinality(2 :s)) DisjointClasses(:C2 :C0) SubClassOf(:C0 ObjectSomeValuesFrom(:s :C5)) "
                + "SubClassOf(:C0 ObjectAllValuesFrom(:r ObjectHasSelf(:s))) "
                + "SubClassOf(:C3 ObjectSomeValuesFrom(:p ObjectSomeValuesFrom(:p ObjectAllValuesFrom(:r :C6)))) "
                + "SubClassOf(:C6 ObjectUnionOf(ObjectSomeValuesFrom(:q ObjectAllValuesFrom(:p :C1)) ObjectComplementOf(:C6))) "
                + "SubClassOf(:C0 ObjectMinCardinality(1 :s)) SubClassOf(:C4 :C0) SubClassOf(:C0 ObjectHasValue(:p :i0)) SubClassOf(:C6 :C2) "
                + "ClassAssertion(ObjectUnionOf(ObjectOneOf(:i1) ObjectAllValuesFrom(:q :C6)) :i6) ClassAssertion(ObjectComplementOf(:C1) :i4) "
                + "ObjectPropertyAssertion(:r :i0 :i5) ClassAssertion(ObjectAllValuesFrom(:r ObjectComplementOf(:C1)) :i1) "
                + "ObjectPropertyAssertion(:r :i4 :i0) ClassAssertion(ObjectMaxCardinality(1 :r) :i6) ObjectPropertyAssertion(:s :i0 :i3) "
                + "NegativeObjectPropertyAssertion(:q :i0 :i6) ClassAssertion(ObjectIntersectionOf(:C3 ObjectSomeValuesFrom(:r :C5)) :i6) "
                + "ObjectPropertyAssertion(:q :i4 :i7) ObjectPropertyAssertion(:r :i0 :i0) DifferentIndividuals(:i6 :i7)";
        loadReasonerWithAxioms(axioms);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertSubsumedBy("C6","C3",true);
        assertSubsumedBy("C3","C6",true);
    }
}
