package org.semanticweb.HermiT.reasoner;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.model.DescriptionGraph;
import org.semanticweb.owlapi.reasoner.InferenceType;
@SuppressWarnings("javadoc")
public class ReasonerLargeModelTest extends AbstractReasonerTest {

    public ReasonerLargeModelTest(String name) {
        super(name);
    }

    /** these tests are about the tableau: Horn ontologies would be classified by saturation */
    @Override
    protected void createReasoner(Configuration configuration,Set<DescriptionGraph> descriptionGraphs) {
        configuration.useSaturation=false;
        super.createReasoner(configuration,descriptionGraphs);
    }

    /**
     * With creation order and without label lemmas, the classification of this part-of graph builds subtrees that are
     * blocked only after they were expanded, until memory runs out. The reasoner switches to individual reuse, which
     * gives the hierarchy within seconds.
     */
    public void testSwitchToIndividualReuse() throws Exception {
        loadOntologyWithAxioms(ReasonerCoreBlockingTest.partOfGraph(25,3,1));
        Configuration c=new Configuration();
        c.existentialStrategyType=Configuration.ExistentialStrategyType.INDIVIDUAL_REUSE;
        createReasoner(c,null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        String expected=getHierarchiesAsText();
        List<String> warnings=new ArrayList<>();
        c=new Configuration();
        c.useLabelLemmas=false;
        c.warningMonitor=warnings::add;
        createReasoner(c,null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertEquals(expected,getHierarchiesAsText());
        assertEquals(1,warnings.size());
        assertTrue(warnings.get(0),warnings.get(0).contains("INDIVIDUAL_REUSE"));
    }

    /**
     * A smaller part-of graph builds such subtrees too (88,920 indirectly blocked tree nodes in one test), but stays
     * below the limit: no switch.
     */
    public void testNoSwitchBelowTheLimit() throws Exception {
        loadOntologyWithAxioms(ReasonerCoreBlockingTest.partOfGraph(20,3,1));
        List<String> warnings=new ArrayList<>();
        Configuration c=new Configuration();
        c.useLabelLemmas=false;
        c.warningMonitor=warnings::add;
        createReasoner(c,null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertTrue(warnings.isEmpty());
    }
}
