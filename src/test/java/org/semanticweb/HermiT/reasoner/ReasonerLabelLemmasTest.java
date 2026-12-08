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

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.blocking.AnywhereBlocking;
import org.semanticweb.HermiT.blocking.PairWiseDirectBlockingChecker;
import org.semanticweb.HermiT.existentials.AbstractExpansionStrategy;
import org.semanticweb.HermiT.existentials.CreationOrderStrategy;
import org.semanticweb.HermiT.existentials.LabelLemmas;
import org.semanticweb.HermiT.model.Atom;
import org.semanticweb.HermiT.model.AtomicConcept;
import org.semanticweb.HermiT.model.DescriptionGraph;
import org.semanticweb.HermiT.model.Individual;
import org.semanticweb.HermiT.tableau.InterruptFlag;
import org.semanticweb.HermiT.tableau.ReasoningTaskDescription;
import org.semanticweb.HermiT.tableau.Tableau;
import org.semanticweb.owlapi.reasoner.InferenceType;
@SuppressWarnings("javadoc")
public class ReasonerLabelLemmasTest extends AbstractReasonerTest {

    public ReasonerLabelLemmasTest(String name) {
        super(name);
    }

    /** these tests are about the tableau: Horn ontologies would be classified by saturation */
    @Override
    protected void createReasoner(Configuration configuration,Set<DescriptionGraph> descriptionGraphs) {
        configuration.useSaturation=false;
        super.createReasoner(configuration,descriptionGraphs);
    }

    protected LabelLemmas labelLemmas(Reasoner reasoner) {
        return ((AbstractExpansionStrategy)reasoner.getTableau().getExistentialsExpansionStrategy()).getLabelLemmas();
    }

    protected Configuration withoutLemmas() {
        Configuration c=new Configuration();
        c.useLabelLemmas=false;
        return c;
    }

    /**
     * The prototype for the key {A} of the r-successor of a C finds that A is unsatisfiable. The successor took A
     * by a choice: the clash goes back to that choice, so that the successor takes B, and C is satisfiable. Giving
     * the prototype's key an empty dependency set made C unsatisfiable.
     */
    public void testUnsatisfiableKeyOfAChoice() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:C ObjectSomeValuesFrom(:r ObjectUnionOf(:A :B))) "
            +"SubClassOf(:A ObjectSomeValuesFrom(:s :D)) SubClassOf(:A ObjectAllValuesFrom(:s :E)) DisjointClasses(:D :E) "
            +"SubClassOf(:B ObjectSomeValuesFrom(:s :D))");
        createReasoner();
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        // the key has A and internal concepts
        AtomicConcept a=AtomicConcept.create(NS+"A");
        assertTrue(labelLemmas(m_reasoner).getUnsatisfiableKeys().stream().anyMatch(key -> key.contains(a) && key.stream().allMatch(concept -> concept==a || concept.getIRI().startsWith("internal:"))));
        assertSatisfiable("C",true);
        assertSatisfiable("B",true);
        assertSatisfiable("A",false);
        String expected=getHierarchiesAsText();
        createReasoner(withoutLemmas(),null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertEquals(expected,getHierarchiesAsText());
    }

    /**
     * In a deterministic tableau, which keeps no dependency sets, an unsatisfiable key of a successor makes the test
     * unsatisfiable. Lemmas are used in the tests of the classification only: a test of a single class has an
     * additional ontology.
     */
    public void testUnsatisfiableKeyInADeterministicTableau() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:C ObjectSomeValuesFrom(:r :A)) "
            +"SubClassOf(:A ObjectSomeValuesFrom(:s :D)) SubClassOf(:A ObjectAllValuesFrom(:s :E)) DisjointClasses(:D :E) "
            +"SubClassOf(:B ObjectSomeValuesFrom(:r :F))");
        createReasoner();
        assertTrue(m_reasoner.getTableau().isDeterministic());
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        // the prototype of A has no model: no lemmas are stored
        assertFalse(labelLemmas(m_reasoner).getStatistics().startsWith("prototypes 0,"));
        assertSatisfiable("C",false);
        assertSatisfiable("A",false);
        assertSatisfiable("B",true);
    }

    /**
     * A key with a choice that fails only together with a choice outside the prototype's tree: the clash goes back
     * to that choice.
     */
    public void testChoiceAtTheParent() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:C ObjectUnionOf(:P :Q)) SubClassOf(:C ObjectSomeValuesFrom(:r :A)) "
            +"SubClassOf(:P ObjectAllValuesFrom(:r :G)) SubClassOf(ObjectIntersectionOf(:A :G) owl:Nothing) "
            +"SubClassOf(:A ObjectSomeValuesFrom(:s :A))");
        createReasoner();
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertFalse(labelLemmas(m_reasoner).getLemmas().isEmpty());
        assertSatisfiable("C",true);
        assertSubsumedBy("C","Q",true);
        assertSubsumedBy("C","P",false);
    }

    /**
     * Each lemma follows from its key, and each unsatisfiable key is unsatisfiable, as a tableau without lemmas
     * finds; the hierarchy is that of individual reuse.
     */
    public void testLemmasFollowFromTheirKeys() throws Exception {
        loadOntologyWithAxioms(ReasonerCoreBlockingTest.partOfGraph(12,3,7)
            +"SubClassOf(:C3 ObjectUnionOf(:C5 :D0)) SubClassOf(:C2 ObjectSomeValuesFrom(:synapse ObjectUnionOf(:C1 :C9))) "
            +"SubClassOf(:E ObjectSomeValuesFrom(:synapse ObjectIntersectionOf(:C4 :D1))) DisjointClasses(:C4 :D1)");
        createReasoner();
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        String hierarchy=getHierarchiesAsText();
        LabelLemmas labelLemmas=labelLemmas(m_reasoner);
        Map<Set<AtomicConcept>,AtomicConcept[]> lemmas=labelLemmas.getLemmas();
        Set<Set<AtomicConcept>> unsatisfiableKeys=labelLemmas.getUnsatisfiableKeys();
        assertFalse(lemmas.isEmpty());
        // the keys and lemmas have internal concepts: they are checked with the same DL-clauses
        Tableau tableau=new Tableau(new InterruptFlag(-1),null,new CreationOrderStrategy(new AnywhereBlocking(new PairWiseDirectBlockingChecker(),null)),true,m_reasoner.getDLOntology(),null,new HashMap<>());
        Individual individual=Individual.create("urn:test#a");
        int checked=0;
        for (Map.Entry<Set<AtomicConcept>,AtomicConcept[]> entry : lemmas.entrySet()) {
            Set<Atom> key=entry.getKey().stream().map(concept -> Atom.create(concept,individual)).collect(Collectors.toSet());
            for (AtomicConcept lemma : entry.getValue())
                if (!entry.getKey().contains(lemma)) {
                    assertFalse(entry.getKey()+" "+lemma,tableau.isSatisfiable(false,key,Collections.singleton(Atom.create(lemma,individual)),null,null,null,ReasoningTaskDescription.isABoxSatisfiable()));
                    checked++;
                }
        }
        for (Set<AtomicConcept> unsatisfiableKey : unsatisfiableKeys) {
            Set<Atom> key=unsatisfiableKey.stream().map(concept -> Atom.create(concept,individual)).collect(Collectors.toSet());
            assertFalse(unsatisfiableKey.toString(),tableau.isSatisfiable(false,key,null,null,null,null,ReasoningTaskDescription.isABoxSatisfiable()));
            checked++;
        }
        assertTrue(checked>20);
        Configuration c=withoutLemmas();
        c.existentialStrategyType=Configuration.ExistentialStrategyType.INDIVIDUAL_REUSE;
        createReasoner(c,null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertEquals(hierarchy,getHierarchiesAsText());
    }

    /**
     * With lemmas, the part-of graph of ReasonerLargeModelTest, which runs out of memory without them, is classified
     * with creation order: the nodes take the concepts that their children would add before they are expanded and
     * blocked. The hierarchy is that of individual reuse.
     */
    public void testLargeModelWithoutSwitch() throws Exception {
        loadOntologyWithAxioms(ReasonerCoreBlockingTest.partOfGraph(25,3,1));
        Configuration c=new Configuration();
        c.existentialStrategyType=Configuration.ExistentialStrategyType.INDIVIDUAL_REUSE;
        createReasoner(c,null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        String expected=getHierarchiesAsText();
        List<String> warnings=new ArrayList<>();
        c=new Configuration();
        c.warningMonitor=warnings::add;
        createReasoner(c,null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertEquals(expected,getHierarchiesAsText());
        assertTrue(warnings.toString(),warnings.isEmpty());
    }

    protected Configuration withBlockingByPrototype() {
        Configuration c=new Configuration();
        c.useBlockingByPrototype=true;
        return c;
    }

    /**
     * The r-successor of a C has the label of its prototype, whose r-predecessor is a D. As r is inverse functional,
     * the node's r-predecessor, the C, which isn't a D, would have to be that one: the node can't be blocked by its
     * prototype, and C is unsatisfiable.
     */
    public void testBlockingByPrototypeWithParentAndChildInOneClause() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:C ObjectComplementOf(:D)) SubClassOf(:C ObjectSomeValuesFrom(:r :A)) "
            +"SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:r) :D)) InverseFunctionalObjectProperty(:r) "
            +"SubClassOf(:E ObjectSomeValuesFrom(:r :A))");
        createReasoner(withBlockingByPrototype(),null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertFalse(labelLemmas(m_reasoner).getLemmas().isEmpty());
        assertSatisfiable("C",false);
        assertSatisfiable("A",true);
        assertSatisfiable("E",true);
    }

    /**
     * With blocking by prototype, nodes are blocked by prototypes of the same test and of earlier ones, and the
     * hierarchy is that of individual reuse.
     */
    public void testBlockingByPrototype() throws Exception {
        loadOntologyWithAxioms(ReasonerCoreBlockingTest.partOfGraph(25,3,1)
            +"SubClassOf(:C3 ObjectUnionOf(:C5 :D0)) SubClassOf(:C2 ObjectSomeValuesFrom(:synapse ObjectUnionOf(:C1 :C9)))");
        Configuration c=new Configuration();
        c.existentialStrategyType=Configuration.ExistentialStrategyType.INDIVIDUAL_REUSE;
        createReasoner(c,null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        String expected=getHierarchiesAsText();
        createReasoner(withBlockingByPrototype(),null);
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertEquals(expected,getHierarchiesAsText());
        String statistics=labelLemmas(m_reasoner).getStatistics();
        assertFalse(statistics,statistics.endsWith("blocked by prototypes 0"));
    }

    /**
     * Lemmas aren't used with nominals: a prototype's tree could reach the nominal's node.
     */
    public void testNoLemmasWithNominals() throws Exception {
        loadOntologyWithAxioms("SubClassOf(:C ObjectSomeValuesFrom(:r :A)) SubClassOf(:A ObjectHasValue(:s :a))");
        createReasoner();
        m_reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertTrue(labelLemmas(m_reasoner).getLemmas().isEmpty());
        assertFalse(labelLemmas(m_reasoner).isActive());
    }
}
