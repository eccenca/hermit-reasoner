/* Copyright 2008, 2009, 2010 by the Oxford University Computing Laboratory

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
package org.semanticweb.HermiT.tableau;

import java.io.Serializable;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.semanticweb.HermiT.existentials.ExistentialExpansionStrategy;
import org.semanticweb.HermiT.existentials.LabelLemmas;
import org.semanticweb.HermiT.model.Atom;
import org.semanticweb.HermiT.model.AtLeastConcept;
import org.semanticweb.HermiT.model.AtomicConcept;
import org.semanticweb.HermiT.model.AtomicRole;
import org.semanticweb.HermiT.model.Constant;
import org.semanticweb.HermiT.model.ConstantEnumeration;
import org.semanticweb.HermiT.model.DLClause;
import org.semanticweb.HermiT.model.DLOntology;
import org.semanticweb.HermiT.model.DLPredicate;
import org.semanticweb.HermiT.model.DescriptionGraph;
import org.semanticweb.HermiT.model.Equality;
import org.semanticweb.HermiT.model.ExistentialConcept;
import org.semanticweb.HermiT.model.Individual;
import org.semanticweb.HermiT.model.InverseRole;
import org.semanticweb.HermiT.model.Inequality;
import org.semanticweb.HermiT.model.InternalDatatype;
import org.semanticweb.HermiT.model.LiteralConcept;
import org.semanticweb.HermiT.model.NegatedAtomicRole;
import org.semanticweb.HermiT.model.Role;
import org.semanticweb.HermiT.model.Term;
import org.semanticweb.HermiT.monitor.TableauMonitor;
import org.semanticweb.HermiT.tableau.Node.NodeState;

/**
 * This class coordinates the main tableau expansion for a given DLOntology
 * (a normalized and clausified ontology). It represents the state of a run
 * on a set of clauses and coordinates the extension of the ABox and also the
 * retraction of facts when backtracking. Before starting the expansion,
 * the given clauses are (for better performance) preprocessed via the
 * HyperresolutionManager into a compiled and executable form.
 */
public final class Tableau implements Serializable {
    private static final long serialVersionUID=-28982363158925221L;

    protected final InterruptFlag m_interruptFlag;
    protected final Map<String,Object> m_parameters;
    protected final TableauMonitor m_tableauMonitor;
    protected final ExistentialExpansionStrategy m_existentialExpansionStrategy;
    protected final DLOntology m_permanentDLOntology;
    protected DLOntology m_additionalDLOntology;
    protected final DependencySetFactory m_dependencySetFactory;
    protected final ExtensionManager m_extensionManager;
    protected final ClashManager m_clashManager;
    protected final HyperresolutionManager m_permanentHyperresolutionManager;
    protected HyperresolutionManager m_additionalHyperresolutionManager;
    protected final MergingManager m_mergingManager;
    protected final ExistentialExpansionManager m_existentialExpasionManager;
    protected final NominalIntroductionManager m_nominalIntroductionManager;
    protected final DescriptionGraphManager m_descriptionGraphManager;
    protected final DatatypeManager m_datatypeManager;
    protected final List<List<ExistentialConcept>> m_existentialConceptsBuffers;
    protected final boolean m_useDisjunctionLearning;
    protected final boolean m_hasDescriptionGraphs;
    protected BranchingPoint[] m_branchingPoints;
    protected int m_currentBranchingPoint;
    protected int m_nonbacktrackableBranchingPoint;
    protected boolean m_isCurrentModelDeterministic;
    protected boolean m_needsThingExtension;
    protected boolean m_needsNamedExtension;
    protected boolean m_needsRDFSLiteralExtension;
    protected boolean m_checkDatatypes;
    protected boolean m_checkUnknownDatatypeRestrictions;
    protected int m_allocatedNodes;
    protected int m_numberOfNodesInTableau;
    protected int m_numberOfMergedOrPrunedNodes;
    protected int m_numberOfNodeCreations;
    protected Node m_firstFreeNode;
    protected Node m_firstTableauNode;
    protected Node m_lastTableauNode;
    protected Node m_lastMergedOrPrunedNode;
    protected GroundDisjunction m_firstGroundDisjunction;
    protected GroundDisjunction m_firstUnprocessedGroundDisjunction;
    protected GroundDisjunction m_firstUnprocessedRootGroundDisjunction;
    /**
     * true if the ground disjunctions over root nodes are taken newest first (see
     * nextUnprocessedGroundDisjunction): only with at least ROOT_NEWEST_FIRST_INDIVIDUALS individuals
     */
    protected boolean m_rootDisjunctionsNewestFirst;
    /** the number of individuals from which the ground disjunctions over root nodes are taken newest first */
    public static final int ROOT_NEWEST_FIRST_INDIVIDUALS=100;
    /**
     * With nominals, every test loads the whole ABox, so that every test made the choices for all
     * individuals again: with many linked individuals, classification and realisation took time
     * quadratic in their number. A test now starts from a model of the ABox that is built once, by
     * adding its facts behind a branching point above the choices of that model, and backtracking to
     * that branching point undoes the test. If a clash of the test depends on a choice of the model,
     * the test can't backtrack to it, and it is done from scratch instead.
     */
    protected int m_aboxModelLevel=-1;
    /**
     * A test throws a LargeModelException once this many of its tree nodes are indirectly blocked, 0 for no limit.
     * With the creation order strategy, a node can be expanded before its label is complete, and be blocked only
     * when the concepts from its children complete it: its subtree stays in the model. In the 9,000 classes of the
     * Drosophila anatomy ontology (ore_ont_9944 of the ORE 2015 corpus), with part-of transitive and many inverse
     * properties, every test did this level after level until 16 GB were used up; in the ORE 2015 classification
     * corpus, the test ontologies and the benchmarks, the tests that end have at most 13,366 such nodes.
     */
    protected int m_largeModelLimit;
    /** the tree nodes created since the start of the current test, for checking m_largeModelLimit */
    protected int m_treeNodesCreatedInTest;
    /** the number of tree nodes created between two checks of m_largeModelLimit */
    public static final int LARGE_MODEL_CHECK_INTERVAL=20000;
    protected boolean m_aboxModelInconsistent;
    protected boolean m_aboxModelDeterministic;
    protected Map<Term,Node> m_aboxModelTermsToNodes;
    /**
     * true if the additional DL-ontology only extends the model of the ABox (see extendsABoxModel): the
     * model is kept, and its facts are loaded on the model like those of a test
     */
    protected boolean m_additionalExtendsABoxModel;
    /** the nodes other than those of individuals that are active and not blocked in the model of the ABox */
    protected Set<Node> m_aboxModelCompleteNodes=new HashSet<>();
    /** the number of tuples of the binary extension table that belong to the model of the ABox */
    protected int m_aboxModelBinaryTuples;
    /** counts the models of the ABox built, so that what is read off one can be kept */
    protected int m_aboxModelNumber;
    /**
     * After a test that was done from scratch, the model of the ABox has to be built again; the
     * number of tests done from scratch right away doubles with every such test in a row, so that
     * tests that are mostly done from scratch (e.g. instance tests) don't build it every time.
     */
    protected int m_testsFromScratch;
    protected int m_nextTestsFromScratch=1;
    /** if true, every test on the model of the ABox is done from scratch too, and the results are compared */
    protected static final boolean VERIFY_ABOX_MODEL=Boolean.getBoolean("org.semanticweb.HermiT.verifyABoxModel");
    /**
     * How many more backtrackings than the next disjunct a disjunct of a ground disjunction needs to move past
     * the end of its partition (see GroundDisjunctionHeader.increaseNumberOfBacktrackings): 1,000 plus 5 per
     * individual, as in a large ABox every individual may backtrack from a disjunct once per model (20,000
     * linked pizzas: with 1,000, the existentials were tried first and the types took 25 % longer).
     */
    protected final int m_crossPartitionBacktrackings;
    /**
     * The concepts that the disjunctions of each node try last, for a model that has as few of them
     * as possible; null for the usual order.
     */
    protected Map<Individual,Set<AtomicConcept>> m_conceptsToAvoid;
    protected Map<Node,Set<AtomicConcept>> m_conceptsToAvoidByNode;
    /** retrievals of the neighbours of a node, for isSatisfiedByNeighbour */
    protected transient ExtensionTable.Retrieval m_neighbourRetrieval01Bound;
    protected transient ExtensionTable.Retrieval m_neighbourRetrieval02Bound;
    /** the number of iterations after which a test stops with an IterationLimitExceededException, 0 for no limit */
    protected long m_iterationLimit;
    protected long m_iterationsOfLastRun;
    protected long m_aboxModelIterations;

    /**
     * @param interruptFlag interruptFlag
     * @param tableauMonitor tableauMonitor
     * @param existentialsExpansionStrategy existentialsExpansionStrategy
     * @param useDisjunctionLearning useDisjunctionLearning
     * @param permanentDLOntology permanentDLOntology
     * @param additionalDLOntology additionalDLOntology
     * @param parameters parameters
     */
    public Tableau(InterruptFlag interruptFlag,TableauMonitor tableauMonitor,ExistentialExpansionStrategy existentialsExpansionStrategy,boolean useDisjunctionLearning,DLOntology permanentDLOntology,DLOntology additionalDLOntology,Map<String,Object> parameters) {
        if (additionalDLOntology!=null && !additionalDLOntology.getAllDescriptionGraphs().isEmpty())
            throw new IllegalArgumentException("Additional ontology cannot contain description graphs.");
        m_interruptFlag=interruptFlag;
        m_interruptFlag.startTask();
        try {
            m_parameters=parameters;
            m_tableauMonitor=tableauMonitor;
            m_existentialExpansionStrategy=existentialsExpansionStrategy;
            m_permanentDLOntology=permanentDLOntology;
            m_additionalDLOntology=additionalDLOntology;
            m_dependencySetFactory=new DependencySetFactory();
            m_extensionManager=new ExtensionManager(this);
            m_clashManager=new ClashManager(this);
            m_permanentHyperresolutionManager=new HyperresolutionManager(this,m_permanentDLOntology.getDLClauses());
            if (m_additionalDLOntology!=null)
                m_additionalHyperresolutionManager=new HyperresolutionManager(this,m_additionalDLOntology.getDLClauses());
            else
                m_additionalHyperresolutionManager=null;
            m_mergingManager=new MergingManager(this);
            m_existentialExpasionManager=new ExistentialExpansionManager(this);
            m_nominalIntroductionManager=new NominalIntroductionManager(this);
            m_descriptionGraphManager=new DescriptionGraphManager(this);
            m_datatypeManager=new DatatypeManager(this);
            m_existentialExpansionStrategy.initialize(this);
            m_existentialConceptsBuffers=new ArrayList<>();
            m_useDisjunctionLearning=useDisjunctionLearning;
            m_hasDescriptionGraphs=!m_permanentDLOntology.getAllDescriptionGraphs().isEmpty();
            m_crossPartitionBacktrackings=(int)Math.min(Integer.MAX_VALUE,1000L+5L*m_permanentDLOntology.getAllIndividuals().size());
            m_branchingPoints=new BranchingPoint[2];
            m_currentBranchingPoint=-1;
            m_nonbacktrackableBranchingPoint=-1;
            updateFlagsDependentOnAdditionalOntology();
            if (m_tableauMonitor!=null)
                m_tableauMonitor.setTableau(this);
        }
        finally {
            m_interruptFlag.endTask();
        }
    }
    /**
     * @return interrupt flag
     */
    public InterruptFlag getInterruptFlag() {
        return m_interruptFlag;
    }
    /**
     * @return permanent dl ontology
     */
    public DLOntology getPermanentDLOntology() {
        return m_permanentDLOntology;
    }
    /**
     * @return additional dl ontology
     */
    public DLOntology getAdditionalDLOntology() {
        return m_additionalDLOntology;
    }
    /**
     * @return parameters
     */
    public Map<String,Object> getParameters() {
        return m_parameters;
    }
    /**
     * @return monitor
     */
    public TableauMonitor getTableauMonitor() {
        return m_tableauMonitor;
    }
    /**
     * @return existential expansion strategy
     */
    public ExistentialExpansionStrategy getExistentialsExpansionStrategy() {
        return m_existentialExpansionStrategy;
    }
    /**
     * @return true if deterministic
     */
    public boolean isDeterministic() {
        return m_permanentDLOntology.isHorn() && (m_additionalDLOntology==null || m_additionalDLOntology.isHorn()) && m_existentialExpansionStrategy.isDeterministic();
    }
    /**
     * @return dependency set factory
     */
    public DependencySetFactory getDependencySetFactory() {
        return m_dependencySetFactory;
    }
    /**
     * @return extension manager
     */
    public ExtensionManager getExtensionManager() {
        return m_extensionManager;
    }
    /**
     * @return permanent hyperresolution manager
     */
    public HyperresolutionManager getPermanentHyperresolutionManager() {
        return m_permanentHyperresolutionManager;
    }
    /**
     * @return additional hyperresolution manager
     */
    public HyperresolutionManager getAdditionalHyperresolutionManager() {
        return m_additionalHyperresolutionManager;
    }
    /**
     * @return merging manager
     */
    public MergingManager getMergingManager() {
        return m_mergingManager;
    }
    /**
     * @return existential expansion manager
     */
    public ExistentialExpansionManager getExistentialExpansionManager() {
        return m_existentialExpasionManager;
    }
    /**
     * @return nominal introduction manager
     */
    public NominalIntroductionManager getNominalIntroductionManager() {
        return m_nominalIntroductionManager;
    }
    /**
     * @return description manager
     */
    public DescriptionGraphManager getDescriptionGraphManager() {
        return m_descriptionGraphManager;
    }
    /**
     * Clear tableau.
     */
    public void clear() {
        m_allocatedNodes=0;
        m_numberOfNodesInTableau=0;
        m_numberOfMergedOrPrunedNodes=0;
        m_numberOfNodeCreations=0;
        m_firstFreeNode=null;
        m_firstTableauNode=null;
        m_lastTableauNode=null;
        m_lastMergedOrPrunedNode=null;
        m_firstGroundDisjunction=null;
        m_firstUnprocessedGroundDisjunction=null;
        m_firstUnprocessedRootGroundDisjunction=null;
        m_branchingPoints=new BranchingPoint[2];
        m_currentBranchingPoint=-1;
        m_nonbacktrackableBranchingPoint=-1;
        m_dependencySetFactory.clear();
        m_extensionManager.clear();
        m_clashManager.clear();
        m_permanentHyperresolutionManager.clear();
        if (m_additionalHyperresolutionManager!=null)
            m_additionalHyperresolutionManager.clear();
        m_mergingManager.clear();
        m_existentialExpasionManager.clear();
        m_nominalIntroductionManager.clear();
        m_descriptionGraphManager.clear();
        m_isCurrentModelDeterministic=true;
        m_existentialExpansionStrategy.clear();
        m_datatypeManager.clear();
        m_existentialConceptsBuffers.clear();
        m_aboxModelLevel=-1;
        if (m_tableauMonitor!=null)
            m_tableauMonitor.tableauCleared();
    }
    /**
     * @param additionalDLOntology additionalDLOntology
     * @return true if supports additional dl ontology
     */
    public boolean supportsAdditionalDLOntology(DLOntology additionalDLOntology) {
        boolean hasInverseRoles=(m_permanentDLOntology.hasInverseRoles() || (m_additionalDLOntology!=null && m_additionalDLOntology.hasInverseRoles()));
        boolean hasNominals=(m_permanentDLOntology.hasNominals() || (m_additionalDLOntology!=null && m_additionalDLOntology.hasNominals()));
        boolean isHorn=(m_permanentDLOntology.isHorn() || (m_additionalDLOntology!=null && m_additionalDLOntology.isHorn()));
        boolean permanentHasBottomObjectProperty=m_permanentDLOntology.containsObjectRole(AtomicRole.BOTTOM_OBJECT_ROLE);
        boolean hasBottomObjectProperty=(permanentHasBottomObjectProperty || (m_additionalDLOntology!=null && m_additionalDLOntology.containsObjectRole(AtomicRole.BOTTOM_OBJECT_ROLE)));
        if (!additionalDLOntology.getAllDescriptionGraphs().isEmpty() || (additionalDLOntology.hasInverseRoles() && !hasInverseRoles) || (additionalDLOntology.hasNominals() && !hasNominals) || (!additionalDLOntology.isHorn() && isHorn) || (hasBottomObjectProperty && !permanentHasBottomObjectProperty))
            return false;
        for (DLClause dlClause : additionalDLOntology.getDLClauses())
            if (dlClause.isAtomicRoleInclusion() || dlClause.isAtomicRoleInverseInclusion() || dlClause.isFunctionalityAxiom() || dlClause.isInverseFunctionalityAxiom())
                return false;
        return true;
    }
    /**
     * @param additionalDLOntology additionalDLOntology
     */
    public void setAdditionalDLOntology(DLOntology additionalDLOntology) {
        if (!supportsAdditionalDLOntology(additionalDLOntology))
            throw new IllegalArgumentException("Additional DL-ontology contains features that are incompatible with this tableau.");
        boolean previousExtendsABoxModel=m_additionalDLOntology==null || m_additionalExtendsABoxModel;
        boolean needsThingExtension=m_needsThingExtension;
        boolean needsNamedExtension=m_needsNamedExtension;
        boolean needsRDFSLiteralExtension=m_needsRDFSLiteralExtension;
        m_additionalDLOntology=additionalDLOntology;
        m_additionalHyperresolutionManager=new HyperresolutionManager(this,m_additionalDLOntology.getDLClauses());
        m_existentialExpansionStrategy.additionalDLOntologySet(m_additionalDLOntology);
        m_datatypeManager.additionalDLOntologySet(m_additionalDLOntology);
        updateFlagsDependentOnAdditionalOntology();
        // the model was built without these extensions
        m_additionalExtendsABoxModel=previousExtendsABoxModel && extendsABoxModel(additionalDLOntology) && needsThingExtension==m_needsThingExtension && needsNamedExtension==m_needsNamedExtension && needsRDFSLiteralExtension==m_needsRDFSLiteralExtension;
        if (!m_additionalExtendsABoxModel)
            forgetABoxModel();
    }
    /**
     * The model of the ABox is a model of the additional DL-ontology too, without its facts, if each of its
     * DL-clauses has a predicate in its body that the permanent DL-ontology doesn't have, such as the fresh
     * concepts of the axioms that the classification of object properties and the reading-off of property
     * instances add: such a DL-clause applies to the facts derived from the additional facts only. Its facts
     * can then be added to the model like those of a test, instead of covering the whole ABox from scratch
     * (two runs of 7 seconds each, for 20,000 linked pizzas).
     *
     * @param additionalDLOntology additional DL-ontology
     * @return true if it only extends the model of the ABox
     */
    protected boolean extendsABoxModel(DLOntology additionalDLOntology) {
        if (m_permanentDLOntology.hasNominals()!=(m_permanentDLOntology.hasNominals() || additionalDLOntology.hasNominals()))
            return false;
        Set<Object> permanentPredicates=new HashSet<>();
        permanentPredicates.addAll(m_permanentDLOntology.getAllAtomicConcepts());
        permanentPredicates.addAll(m_permanentDLOntology.getAllAtomicObjectRoles());
        permanentPredicates.addAll(m_permanentDLOntology.getAllAtomicDataRoles());
        for (DLClause dlClause : additionalDLOntology.getDLClauses()) {
            boolean guarded=false;
            for (int index=0;index<dlClause.getBodyLength() && !guarded;index++) {
                DLPredicate dlPredicate=dlClause.getBodyAtom(index).getDLPredicate();
                guarded=(dlPredicate instanceof AtomicConcept || dlPredicate instanceof AtomicRole) && !permanentPredicates.contains(dlPredicate);
            }
            if (!guarded)
                return false;
        }
        return true;
    }
    /**
     * Clear additional ontology.
     */
    public void clearAdditionalDLOntology() {
        if (m_additionalDLOntology!=null && !m_additionalExtendsABoxModel)
            forgetABoxModel();
        m_additionalExtendsABoxModel=false;
        m_additionalDLOntology=null;
        m_additionalHyperresolutionManager=null;
        m_existentialExpansionStrategy.additionalDLOntologyCleared();
        m_datatypeManager.additionalDLOntologyCleared();
        updateFlagsDependentOnAdditionalOntology();
    }
    /**
     * The model of the ABox is built with the DL-clauses of the additional DL-ontology too, so it
     * no longer holds when these change.
     */
    protected void forgetABoxModel() {
        m_aboxModelLevel=-1;
        m_aboxModelInconsistent=false;
    }
    /**
     * @return true if there is an additional DL-ontology with facts, which the model of the ABox
     *         doesn't have: with the DL-clauses of an additional DL-ontology, e.g. the one for the
     *         classification of object properties, tests that don't load its facts start from a
     *         model of the ABox too, so that they don't each cover the whole ABox again
     */
    protected boolean hasAdditionalFacts() {
        return m_additionalDLOntology!=null && (!m_additionalDLOntology.getPositiveFacts().isEmpty() || !m_additionalDLOntology.getNegativeFacts().isEmpty());
    }
    protected void updateFlagsDependentOnAdditionalOntology() {
        m_needsThingExtension=m_permanentHyperresolutionManager.m_tupleConsumersByDeltaPredicate.containsKey(AtomicConcept.THING);
        m_needsNamedExtension=m_permanentHyperresolutionManager.m_tupleConsumersByDeltaPredicate.containsKey(AtomicConcept.INTERNAL_NAMED);
        m_needsRDFSLiteralExtension=m_permanentHyperresolutionManager.m_tupleConsumersByDeltaPredicate.containsKey(InternalDatatype.RDFS_LITERAL);
        m_checkDatatypes=m_permanentDLOntology.hasDatatypes();
        m_checkUnknownDatatypeRestrictions=m_permanentDLOntology.hasUnknownDatatypeRestrictions();
        int numberOfIndividuals=m_permanentDLOntology.getAllIndividuals().size();
        if (m_additionalDLOntology!=null)
            numberOfIndividuals+=m_additionalDLOntology.getAllIndividuals().size();
        m_rootDisjunctionsNewestFirst=numberOfIndividuals>=ROOT_NEWEST_FIRST_INDIVIDUALS;
        if (m_additionalHyperresolutionManager!=null) {
            m_needsThingExtension|=m_additionalHyperresolutionManager.m_tupleConsumersByDeltaPredicate.containsKey(AtomicConcept.THING);
            m_needsNamedExtension|=m_additionalHyperresolutionManager.m_tupleConsumersByDeltaPredicate.containsKey(AtomicConcept.INTERNAL_NAMED);
            m_needsRDFSLiteralExtension|=m_additionalHyperresolutionManager.m_tupleConsumersByDeltaPredicate.containsKey(InternalDatatype.RDFS_LITERAL);
        }
        if (m_additionalDLOntology!=null) {
            m_checkDatatypes|=m_additionalDLOntology.hasDatatypes();
            m_checkUnknownDatatypeRestrictions|=m_additionalDLOntology.hasUnknownDatatypeRestrictions();
        }
    }
    /**
     * @param loadAdditionalABox loadAdditionalABox
     * @param perTestPositiveFactsNoDependency perTestPositiveFactsNoDependency
     * @param perTestNegativeFactsNoDependency perTestNegativeFactsNoDependency
     * @param perTestPositiveFactsDummyDependency perTestPositiveFactsDummyDependency
     * @param perTestNegativeFactsDummyDependency perTestNegativeFactsDummyDependency
     * @param nodesForIndividuals nodesForIndividuals
     * @param reasoningTaskDescription reasoningTaskDescription
     * @return true if satisfiable
     */
    public boolean isSatisfiable(boolean loadAdditionalABox,Set<Atom> perTestPositiveFactsNoDependency,Set<Atom> perTestNegativeFactsNoDependency,Set<Atom> perTestPositiveFactsDummyDependency,Set<Atom> perTestNegativeFactsDummyDependency,Map<Individual,Node> nodesForIndividuals,ReasoningTaskDescription reasoningTaskDescription) {
        boolean loadPermanentABox=m_permanentDLOntology.hasNominals() || (m_additionalDLOntology!=null && m_additionalDLOntology.hasNominals());
        return isSatisfiable(loadPermanentABox,loadAdditionalABox,perTestPositiveFactsNoDependency,perTestNegativeFactsNoDependency,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency,new HashMap<>(),nodesForIndividuals,reasoningTaskDescription);
    }
    /**
     * @param loadPermanentABox loadPermanentABox
     * @param loadAdditionalABox loadAdditionalABox
     * @param perTestPositiveFactsNoDependency perTestPositiveFactsNoDependency
     * @param perTestNegativeFactsNoDependency perTestNegativeFactsNoDependency
     * @param perTestPositiveFactsDummyDependency perTestPositiveFactsDummyDependency
     * @param perTestNegativeFactsDummyDependency perTestNegativeFactsDummyDependency
     * @param nodesForIndividuals nodesForIndividuals
     * @param reasoningTaskDescription reasoningTaskDescription
     * @return true if satisfiable
     */
    public boolean isSatisfiable(boolean loadPermanentABox,boolean loadAdditionalABox,Set<Atom> perTestPositiveFactsNoDependency,Set<Atom> perTestNegativeFactsNoDependency,Set<Atom> perTestPositiveFactsDummyDependency,Set<Atom> perTestNegativeFactsDummyDependency,Map<Individual,Node> nodesForIndividuals,ReasoningTaskDescription reasoningTaskDescription) {
        return isSatisfiable(loadPermanentABox,loadAdditionalABox,perTestPositiveFactsNoDependency,perTestNegativeFactsNoDependency,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency,new HashMap<>(),nodesForIndividuals,reasoningTaskDescription);
    }
    /**
     * @param loadPermanentABox loadPermanentABox
     * @param loadAdditionalABox loadAdditionalABox
     * @param perTestPositiveFactsNoDependency perTestPositiveFactsNoDependency
     * @param perTestNegativeFactsNoDependency perTestNegativeFactsNoDependency
     * @param perTestPositiveFactsDummyDependency perTestPositiveFactsDummyDependency
     * @param perTestNegativeFactsDummyDependency perTestNegativeFactsDummyDependency
     * @param termsToNodes termsToNodes
     * @param nodesForIndividuals nodesForIndividuals
     * @param reasoningTaskDescription reasoningTaskDescription
     * @return true if satisfiable
     */
    public boolean isSatisfiable(boolean loadPermanentABox,boolean loadAdditionalABox,Set<Atom> perTestPositiveFactsNoDependency,Set<Atom> perTestNegativeFactsNoDependency,Set<Atom> perTestPositiveFactsDummyDependency,Set<Atom> perTestNegativeFactsDummyDependency,Map<Term,Node> termsToNodes,Map<Individual,Node> nodesForIndividuals,ReasoningTaskDescription reasoningTaskDescription) {
        m_treeNodesCreatedInTest=0;
        if (m_tableauMonitor!=null)
            m_tableauMonitor.isSatisfiableStarted(reasoningTaskDescription);
        if (canBuildABoxModelAvoiding(loadPermanentABox,loadAdditionalABox,perTestPositiveFactsNoDependency,perTestNegativeFactsNoDependency,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency)) {
            boolean result=buildABoxModel(termsToNodes,nodesForIndividuals,null,null);
            if (m_tableauMonitor!=null)
                m_tableauMonitor.isSatisfiableFinished(reasoningTaskDescription,result);
            return result;
        }
        Boolean resultOnABoxModel=null;
        Map<Term,Node> originalTermsToNodes=null;
        boolean aboxModelUsable=isABoxModelUsable(loadPermanentABox,loadAdditionalABox);
        // the facts of an additional DL-ontology that only extends the model of the ABox are loaded on the
        // model like those of a test; from scratch, they are loaded as before
        Set<Atom> modelPositiveFacts=perTestPositiveFactsNoDependency;
        Set<Atom> modelNegativeFacts=perTestNegativeFactsNoDependency;
        if (aboxModelUsable && loadAdditionalABox && m_additionalExtendsABoxModel && hasAdditionalFacts()) {
            modelPositiveFacts=new HashSet<>(m_additionalDLOntology.getPositiveFacts());
            if (perTestPositiveFactsNoDependency!=null)
                modelPositiveFacts.addAll(perTestPositiveFactsNoDependency);
            modelNegativeFacts=new HashSet<>(m_additionalDLOntology.getNegativeFacts());
            if (perTestNegativeFactsNoDependency!=null)
                modelNegativeFacts.addAll(perTestNegativeFactsNoDependency);
        }
        if (aboxModelUsable && m_testsFromScratch>0 && !VERIFY_ABOX_MODEL) {
            // a test from scratch after a test on the model of the ABox fell back to one; it can take
            // far longer than on the model (an instance test took 70 million iterations from scratch
            // and few on the model), so it is done on the model after as many iterations as it is
            // allowed there
            m_testsFromScratch--;
            originalTermsToNodes=new HashMap<>(termsToNodes);
            Boolean resultFromScratch=isSatisfiableFromScratchWithinLimit(loadPermanentABox,loadAdditionalABox,perTestPositiveFactsNoDependency,perTestNegativeFactsNoDependency,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency,termsToNodes,nodesForIndividuals);
            if (resultFromScratch!=null) {
                if (m_tableauMonitor!=null)
                    m_tableauMonitor.isSatisfiableFinished(reasoningTaskDescription,resultFromScratch.booleanValue());
                return resultFromScratch.booleanValue();
            }
            termsToNodes.clear();
            termsToNodes.putAll(originalTermsToNodes);
            m_aboxModelLevel=-1;
        }
        if (aboxModelUsable && (m_testsFromScratch==0 || originalTermsToNodes!=null)) {
            if (originalTermsToNodes==null)
                originalTermsToNodes=new HashMap<>(termsToNodes);
            resultOnABoxModel=isSatisfiableOnABoxModel(modelPositiveFacts,modelNegativeFacts,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency,termsToNodes,nodesForIndividuals);
        }
        else if (aboxModelUsable)
            m_testsFromScratch--;
        boolean result;
        if (resultOnABoxModel!=null && !VERIFY_ABOX_MODEL)
            result=resultOnABoxModel.booleanValue();
        else {
            if (originalTermsToNodes!=null) {
                // the nodes of the test on the model of the ABox are no longer valid
                termsToNodes.clear();
                termsToNodes.putAll(originalTermsToNodes);
            }
            result=isSatisfiableFromScratch(loadPermanentABox,loadAdditionalABox,perTestPositiveFactsNoDependency,perTestNegativeFactsNoDependency,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency,termsToNodes,nodesForIndividuals);
            // the test built the model of the ABox again, so the next test tries it again
            if (m_aboxModelLevel>=0)
                m_testsFromScratch=0;
            if (resultOnABoxModel!=null && resultOnABoxModel.booleanValue()!=result)
                throw new IllegalStateException("The test "+reasoningTaskDescription+" gave "+resultOnABoxModel+" on the model of the ABox and "+result+" from scratch.");
        }
        if (m_tableauMonitor!=null)
            m_tableauMonitor.isSatisfiableFinished(reasoningTaskDescription,result);
        return result;
    }
    protected boolean isSatisfiableFromScratch(boolean loadPermanentABox,boolean loadAdditionalABox,Set<Atom> perTestPositiveFactsNoDependency,Set<Atom> perTestNegativeFactsNoDependency,Set<Atom> perTestPositiveFactsDummyDependency,Set<Atom> perTestNegativeFactsDummyDependency,Map<Term,Node> termsToNodes,Map<Individual,Node> nodesForIndividuals) {
        Map<Term,Node> originalTermsToNodes=termsToNodes.isEmpty() ? null : new HashMap<>(termsToNodes);
        try {
            return isSatisfiableFromScratchOnce(loadPermanentABox,loadAdditionalABox,perTestPositiveFactsNoDependency,perTestNegativeFactsNoDependency,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency,termsToNodes,nodesForIndividuals);
        }
        catch (LabelLemmas.TestWithoutLemmasException e) {
            // the test backtracked too often with label lemmas: it is done again without them
            termsToNodes.clear();
            if (originalTermsToNodes!=null)
                termsToNodes.putAll(originalTermsToNodes);
            return isSatisfiableFromScratchOnce(loadPermanentABox,loadAdditionalABox,perTestPositiveFactsNoDependency,perTestNegativeFactsNoDependency,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency,termsToNodes,nodesForIndividuals);
        }
    }
    protected boolean isSatisfiableFromScratchOnce(boolean loadPermanentABox,boolean loadAdditionalABox,Set<Atom> perTestPositiveFactsNoDependency,Set<Atom> perTestNegativeFactsNoDependency,Set<Atom> perTestPositiveFactsDummyDependency,Set<Atom> perTestNegativeFactsDummyDependency,Map<Term,Node> termsToNodes,Map<Individual,Node> nodesForIndividuals) {
        if (canKeepModelOfTest(loadPermanentABox,loadAdditionalABox,perTestPositiveFactsNoDependency,perTestNegativeFactsNoDependency,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency,nodesForIndividuals))
            return buildABoxModel(termsToNodes,nodesForIndividuals,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency);
        clear();
        if (loadPermanentABox) {
            for (Atom atom : m_permanentDLOntology.getPositiveFacts())
                loadPositiveFact(termsToNodes,atom,m_dependencySetFactory.emptySet());
            for (Atom atom : m_permanentDLOntology.getNegativeFacts())
                loadNegativeFact(termsToNodes,atom,m_dependencySetFactory.emptySet());
        }
        if (loadAdditionalABox && m_additionalDLOntology!=null) {
            for (Atom atom : m_additionalDLOntology.getPositiveFacts())
                loadPositiveFact(termsToNodes,atom,m_dependencySetFactory.emptySet());
            for (Atom atom : m_additionalDLOntology.getNegativeFacts())
                loadNegativeFact(termsToNodes,atom,m_dependencySetFactory.emptySet());
        }
        if (perTestPositiveFactsNoDependency!=null && !perTestPositiveFactsNoDependency.isEmpty())
            for (Atom atom : perTestPositiveFactsNoDependency)
                loadPositiveFact(termsToNodes,atom,m_dependencySetFactory.emptySet());
        if (perTestNegativeFactsNoDependency!=null && !perTestNegativeFactsNoDependency.isEmpty())
            for (Atom atom : perTestNegativeFactsNoDependency)
                loadNegativeFact(termsToNodes,atom,m_dependencySetFactory.emptySet());
        if ((perTestPositiveFactsDummyDependency!=null && !perTestPositiveFactsDummyDependency.isEmpty()) || (perTestNegativeFactsDummyDependency!=null && !perTestNegativeFactsDummyDependency.isEmpty())) {
            m_branchingPoints[0]=new BranchingPoint(this);
            m_currentBranchingPoint++;
            m_nonbacktrackableBranchingPoint=m_currentBranchingPoint;
            DependencySet dependencySet=m_dependencySetFactory.addBranchingPoint(m_dependencySetFactory.emptySet(),m_currentBranchingPoint);
            if (perTestPositiveFactsDummyDependency!=null && !perTestPositiveFactsDummyDependency.isEmpty())
                for (Atom atom : perTestPositiveFactsDummyDependency)
                    loadPositiveFact(termsToNodes,atom,dependencySet);
            if (perTestNegativeFactsDummyDependency!=null && !perTestNegativeFactsDummyDependency.isEmpty())
                for (Atom atom : perTestNegativeFactsDummyDependency)
                    loadNegativeFact(termsToNodes,atom,dependencySet);
        }
        if (nodesForIndividuals!=null)
            for (Map.Entry<Individual,Node> entry : nodesForIndividuals.entrySet()) {
                if (termsToNodes.get(entry.getKey())==null) {
                    Atom topAssertion=Atom.create(AtomicConcept.THING, entry.getKey());
                    loadPositiveFact(termsToNodes,topAssertion,m_dependencySetFactory.emptySet());
                }
                entry.setValue(termsToNodes.get(entry.getKey()));
            }
        // Ensure that at least one individual exists.
        if (m_firstTableauNode==null)
            createNewNINode(m_dependencySetFactory.emptySet());
        if (m_conceptsToAvoid!=null) {
            m_conceptsToAvoidByNode=new HashMap<>();
            for (Map.Entry<Individual,Set<AtomicConcept>> entry : m_conceptsToAvoid.entrySet()) {
                Node node=termsToNodes.get(entry.getKey());
                if (node!=null)
                    m_conceptsToAvoidByNode.put(node,entry.getValue());
            }
        }
        return runCalculus();
    }
    /**
     * Makes the following tests try the disjuncts that make an individual an instance of one of the
     * given concepts last, until this is called with null.
     *
     * @param conceptsToAvoid the concepts to avoid for each individual, or null
     */
    public void setConceptsToAvoid(Map<Individual,Set<AtomicConcept>> conceptsToAvoid) {
        m_conceptsToAvoid=conceptsToAvoid;
        m_conceptsToAvoidByNode=null;
    }
    /**
     * Orders the disjuncts for a model that avoids the concepts to avoid: the avoided ones last, and first
     * an existential that a neighbour of the node already satisfies, which adds no node. A new node can
     * make the node an instance of the concepts to avoid, and a later clash of such a choice may only be
     * resolved by an avoided disjunct of a newer choice: with linked pizzas, a pizza with anchovies took
     * "has a meat topping" instead of "has a fish topping", got a new topping node, and then had enough
     * toppings to be an InterestingPizza.
     */
    protected int[] moveAvoidedDisjunctsLast(GroundDisjunction groundDisjunction,int[] sortedDisjunctIndexes) {
        int[] result=new int[sortedDisjunctIndexes.length];
        int next=0;
        for (int pass=0;pass<3;pass++)
            for (int disjunctIndex : sortedDisjunctIndexes) {
                DLPredicate dlPredicate=groundDisjunction.getDLPredicate(disjunctIndex);
                Set<AtomicConcept> concepts=dlPredicate instanceof AtomicConcept ? m_conceptsToAvoidByNode.get(groundDisjunction.getArgument(disjunctIndex,0)) : null;
                int disjunctPass;
                if (concepts!=null && concepts.contains(dlPredicate))
                    disjunctPass=2;
                else if (dlPredicate instanceof AtLeastConcept && isSatisfiedByNeighbour((AtLeastConcept)dlPredicate,groundDisjunction.getArgument(disjunctIndex,0)))
                    disjunctPass=0;
                else
                    disjunctPass=1;
                if (disjunctPass==pass)
                    result[next++]=disjunctIndex;
            }
        return result;
    }
    /**
     * @return true if a neighbour of the node that isn't blocked (or is its child) has the concept of the
     *         existential, with one as the number
     */
    protected boolean isSatisfiedByNeighbour(AtLeastConcept atLeastConcept,Node node) {
        if (atLeastConcept.getNumber()!=1)
            return false;
        Role role=atLeastConcept.getOnRole();
        ExtensionTable.Retrieval retrieval;
        int neighbourIndex;
        if (role instanceof AtomicRole) {
            if (m_neighbourRetrieval01Bound==null)
                m_neighbourRetrieval01Bound=m_extensionManager.getTernaryExtensionTable().createRetrieval(new boolean[] { true,true,false },ExtensionTable.View.TOTAL);
            retrieval=m_neighbourRetrieval01Bound;
            retrieval.getBindingsBuffer()[0]=role;
            retrieval.getBindingsBuffer()[1]=node;
            neighbourIndex=2;
        }
        else {
            if (m_neighbourRetrieval02Bound==null)
                m_neighbourRetrieval02Bound=m_extensionManager.getTernaryExtensionTable().createRetrieval(new boolean[] { true,false,true },ExtensionTable.View.TOTAL);
            retrieval=m_neighbourRetrieval02Bound;
            retrieval.getBindingsBuffer()[0]=((InverseRole)role).getInverseOf();
            retrieval.getBindingsBuffer()[2]=node;
            neighbourIndex=1;
        }
        retrieval.open();
        Object[] tupleBuffer=retrieval.getTupleBuffer();
        while (!retrieval.afterLast()) {
            Node neighbour=(Node)tupleBuffer[neighbourIndex];
            if ((!neighbour.isBlocked() || node.isParentOf(neighbour)) && m_extensionManager.containsConceptAssertion(atLeastConcept.getToConcept(),neighbour))
                return true;
            retrieval.next();
        }
        return false;
    }
    /**
     * Makes the following tests stop with an IterationLimitExceededException after the given number
     * of iterations of the calculus; the tableau is then cleared by the next test.
     *
     * @param iterationLimit the number of iterations, or 0 for no limit
     */
    public void setIterationLimit(long iterationLimit) {
        m_iterationLimit=iterationLimit;
    }
    /**
     * @return the number of iterations of the calculus it took to build the model of the ABox, or of
     *         the last test if there is no such model
     */
    public long getIterationsOfABoxModel() {
        return m_aboxModelLevel>=0 ? m_aboxModelIterations : m_iterationsOfLastRun;
    }
    /**
     * @return the number of tuples of the binary extension table that belong to the model of the
     *         ABox, the first ones, if the current model extends that model (a test on it does,
     *         until the next test), otherwise -1
     */
    public int getABoxModelBinaryTuples() {
        return m_aboxModelLevel>=0 ? m_aboxModelBinaryTuples : -1;
    }
    /**
     * @return the number of models of the ABox built so far, which identifies the current one
     */
    public int getABoxModelNumber() {
        return m_aboxModelNumber;
    }
    /** Thrown when a test exceeds the limit set with setIterationLimit. */
    public static class IterationLimitExceededException extends RuntimeException {
        private static final long serialVersionUID=1L;
    }
    /**
     * A test that avoids concepts and has no facts of its own builds a model of the ABox, from
     * scratch, which then replaces the model of the ABox that the following tests start from: it
     * replaced that model before, and the next test had to build it again.
     */
    protected boolean canBuildABoxModelAvoiding(boolean loadPermanentABox,boolean loadAdditionalABox,Set<Atom> perTestPositiveFactsNoDependency,Set<Atom> perTestNegativeFactsNoDependency,Set<Atom> perTestPositiveFactsDummyDependency,Set<Atom> perTestNegativeFactsDummyDependency) {
        return m_conceptsToAvoid!=null && loadPermanentABox && isEmpty(perTestPositiveFactsNoDependency) && isEmpty(perTestNegativeFactsNoDependency) && isEmpty(perTestPositiveFactsDummyDependency) && isEmpty(perTestNegativeFactsDummyDependency)
            && !m_aboxModelInconsistent && !(loadAdditionalABox && hasAdditionalFacts()) && m_permanentDLOntology.hasNominals() && !m_hasDescriptionGraphs;
    }
    protected static boolean isEmpty(Set<Atom> atoms) {
        return atoms==null || atoms.isEmpty();
    }
    protected boolean isABoxModelUsable(boolean loadPermanentABox,boolean loadAdditionalABox) {
        return !(!loadPermanentABox || m_conceptsToAvoid!=null || m_aboxModelInconsistent || (loadAdditionalABox && hasAdditionalFacts() && !m_additionalExtendsABoxModel) || !m_permanentDLOntology.hasNominals() || m_hasDescriptionGraphs);
    }
    /**
     * A test done from scratch cleared the model of the ABox, which the next test on it had to build
     * again: with 20,000 linked pizzas, testing the possible instances of a class together from scratch
     * made the reading-off of property instances build it again, in 7 seconds. The model of a test from
     * scratch is a model of the ABox too, if the facts of the test only hold in it: if they are about
     * individuals of the ABox and depend on a branching point of their own, which tests on the model
     * treat like a choice of it. Such a test now builds the model of the ABox, with its facts.
     *
     * @return true if the model of the test can become the model of the ABox: tests could use the model,
     *         and the test has only facts that depend on a branching point, about individuals of the
     *         ABox, and doesn't load the facts of the additional DL-ontology
     */
    protected boolean canKeepModelOfTest(boolean loadPermanentABox,boolean loadAdditionalABox,Set<Atom> perTestPositiveFactsNoDependency,Set<Atom> perTestNegativeFactsNoDependency,Set<Atom> perTestPositiveFactsDummyDependency,Set<Atom> perTestNegativeFactsDummyDependency,Map<Individual,Node> nodesForIndividuals) {
        if (!isABoxModelUsable(loadPermanentABox,loadAdditionalABox) || (loadAdditionalABox && hasAdditionalFacts()) || !isEmpty(perTestPositiveFactsNoDependency) || !isEmpty(perTestNegativeFactsNoDependency))
            return false;
        Set<Individual> individuals=m_permanentDLOntology.getAllIndividuals();
        if (nodesForIndividuals!=null && !individuals.containsAll(nodesForIndividuals.keySet()))
            return false;
        for (Set<Atom> facts : Arrays.asList(perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency))
            if (facts!=null)
                for (Atom atom : facts)
                    for (int argumentIndex=0;argumentIndex<atom.getArity();argumentIndex++)
                        if (!individuals.contains(atom.getArgument(argumentIndex)))
                            return false;
        return true;
    }
    /**
     * @return the number of iterations a test on the model of the ABox, or a test from scratch
     *         instead of one on it, may take before it is done the other way: four times the
     *         iterations of building the model, plus 10,000
     */
    protected long getABoxModelTestLimit() {
        return 4*m_aboxModelIterations+10000;
    }
    /**
     * @return the result of the test from scratch, or null if it takes more iterations than
     *         getABoxModelTestLimit() (unless a limit was set)
     */
    protected Boolean isSatisfiableFromScratchWithinLimit(boolean loadPermanentABox,boolean loadAdditionalABox,Set<Atom> perTestPositiveFactsNoDependency,Set<Atom> perTestNegativeFactsNoDependency,Set<Atom> perTestPositiveFactsDummyDependency,Set<Atom> perTestNegativeFactsDummyDependency,Map<Term,Node> termsToNodes,Map<Individual,Node> nodesForIndividuals) {
        boolean ownLimit=m_iterationLimit==0;
        if (ownLimit)
            m_iterationLimit=getABoxModelTestLimit();
        try {
            return Boolean.valueOf(isSatisfiableFromScratch(loadPermanentABox,loadAdditionalABox,perTestPositiveFactsNoDependency,perTestNegativeFactsNoDependency,perTestPositiveFactsDummyDependency,perTestNegativeFactsDummyDependency,termsToNodes,nodesForIndividuals));
        }
        catch (IterationLimitExceededException e) {
            if (!ownLimit)
                throw e;
            return null;
        }
        finally {
            if (ownLimit)
                m_iterationLimit=0;
        }
    }
    /**
     * @return the result of the test on the model of the ABox, or null if it has to be done from scratch
     */
    protected Boolean isSatisfiableOnABoxModel(Set<Atom> perTestPositiveFactsNoDependency,Set<Atom> perTestNegativeFactsNoDependency,Set<Atom> perTestPositiveFactsDummyDependency,Set<Atom> perTestNegativeFactsDummyDependency,Map<Term,Node> termsToNodes,Map<Individual,Node> nodesForIndividuals) {
        try {
            if (m_aboxModelLevel<0 && !buildABoxModel(new HashMap<>(),null,null,null))
                return null;
            // undoes the previous test, which is kept until now so that its model can be read
            backtrackTo(m_aboxModelLevel);
            m_isCurrentModelDeterministic=m_aboxModelDeterministic;
            termsToNodes.putAll(m_aboxModelTermsToNodes);
            if (perTestPositiveFactsNoDependency!=null)
                for (Atom atom : perTestPositiveFactsNoDependency)
                    loadFactOnABoxModel(termsToNodes,atom,m_dependencySetFactory.emptySet(),true);
            if (perTestNegativeFactsNoDependency!=null)
                for (Atom atom : perTestNegativeFactsNoDependency)
                    loadFactOnABoxModel(termsToNodes,atom,m_dependencySetFactory.emptySet(),false);
            // as from scratch, these facts depend on the lowest branching point, which can't be backtracked
            DependencySet dummyDependencySet=m_dependencySetFactory.addBranchingPoint(m_dependencySetFactory.emptySet(),0);
            if (perTestPositiveFactsDummyDependency!=null)
                for (Atom atom : perTestPositiveFactsDummyDependency)
                    loadFactOnABoxModel(termsToNodes,atom,dummyDependencySet,true);
            if (perTestNegativeFactsDummyDependency!=null)
                for (Atom atom : perTestNegativeFactsDummyDependency)
                    loadFactOnABoxModel(termsToNodes,atom,dummyDependencySet,false);
            if (nodesForIndividuals!=null)
                for (Map.Entry<Individual,Node> entry : nodesForIndividuals.entrySet()) {
                    if (termsToNodes.get(entry.getKey())==null) {
                        Atom topAssertion=Atom.create(AtomicConcept.THING, entry.getKey());
                        loadPositiveFact(termsToNodes,topAssertion,m_dependencySetFactory.emptySet());
                    }
                    entry.setValue(termsToNodes.get(entry.getKey()));
                }
            // From the model of the ABox, a test can take far longer than from scratch, as its
            // choices can't undo those of the model: unless a limit was set, a test that takes more
            // iterations than getABoxModelTestLimit() is done from scratch, as when its clash
            // depends on the model's choices.
            boolean ownLimit=m_iterationLimit==0;
            if (ownLimit)
                m_iterationLimit=getABoxModelTestLimit();
            boolean result;
            try {
                result=runCalculus();
            }
            catch (IterationLimitExceededException e) {
                if (!ownLimit)
                    throw e;
                m_aboxModelLevel=-1;
                return null;
            }
            finally {
                if (ownLimit)
                    m_iterationLimit=0;
            }
            if (!result && dependsOnABoxModelChoices(m_extensionManager.getClashDependencySet())) {
                m_testsFromScratch=m_nextTestsFromScratch;
                m_nextTestsFromScratch=Math.min(2*m_nextTestsFromScratch,1024);
                return null;
            }
            m_nextTestsFromScratch=1;
            return Boolean.valueOf(result);
        }
        catch (RuntimeException|Error e) {
            m_aboxModelLevel=-1;
            throw e;
        }
    }
    /**
     * Loads a fact of a test on the model of the ABox, in which the node of an individual may have
     * been merged into another one: the fact then also depends on the merge, as it would if it had
     * been loaded before the merge.
     */
    protected void loadFactOnABoxModel(Map<Term,Node> termsToNodes,Atom atom,DependencySet dependencySet,boolean positive) {
        DependencySet factDependencySet=dependencySet;
        for (int argumentIndex=0;argumentIndex<atom.getArity();argumentIndex++) {
            Term term=atom.getArgument(argumentIndex);
            getNodeForTerm(termsToNodes,term,dependencySet);
            factDependencySet=termsToNodes.get(term).addCanonicalNodeDependencySet(factDependencySet);
        }
        if (positive)
            loadPositiveFact(termsToNodes,atom,factDependencySet);
        else
            loadNegativeFact(termsToNodes,atom,factDependencySet);
    }
    /**
     * Builds a model of the ABox, avoiding the concepts to avoid if there are any, and puts a
     * branching point above it, from which tests start.
     *
     * @param termsToNodes receives the nodes of the terms
     * @param nodesForIndividuals individuals that get a node if they have none, and receive it; or null
     * @param positiveTestFacts facts of a test whose model becomes the model of the ABox (see
     *        canKeepModelOfTest), or null
     * @param negativeTestFacts negative facts of such a test, or null
     * @return false if the ABox, with the facts of the test, is inconsistent
     */
    protected boolean buildABoxModel(Map<Term,Node> termsToNodes,Map<Individual,Node> nodesForIndividuals,Set<Atom> positiveTestFacts,Set<Atom> negativeTestFacts) {
        clear();
        for (Atom atom : m_permanentDLOntology.getPositiveFacts())
            loadPositiveFact(termsToNodes,atom,m_dependencySetFactory.emptySet());
        for (Atom atom : m_permanentDLOntology.getNegativeFacts())
            loadNegativeFact(termsToNodes,atom,m_dependencySetFactory.emptySet());
        if (nodesForIndividuals!=null)
            for (Individual individual : nodesForIndividuals.keySet())
                if (termsToNodes.get(individual)==null)
                    loadPositiveFact(termsToNodes,Atom.create(AtomicConcept.THING,individual),m_dependencySetFactory.emptySet());
        // the branching point for the facts of tests that depend on one
        m_branchingPoints[0]=new BranchingPoint(this);
        m_currentBranchingPoint++;
        m_nonbacktrackableBranchingPoint=m_currentBranchingPoint;
        // the facts of a test depend on a branching point of their own, like a choice of the model: a
        // later test whose clash depends on them is done from scratch; while the model is built, it
        // can't be backtracked, as the facts of a test from scratch can't
        boolean hasTestFacts=!isEmpty(positiveTestFacts) || !isEmpty(negativeTestFacts);
        if (hasTestFacts) {
            for (Set<Atom> facts : Arrays.asList(positiveTestFacts,negativeTestFacts))
                if (facts!=null)
                    for (Atom atom : facts)
                        for (int argumentIndex=0;argumentIndex<atom.getArity();argumentIndex++)
                            if (termsToNodes.get(atom.getArgument(argumentIndex))==null)
                                loadPositiveFact(termsToNodes,Atom.create(AtomicConcept.THING,atom.getArgument(argumentIndex)),m_dependencySetFactory.emptySet());
            pushBranchingPoint(new BranchingPoint(this));
            m_nonbacktrackableBranchingPoint=m_currentBranchingPoint;
            DependencySet dependencySet=m_dependencySetFactory.addBranchingPoint(m_dependencySetFactory.emptySet(),m_currentBranchingPoint);
            if (positiveTestFacts!=null)
                for (Atom atom : positiveTestFacts)
                    loadPositiveFact(termsToNodes,atom,dependencySet);
            if (negativeTestFacts!=null)
                for (Atom atom : negativeTestFacts)
                    loadNegativeFact(termsToNodes,atom,dependencySet);
        }
        if (m_firstTableauNode==null)
            createNewNINode(m_dependencySetFactory.emptySet());
        if (m_conceptsToAvoid!=null) {
            m_conceptsToAvoidByNode=new HashMap<>();
            for (Map.Entry<Individual,Set<AtomicConcept>> entry : m_conceptsToAvoid.entrySet()) {
                Node node=termsToNodes.get(entry.getKey());
                if (node!=null)
                    m_conceptsToAvoidByNode.put(node,entry.getValue());
            }
        }
        if (nodesForIndividuals!=null)
            for (Map.Entry<Individual,Node> entry : nodesForIndividuals.entrySet())
                entry.setValue(termsToNodes.get(entry.getKey()));
        if (!runCalculus()) {
            if (!hasTestFacts)
                m_aboxModelInconsistent=true;
            return false;
        }
        m_aboxModelDeterministic=m_isCurrentModelDeterministic && !hasTestFacts;
        m_aboxModelIterations=m_iterationsOfLastRun;
        pushBranchingPoint(new BranchingPoint(this));
        m_aboxModelLevel=m_currentBranchingPoint;
        m_nonbacktrackableBranchingPoint=m_aboxModelLevel;
        m_aboxModelTermsToNodes=new HashMap<>(termsToNodes);
        m_aboxModelBinaryTuples=m_extensionManager.getBinaryExtensionTable().getNumberOfTuples();
        m_aboxModelCompleteNodes=new HashSet<>();
        for (Node node=m_firstTableauNode;node!=null;node=node.getNextTableauNode())
            if (node.getNodeType()!=NodeType.NAMED_NODE && node.isActive() && !node.isBlocked())
                m_aboxModelCompleteNodes.add(node);
        m_aboxModelNumber++;
        return true;
    }
    /**
     * @param node a node of the model of the ABox other than that of an individual
     * @return true if it was active and not blocked in the model of the ABox: its label there is that of
     *         a model of the ontology, whatever the tests do to it later
     */
    public boolean isCompleteInABoxModel(Node node) {
        return m_aboxModelCompleteNodes.contains(node);
    }
    /**
     * @return true if the dependency set contains a choice of the model of the ABox
     */
    protected boolean dependsOnABoxModelChoices(DependencySet dependencySet) {
        for (PermanentDependencySet set=(PermanentDependencySet)dependencySet;set.m_branchingPoint!=-1;set=set.m_rest)
            if (set.m_branchingPoint>0 && set.m_branchingPoint<m_aboxModelLevel)
                return true;
        return false;
    }
    protected void loadPositiveFact(Map<Term,Node> termsToNodes,Atom atom,DependencySet dependencySet) {
        DLPredicate dlPredicate=atom.getDLPredicate();
        if (dlPredicate instanceof LiteralConcept)
            m_extensionManager.addConceptAssertion((LiteralConcept)dlPredicate,getNodeForTerm(termsToNodes,atom.getArgument(0),dependencySet),dependencySet,true);
        else if (dlPredicate instanceof AtomicRole || Equality.INSTANCE.equals(dlPredicate) || Inequality.INSTANCE.equals(dlPredicate))
            m_extensionManager.addAssertion(dlPredicate,getNodeForTerm(termsToNodes,atom.getArgument(0),dependencySet),getNodeForTerm(termsToNodes,atom.getArgument(1),dependencySet),dependencySet,true);
        else if (dlPredicate instanceof DescriptionGraph) {
            DescriptionGraph descriptionGraph=(DescriptionGraph)dlPredicate;
            Object[] tuple=new Object[descriptionGraph.getArity()+1];
            tuple[0]=descriptionGraph;
            for (int argumentIndex=0;argumentIndex<descriptionGraph.getArity();argumentIndex++)
                tuple[argumentIndex+1]=getNodeForTerm(termsToNodes,atom.getArgument(argumentIndex),dependencySet);
            m_extensionManager.addTuple(tuple,dependencySet,true);
        }
        else
            throw new IllegalArgumentException("Unsupported type of positive ground atom.");
    }
    protected void loadNegativeFact(Map<Term,Node> termsToNodes,Atom atom,DependencySet dependencySet) {
        DLPredicate dlPredicate=atom.getDLPredicate();
        if (dlPredicate instanceof LiteralConcept)
            m_extensionManager.addConceptAssertion(((LiteralConcept)dlPredicate).getNegation(),getNodeForTerm(termsToNodes,atom.getArgument(0),dependencySet),dependencySet,true);
        else if (dlPredicate instanceof AtomicRole) {
            Object[] ternaryTuple=m_extensionManager.m_ternaryAuxiliaryTupleAdd;
            ternaryTuple[0]=NegatedAtomicRole.create((AtomicRole)dlPredicate);
            ternaryTuple[1]=getNodeForTerm(termsToNodes,atom.getArgument(0),dependencySet);
            ternaryTuple[2]=getNodeForTerm(termsToNodes,atom.getArgument(1),dependencySet);
            m_extensionManager.addTuple(ternaryTuple,dependencySet,true);
        }
        else if (Equality.INSTANCE.equals(dlPredicate))
            m_extensionManager.addAssertion(Inequality.INSTANCE,getNodeForTerm(termsToNodes,atom.getArgument(0),dependencySet),getNodeForTerm(termsToNodes,atom.getArgument(1),dependencySet),dependencySet,true);
        else if (Inequality.INSTANCE.equals(dlPredicate))
            m_extensionManager.addAssertion(Equality.INSTANCE,getNodeForTerm(termsToNodes,atom.getArgument(0),dependencySet),getNodeForTerm(termsToNodes,atom.getArgument(1),dependencySet),dependencySet,true);
        else
            throw new IllegalArgumentException("Unsupported type of negative ground atom.");
    }
    protected Node getNodeForTerm(Map<Term,Node> termsToNodes,Term term,DependencySet dependencySet) {
        Node node=termsToNodes.get(term);
        if (node==null) {
            if (term instanceof Individual) {
                Individual individual=(Individual)term;
                if (individual.isAnonymous())
                    node=createNewNINode(dependencySet);
                else
                    node=createNewNamedNode(dependencySet);
            }
            else {
                Constant constant=(Constant)term;
                node=createNewRootConstantNode(dependencySet);
                // Anonymous constant values are not assigned a particular value.
                // See the hack in OWLClausification for an explanation.
                if (!constant.isAnonymous())
                    m_extensionManager.addAssertion(ConstantEnumeration.create(new Constant[] { constant }),node,dependencySet,true);
            }
            termsToNodes.put(term,node);
        }
        return node.getCanonicalNode();
    }
    protected boolean runCalculus() {
        m_interruptFlag.startTask();
        try {
            boolean existentialsAreExact=m_existentialExpansionStrategy.isExact();
            if (m_tableauMonitor!=null)
                m_tableauMonitor.saturateStarted();
            boolean hasMoreWork=true;
            m_iterationsOfLastRun=0;
            while (hasMoreWork) {
                if (m_iterationLimit>0 && m_iterationsOfLastRun>=m_iterationLimit)
                    throw new IterationLimitExceededException();
                m_iterationsOfLastRun++;
                if (m_tableauMonitor!=null)
                    m_tableauMonitor.iterationStarted();
                hasMoreWork=doIteration();
                if (m_tableauMonitor!=null)
                    m_tableauMonitor.iterationFinished();
                if (!existentialsAreExact && !hasMoreWork && !m_extensionManager.containsClash()) {
                    // no more work to do, but since we use a blocking strategy that does not necessarily
                    // establish only valid blocks (existentialsAreExact == false), we tell the blocking
                    // strategy to go through the nodes and check whether all blocks are valid and if not,
                    // continue with the expansion
                    if (m_tableauMonitor!=null)
                        m_tableauMonitor.iterationStarted();
                    hasMoreWork=m_existentialExpansionStrategy.expandExistentials(true); // returns true if some blocks were invalid
                    if (m_tableauMonitor!=null)
                        m_tableauMonitor.iterationFinished();
                }
            }
            if (m_tableauMonitor!=null)
                m_tableauMonitor.saturateFinished(!m_extensionManager.containsClash());
            if (!m_extensionManager.containsClash()) {
                m_existentialExpansionStrategy.modelFound();
                return true;
            }
            else
                return false;
        }
        finally {
            m_interruptFlag.endTask();
        }
    }
    protected boolean doIteration() {
        if (!m_extensionManager.containsClash()) {
            m_nominalIntroductionManager.processAnnotatedEqualities();
            boolean hasChange=false;
            while (m_extensionManager.propagateDeltaNew() && !m_extensionManager.containsClash()) {
                if (m_hasDescriptionGraphs && !m_extensionManager.containsClash())
                    m_descriptionGraphManager.checkGraphConstraints();
                if (!m_extensionManager.containsClash())
                    m_permanentHyperresolutionManager.applyDLClauses();
                if (m_additionalHyperresolutionManager!=null && !m_extensionManager.containsClash())
                    m_additionalHyperresolutionManager.applyDLClauses();
                if (m_checkUnknownDatatypeRestrictions && !m_extensionManager.containsClash())
                    m_datatypeManager.applyUnknownDatatypeRestrictionSemantics();
                if (m_checkDatatypes && !m_extensionManager.containsClash())
                    m_datatypeManager.checkDatatypeConstraints();
                if (!m_extensionManager.containsClash())
                    m_nominalIntroductionManager.processAnnotatedEqualities();
                hasChange=true;
            }
            if (hasChange)
                return true;
        }
        if (!m_extensionManager.containsClash())
            if (m_existentialExpansionStrategy.expandExistentials(false))
                return true;
        if (!m_extensionManager.containsClash()) {
            GroundDisjunction groundDisjunction;
            while ((groundDisjunction=nextUnprocessedGroundDisjunction())!=null) {
                if (m_tableauMonitor!=null)
                    m_tableauMonitor.processGroundDisjunctionStarted(groundDisjunction);
                if (!groundDisjunction.isPruned() && !groundDisjunction.isSatisfied(this)) {
                    int[] sortedDisjunctIndexes=groundDisjunction.getGroundDisjunctionHeader().getSortedDisjunctIndexes();
                    if (m_conceptsToAvoidByNode!=null)
                        sortedDisjunctIndexes=moveAvoidedDisjunctsLast(groundDisjunction,sortedDisjunctIndexes);
                    DependencySet dependencySet=groundDisjunction.getDependencySet();
                    if (groundDisjunction.getNumberOfDisjuncts()>1) {
                        BranchingPoint branchingPoint=new DisjunctionBranchingPoint(this,groundDisjunction,sortedDisjunctIndexes);
                        pushBranchingPoint(branchingPoint);
                        dependencySet=m_dependencySetFactory.addBranchingPoint(dependencySet,branchingPoint.getLevel());
                    }
                    if (m_tableauMonitor!=null)
                        m_tableauMonitor.disjunctProcessingStarted(groundDisjunction,sortedDisjunctIndexes[0]);
                    groundDisjunction.addDisjunctToTableau(this,sortedDisjunctIndexes[0],dependencySet);
                    if (m_tableauMonitor!=null) {
                        m_tableauMonitor.disjunctProcessingFinished(groundDisjunction,sortedDisjunctIndexes[0]);
                        m_tableauMonitor.processGroundDisjunctionFinished(groundDisjunction);
                    }
                    return true;
                }
                else {
                    if (m_tableauMonitor!=null)
                        m_tableauMonitor.groundDisjunctionSatisfied(groundDisjunction);
                }
                m_interruptFlag.checkInterrupt();
            }
        }
        if (m_extensionManager.containsClash()) {
            DependencySet clashDependencySet=m_extensionManager.getClashDependencySet();
            int newCurrentBranchingPoint=clashDependencySet.getMaximumBranchingPoint();
            if (newCurrentBranchingPoint<=m_nonbacktrackableBranchingPoint)
                return false;
            backtrackTo(newCurrentBranchingPoint);
            BranchingPoint branchingPoint=getCurrentBranchingPoint();
            if (m_tableauMonitor!=null)
                m_tableauMonitor.startNextBranchingPointStarted(branchingPoint);
            branchingPoint.startNextChoice(this,clashDependencySet);
            if (m_tableauMonitor!=null)
                m_tableauMonitor.startNextBranchingPointFinished(branchingPoint);
            m_dependencySetFactory.removeUnusedSets();
            return true;
        }
        return false;
    }
    /**
     * @return true if current model deterministic
     */
    public boolean isCurrentModelDeterministic() {
        return m_isCurrentModelDeterministic;
    }
    /**
     * @return current branching point level
     */
    public int getCurrentBranchingPointLevel() {
        return m_currentBranchingPoint;
    }
    /**
     * @return current branching point
     */
    public BranchingPoint getCurrentBranchingPoint() {
        return m_branchingPoints[m_currentBranchingPoint];
    }
    /**
     * @param groundDisjunction groundDisjunction
     */
    public void addGroundDisjunction(GroundDisjunction groundDisjunction) {
        groundDisjunction.m_nextGroundDisjunction=m_firstGroundDisjunction;
        groundDisjunction.m_previousGroundDisjunction=null;
        if (m_firstGroundDisjunction!=null)
            m_firstGroundDisjunction.m_previousGroundDisjunction=groundDisjunction;
        m_firstGroundDisjunction=groundDisjunction;
        if (m_firstUnprocessedGroundDisjunction==null)
            m_firstUnprocessedGroundDisjunction=groundDisjunction;
        if (groundDisjunction.m_overRootNodes) {
            groundDisjunction.m_nextUnprocessedRootGroundDisjunction=m_firstUnprocessedRootGroundDisjunction;
            m_firstUnprocessedRootGroundDisjunction=groundDisjunction;
        }
        if (m_tableauMonitor!=null)
            m_tableauMonitor.groundDisjunctionDerived(groundDisjunction);
    }
    /**
     * @return first unprocessed ground disjunction
     */
    public GroundDisjunction getFirstUnprocessedGroundDisjunction() {
        return m_firstUnprocessedGroundDisjunction;
    }
    /**
     * @return the newest unprocessed ground disjunction over root nodes only
     */
    public GroundDisjunction getFirstUnprocessedRootGroundDisjunction() {
        return m_firstUnprocessedRootGroundDisjunction;
    }
    /**
     * Removes the next ground disjunction to process from the unprocessed ones and returns it. The ground
     * disjunctions with a tree node come first, in the order they were derived, as all of them did before:
     * taking the newest first would process those of the descendants of a node before those of its
     * ancestors, whose labels would stay incomplete, so that pairwise blocking wouldn't apply and the tree
     * could grow very large. The ground disjunctions over root nodes only come next, the newest first: a
     * choice for an individual is then followed by the choices it leads to, so that a clash caused by it is
     * found before the choices for other individuals are made, which backjumping to it would undo. Taken
     * oldest first, the choices for all individuals were made before any of the choices they led to, and
     * the number of branching points could grow quadratically with the number of individuals. This holds
     * only with many individuals (at least ROOT_NEWEST_FIRST_INDIVIDUALS); with few of them, all ground
     * disjunctions are taken in the order they were derived, as in HermiT 1.4.5.519: with few individuals and
     * many nodes made by existentials or the nominal introduction rule, the choices for those nodes came
     * before the choices for the individuals that ended the search, and four of 3,000 random ontologies that
     * HermiT 1.4.5.519 checks within seconds didn't finish. No order of the ground disjunctions was found that
     * suits both: with the ground disjunctions over root nodes taken first, 800 linked pizzas took 30 instead
     * of 0.4 seconds.
     *
     * @return the ground disjunction to process next, or null if there is none
     */
    protected GroundDisjunction nextUnprocessedGroundDisjunction() {
        GroundDisjunction groundDisjunction=m_firstUnprocessedGroundDisjunction;
        while (groundDisjunction!=null && groundDisjunction.m_overRootNodes)
            groundDisjunction=groundDisjunction.m_previousGroundDisjunction;
        if (groundDisjunction!=null) {
            m_firstUnprocessedGroundDisjunction=groundDisjunction.m_previousGroundDisjunction;
            return groundDisjunction;
        }
        m_firstUnprocessedGroundDisjunction=null;
        groundDisjunction=m_firstUnprocessedRootGroundDisjunction;
        if (groundDisjunction!=null)
            m_firstUnprocessedRootGroundDisjunction=groundDisjunction.m_nextUnprocessedRootGroundDisjunction;
        return groundDisjunction;
    }
    /**
     * Add a branching point in case we need to backtrack to this state.
     *
     * @param branchingPoint branchingPoint
     */
    public void pushBranchingPoint(BranchingPoint branchingPoint) {
        assert m_currentBranchingPoint+1==branchingPoint.m_level;
        if (m_tableauMonitor!=null)
            m_tableauMonitor.pushBranchingPointStarted(branchingPoint);
        m_currentBranchingPoint++;
        if (m_currentBranchingPoint>=m_branchingPoints.length) {
            BranchingPoint[] newBranchingPoints=new BranchingPoint[m_currentBranchingPoint*3/2];
            System.arraycopy(m_branchingPoints,0,newBranchingPoints,0,m_branchingPoints.length);
            m_branchingPoints=newBranchingPoints;
        }
        m_branchingPoints[m_currentBranchingPoint]=branchingPoint;
        m_extensionManager.branchingPointPushed();
        m_existentialExpasionManager.branchingPointPushed();
        m_existentialExpansionStrategy.branchingPointPushed();
        m_nominalIntroductionManager.branchingPointPushed();
        m_isCurrentModelDeterministic=false;
        if (m_tableauMonitor!=null)
            m_tableauMonitor.pushBranchingPointFinished(branchingPoint);
    }
    /**
     * Backtrack to a certain branching point in the list of branching points that have been set during the run.
     *
     * @param newCurrentBrancingPoint newCurrentBrancingPoint
     */
    protected void backtrackTo(int newCurrentBrancingPoint) {
        BranchingPoint branchingPoint=m_branchingPoints[newCurrentBrancingPoint];
        if (m_tableauMonitor!=null)
            m_tableauMonitor.backtrackToStarted(branchingPoint);
        // backtrack the list of branching points
        for (int index=newCurrentBrancingPoint+1;index<=m_currentBranchingPoint;index++)
            m_branchingPoints[index]=null;
        m_currentBranchingPoint=newCurrentBrancingPoint;
        // backtrack processed ground disjunctions
        m_firstUnprocessedGroundDisjunction=branchingPoint.m_firstUnprocessedGroundDisjunction;
        m_firstUnprocessedRootGroundDisjunction=branchingPoint.m_firstUnprocessedRootGroundDisjunction;
        // backtrack added ground disjunctions
        GroundDisjunction firstGroundDisjunctionShouldBe=branchingPoint.m_firstGroundDisjunction;
        while (m_firstGroundDisjunction!=firstGroundDisjunctionShouldBe) {
            m_firstGroundDisjunction.destroy(this);
            m_firstGroundDisjunction=m_firstGroundDisjunction.m_nextGroundDisjunction;
        }
        if (m_firstGroundDisjunction!=null)
            m_firstGroundDisjunction.m_previousGroundDisjunction=null;
        // backtrack existentials
        m_existentialExpansionStrategy.backtrack();
        m_existentialExpasionManager.backtrack();
        // backtrack nominal introduction
        m_nominalIntroductionManager.backtrack();
        // backtrack extensions
        m_extensionManager.backtrack();
        // backtrack node merges/prunes
        Node lastMergedOrPrunedNodeShouldBe=branchingPoint.m_lastMergedOrPrunedNode;
        while (m_lastMergedOrPrunedNode!=lastMergedOrPrunedNodeShouldBe)
            backtrackLastMergedOrPrunedNode();
        // backtrack node change list
        Node lastTableauNodeShouldBe=branchingPoint.m_lastTableauNode;
        while (lastTableauNodeShouldBe!=m_lastTableauNode)
            destroyLastTableauNode();
        // finish
        m_extensionManager.clearClash();
        if (m_tableauMonitor!=null)
            m_tableauMonitor.backtrackToFinished(branchingPoint);
    }
    /**
     * Create a new node that represents an individual named in the input ontology (thus, keys have to be applied to it)
     *
     * @param dependencySet
     *            the dependency set for the node
     * @return the created node
     */
    public Node createNewNamedNode(DependencySet dependencySet) {
        return createNewNodeRaw(dependencySet,null,NodeType.NAMED_NODE,0);
    }
    /**
     * Create a new node that represents a nominal, but one that is not named in the input ontology (thus, keys are not applicable)
     *
     * @param dependencySet
     *            the dependency set for the node
     * @return the created node
     */
    public Node createNewNINode(DependencySet dependencySet) {
        return createNewNodeRaw(dependencySet,null,NodeType.NI_NODE,0);
    }
    /**
     * Create a new tree node.
     *
     * @param dependencySet
     *            the dependency set for the node
     * @param parent
     *            the parent of the node that is to be created
     * @return the created node
     */
    public Node createNewTreeNode(DependencySet dependencySet,Node parent) {
        Node node=createNewNodeRaw(dependencySet,parent,NodeType.TREE_NODE,parent.getTreeDepth()+1);
        if (m_largeModelLimit>0 && ++m_treeNodesCreatedInTest%LARGE_MODEL_CHECK_INTERVAL==0)
            checkLargeModel();
        return node;
    }
    /**
     * @param largeModelLimit the number of indirectly blocked tree nodes from which a test throws a
     *            LargeModelException, or 0 for no limit
     */
    public void setLargeModelLimit(int largeModelLimit) {
        m_largeModelLimit=largeModelLimit;
    }
    protected void checkLargeModel() {
        int indirectlyBlocked=0;
        for (Node node=m_firstTableauNode;node!=null;node=node.getNextTableauNode())
            if (node.isActive() && node.getNodeType()==NodeType.TREE_NODE && node.isBlocked() && !node.isDirectlyBlocked())
                indirectlyBlocked++;
        if (indirectlyBlocked>=m_largeModelLimit)
            throw new LargeModelException("The model of a test has "+indirectlyBlocked+" indirectly blocked tree nodes.");
    }
    /**
     * Create a new concrete node for datatypes.
     *
     * @param dependencySet
     *            the dependency set for the node
     * @param parent
     *            the parent of the node that is to be created
     * @return the created node
     */
    public Node createNewConcreteNode(DependencySet dependencySet,Node parent) {
        return createNewNodeRaw(dependencySet,parent,NodeType.CONCRETE_NODE,parent.getTreeDepth()+1);
    }
    /**
     * Create a new root constant node for datatypes.
     *
     * @param dependencySet
     *            the dependency set for the node
     * @return the created node
     */
    public Node createNewRootConstantNode(DependencySet dependencySet) {
        return createNewNodeRaw(dependencySet,null,NodeType.ROOT_CONSTANT_NODE,0);
    }
    /**
     * Create a new node graph node for description graphs
     *
     * @param parent
     *            the parent of the node that is to be created (may be null)
     * @param dependencySet
     *            the dependency set for the node
     * @return the created node
     */
    public Node createNewGraphNode(Node parent,DependencySet dependencySet) {
        return createNewNodeRaw(dependencySet,parent,NodeType.GRAPH_NODE,parent==null ? 0 : parent.getTreeDepth());
    }
    protected Node createNewNodeRaw(DependencySet dependencySet,Node parent,NodeType nodeType,int treeDepth) {
        Node node;
        if (m_firstFreeNode==null) {
            m_allocatedNodes++;
            node=new Node(this);
        }
        else {
            node=m_firstFreeNode;
            m_firstFreeNode=m_firstFreeNode.m_nextTableauNode;
        }
        assert node.m_nodeID==-1;
        assert node.m_nodeState==null;
        node.initialize(++m_numberOfNodesInTableau,parent,nodeType,treeDepth);
        m_existentialExpansionStrategy.nodeInitialized(node);
        node.m_previousTableauNode=m_lastTableauNode;
        if (m_lastTableauNode==null)
            m_firstTableauNode=node;
        else
            m_lastTableauNode.m_nextTableauNode=node;
        m_lastTableauNode=node;
        m_existentialExpansionStrategy.nodeStatusChanged(node);
        m_numberOfNodeCreations++;
        if (m_tableauMonitor!=null)
            m_tableauMonitor.nodeCreated(node);
        if (nodeType.m_isAbstract) {
            m_extensionManager.addConceptAssertion(AtomicConcept.THING,node,dependencySet,true);
            if (nodeType==NodeType.NAMED_NODE && m_needsNamedExtension)
                m_extensionManager.addConceptAssertion(AtomicConcept.INTERNAL_NAMED,node,dependencySet,true);
        }
        else
            m_extensionManager.addDataRangeAssertion(InternalDatatype.RDFS_LITERAL,node,dependencySet,true);
        return node;
    }
    /**
     * Merges node into mergeInto. We assume that concepts and roles have already been copied from node to mergeInto. After the merge node has state NodeState.MERGED.
     *
     * @param node
     *            the node that is to be merged
     * @param mergeInto
     *            the node we merge into
     * @param dependencySet dependency set
     */
    public void mergeNode(Node node,Node mergeInto,DependencySet dependencySet) {
        assert node.m_nodeState==Node.NodeState.ACTIVE;
        assert node.m_mergedInto==null;
        assert node.m_mergedIntoDependencySet==null;
        assert node.m_previousMergedOrPrunedNode==null;
        node.m_mergedInto=mergeInto;
        node.m_mergedIntoDependencySet=m_dependencySetFactory.getPermanent(dependencySet);
        m_dependencySetFactory.addUsage(node.m_mergedIntoDependencySet);
        node.m_nodeState=NodeState.MERGED;
        node.m_previousMergedOrPrunedNode=m_lastMergedOrPrunedNode;
        m_lastMergedOrPrunedNode=node;
        m_numberOfMergedOrPrunedNodes++;
        m_existentialExpansionStrategy.nodeStatusChanged(node);
        m_existentialExpansionStrategy.nodesMerged(node,mergeInto);
    }
    /**
     * @param node node
     */
    public void pruneNode(Node node) {
        assert node.m_nodeState==Node.NodeState.ACTIVE;
        assert node.m_mergedInto==null;
        assert node.m_mergedIntoDependencySet==null;
        assert node.m_previousMergedOrPrunedNode==null;
        node.m_nodeState=NodeState.PRUNED;
        node.m_previousMergedOrPrunedNode=m_lastMergedOrPrunedNode;
        m_lastMergedOrPrunedNode=node;
        m_numberOfMergedOrPrunedNodes++;
        m_existentialExpansionStrategy.nodeStatusChanged(node);
    }
    protected void backtrackLastMergedOrPrunedNode() {
        Node node=m_lastMergedOrPrunedNode;
        assert (node.m_nodeState==Node.NodeState.MERGED && node.m_mergedInto!=null) || (node.m_nodeState==Node.NodeState.PRUNED && node.m_mergedInto==null);
        Node savedMergedInfo=null;
        if (node.m_nodeState==Node.NodeState.MERGED) {
            m_dependencySetFactory.removeUsage(node.m_mergedIntoDependencySet);
            savedMergedInfo=node.m_mergedInto;
            node.m_mergedInto=null;
            node.m_mergedIntoDependencySet=null;
        }
        node.m_nodeState=Node.NodeState.ACTIVE;
        m_lastMergedOrPrunedNode=node.m_previousMergedOrPrunedNode;
        node.m_previousMergedOrPrunedNode=null;
        m_numberOfMergedOrPrunedNodes--;
        m_existentialExpansionStrategy.nodeStatusChanged(node);
        if (savedMergedInfo!=null)
            m_existentialExpansionStrategy.nodesUnmerged(node,savedMergedInfo);
    }
    protected void destroyLastTableauNode() {
        Node node=m_lastTableauNode;
        assert node.m_nodeState==Node.NodeState.ACTIVE;
        assert node.m_mergedInto==null;
        assert node.m_mergedIntoDependencySet==null;
        assert node.m_previousMergedOrPrunedNode==null;
        m_existentialExpansionStrategy.nodeDestroyed(node);
        if (node.m_previousTableauNode==null)
            m_firstTableauNode=null;
        else
            node.m_previousTableauNode.m_nextTableauNode=null;
        m_lastTableauNode=node.m_previousTableauNode;
        node.destroy();
        node.m_nextTableauNode=m_firstFreeNode;
        m_firstFreeNode=node;
        m_numberOfNodesInTableau--;
        if (m_tableauMonitor!=null)
            m_tableauMonitor.nodeDestroyed(node);
    }
    /**
     * @return number of node creations
     */
    public int getNumberOfNodeCreations() {
        return m_numberOfNodeCreations;
    }
    /**
     * @return first tableau node
     */
    public Node getFirstTableauNode() {
        return m_firstTableauNode;
    }
    /**
     * @return last tableau node
     */
    public Node getLastTableauNode() {
        return m_lastTableauNode;
    }
    /**
     * @return number of allocated nodes
     */
    public int getNumberOfAllocatedNodes() {
        return m_allocatedNodes;
    }
    /**
     * @return number of nodes in tableau
     */
    public int getNumberOfNodesInTableau() {
        return m_numberOfNodesInTableau;
    }
    /**
     * @return number of merged or pruned nodes
     */
    public int getNumberOfMergedOrPrunedNodes() {
        return m_numberOfMergedOrPrunedNodes;
    }
    /**
     * @param nodeID nodeID
     * @return node
     */
    public Node getNode(int nodeID) {
        Node node=m_firstTableauNode;
        while (node!=null) {
            if (node.getNodeID()==nodeID)
                return node;
            node=node.getNextTableauNode();
        }
        return null;
    }
    protected List<ExistentialConcept> getExistentialConceptsBuffer() {
        if (m_existentialConceptsBuffers.isEmpty())
            return new ArrayList<>();
        else
            return m_existentialConceptsBuffers.remove(m_existentialConceptsBuffers.size()-1);
    }
    /**
     * @param buffer buffer
     */
    public void putExistentialConceptsBuffer(List<ExistentialConcept> buffer) {
        assert buffer.isEmpty();
        m_existentialConceptsBuffers.add(buffer);
    }
    /**
     * Check tableau list.
     */
    public void checkTableauList() {
        Node node=m_firstTableauNode;
        int numberOfNodesInTableau=0;
        while (node!=null) {
            if (node.m_previousTableauNode==null) {
                if (m_firstTableauNode!=node)
                    throw new IllegalStateException("First tableau node is pointing wrongly.");
            }
            else {
                if (node.m_previousTableauNode.m_nextTableauNode!=node)
                    throw new IllegalStateException("Previous tableau node is pointing wrongly.");
            }
            if (node.m_nextTableauNode==null) {
                if (m_lastTableauNode!=node)
                    throw new IllegalStateException("Last tableau node is pointing wrongly.");
            }
            else {
                if (node.m_nextTableauNode.m_previousTableauNode!=node)
                    throw new IllegalStateException("Next tableau node is pointing wrongly.");
            }
            numberOfNodesInTableau++;
            node=node.m_nextTableauNode;
        }
        if (numberOfNodesInTableau!=m_numberOfNodesInTableau)
            throw new IllegalStateException("Invalid number of nodes in the tableau.");
    }
}
