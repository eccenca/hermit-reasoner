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
package org.semanticweb.HermiT.existentials;

import java.io.Serializable;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.Iterator;
import java.util.List;
import java.util.TreeSet;

import org.semanticweb.HermiT.blocking.BlockingStrategy;
import org.semanticweb.HermiT.model.AtLeast;
import org.semanticweb.HermiT.model.AtLeastConcept;
import org.semanticweb.HermiT.model.AtLeastDataRange;
import org.semanticweb.HermiT.model.AtomicRole;
import org.semanticweb.HermiT.model.Concept;
import org.semanticweb.HermiT.model.DLClause;
import org.semanticweb.HermiT.model.DLOntology;
import org.semanticweb.HermiT.model.DataRange;
import org.semanticweb.HermiT.model.ExistentialConcept;
import org.semanticweb.HermiT.model.ExistsDescriptionGraph;
import org.semanticweb.HermiT.model.Inequality;
import org.semanticweb.HermiT.model.InverseRole;
import org.semanticweb.HermiT.model.LiteralConcept;
import org.semanticweb.HermiT.model.LiteralDataRange;
import org.semanticweb.HermiT.model.Role;
import org.semanticweb.HermiT.model.Variable;
import org.semanticweb.HermiT.monitor.TableauMonitor;
import org.semanticweb.HermiT.tableau.DLClauseEvaluator;
import org.semanticweb.HermiT.tableau.DescriptionGraphManager;
import org.semanticweb.HermiT.tableau.ExistentialExpansionManager;
import org.semanticweb.HermiT.tableau.ExtensionManager;
import org.semanticweb.HermiT.tableau.ExtensionTable;
import org.semanticweb.HermiT.tableau.InterruptFlag;
import org.semanticweb.HermiT.tableau.Node;
import org.semanticweb.HermiT.tableau.NodeType;
import org.semanticweb.HermiT.tableau.Tableau;

/**
 * Implements the common bits of an ExistentialsExpansionStrategy, leaving only actual processing of existentials in need of expansion to subclasses.
 */
public abstract class AbstractExpansionStrategy implements ExistentialExpansionStrategy,Serializable {
    private static final long serialVersionUID=2831957929321676444L;
    protected enum SatType { NOT_SATISFIED,PERMANENTLY_SATISFIED,CURRENTLY_SATISFIED }

    protected final BlockingStrategy m_blockingStrategy;
    protected final boolean m_expandNodeAtATime;
    /**
     * The first node that may have existentials to expand: those before it have no unprocessed
     * existentials, or are blocked or inactive. Null if no node may have any. Searching from the
     * first node of the tableau every time took most of the time with many individuals: after
     * every disjunction, the search went through all nodes, with 400 linked individuals 1.8
     * billion times, to find 100,000 with existentials to expand.
     */
    protected Node m_firstNodeToExpand;
    /** true if the next search has to start from the first node, e.g. after clearing */
    protected boolean m_expandFromFirstNode=true;
    /**
     * The active nodes that have or had unprocessed existentials since the last search from the
     * first node, in the order of the tableau; the search goes through these from the first node
     * to expand, not through all nodes, most of which have none. Backtracking adds the nodes whose
     * existentials become unprocessed again or that become active again.
     */
    protected final TreeSet<Node> m_nodesWithExistentials=new TreeSet<>(NodeOrder.INSTANCE);
    /**
     * The nodes with an existential that is satisfied by a node other than a root node, the parent
     * or a child. It stops being satisfied when that node is merged, pruned or blocked, without
     * anything changing at this node, so every search checks these nodes. The search from the first
     * node to expand missed them, so that a model could be found with an existential not satisfied.
     */
    protected final TreeSet<Node> m_nodesWithCurrentlySatisfiedExistentials=new TreeSet<>(NodeOrder.INSTANCE);
    /**
     * The nodes removed from m_nodesWithCurrentlySatisfiedExistentials, in order, and how many there were when
     * each branching point was pushed: backtracking puts those removed since back, as their existentials can be
     * currently satisfied again. Without this, a node whose existential was currently satisfied at a branching
     * point and expanded after it was lost after backtracking, and a model could be found with the existential
     * not satisfied.
     */
    protected final List<Node> m_removedNodesWithCurrentlySatisfiedExistentials=new ArrayList<>();
    protected int[] m_removedNodesWithCurrentlySatisfiedExistentialsByBranchingPoint=new int[16];
    /**
     * The first node to expand and whether to search from the first node, when each branching
     * point was pushed, for backtracking to it. Searching from the first node after backtracking
     * went through all nodes, after every backtracking: with 20,000 linked individuals, that took
     * most of the time of the consistency check.
     */
    protected Node[] m_firstNodeToExpandByBranchingPoint=new Node[16];
    /**
     * The node whose existentials the search is expanding, or null. Expanding an existential can push a
     * branching point (individual reuse does); the search hasn't gone through the nodes from this one on
     * then, so backtracking to the branching point has to search from it.
     */
    protected Node m_nodeBeingExpanded;
    protected boolean[] m_expandFromFirstNodeByBranchingPoint=new boolean[16];
    /** the label lemmas, or null if they aren't used */
    protected LabelLemmas m_labelLemmas;
    /** true if lemmas were added in the current search */
    protected boolean m_lemmasAdded;
    /** if true, every search checks that it doesn't miss a node with existentials to expand, which is slow */
    protected static final boolean VERIFY=Boolean.getBoolean("org.semanticweb.HermiT.verifyExistentials");
    protected final List<ExistentialConcept> m_processedExistentials;
    protected final List<Node> m_auxiliaryNodes1;
    protected final List<Node> m_auxiliaryNodes2;
    protected Tableau m_tableau;
    protected InterruptFlag m_interruptFlag;
    protected ExtensionManager m_extensionManager;
    protected ExtensionTable.Retrieval m_ternaryExtensionTableSearch01Bound;
    protected ExtensionTable.Retrieval m_ternaryExtensionTableSearch02Bound;
    protected ExistentialExpansionManager m_existentialExpansionManager;
    protected DescriptionGraphManager m_descriptionGraphManager;

    /**
     * @param blockingStrategy blockingStrategy
     * @param expandNodeAtATime expandNodeAtATime
     */
    public AbstractExpansionStrategy(BlockingStrategy blockingStrategy,boolean expandNodeAtATime) {
        m_blockingStrategy=blockingStrategy;
        m_expandNodeAtATime=expandNodeAtATime;
        m_processedExistentials=new ArrayList<>();
        m_auxiliaryNodes1=new ArrayList<>();
        m_auxiliaryNodes2=new ArrayList<>();
    }
    @Override
    public void initialize(Tableau tableau) {
        m_tableau=tableau;
        m_interruptFlag=m_tableau.getInterruptFlag();
        m_extensionManager=m_tableau.getExtensionManager();
        m_ternaryExtensionTableSearch01Bound=m_extensionManager.getTernaryExtensionTable().createRetrieval(new boolean[] { true,true,false },ExtensionTable.View.TOTAL);
        m_ternaryExtensionTableSearch02Bound=m_extensionManager.getTernaryExtensionTable().createRetrieval(new boolean[] { true,false,true },ExtensionTable.View.TOTAL);
        m_existentialExpansionManager=m_tableau.getExistentialExpansionManager();
        m_descriptionGraphManager=m_tableau.getDescriptionGraphManager();
        m_blockingStrategy.initialize(m_tableau);
        if (m_labelLemmas!=null)
            m_labelLemmas.initialize(m_tableau,m_blockingStrategy.isExact());
    }
    @Override
    public void additionalDLOntologySet(DLOntology additionalDLOntology) {
        m_blockingStrategy.additionalDLOntologySet(additionalDLOntology);
    }
    @Override
    public void additionalDLOntologyCleared() {
        m_blockingStrategy.additionalDLOntologyCleared();
    }
    @Override
    public void clear() {
        m_blockingStrategy.clear();
        m_firstNodeToExpand=null;
        m_expandFromFirstNode=true;
        m_nodeBeingExpanded=null;
        m_nodesWithExistentials.clear();
        m_nodesWithCurrentlySatisfiedExistentials.clear();
        m_removedNodesWithCurrentlySatisfiedExistentials.clear();
        m_processedExistentials.clear();
        m_ternaryExtensionTableSearch01Bound.clear();
        m_ternaryExtensionTableSearch02Bound.clear();
        if (m_labelLemmas!=null)
            m_labelLemmas.clear();
    }
    @Override
    public boolean expandExistentials(boolean finalChance) {
        TableauMonitor monitor=m_tableau.getTableauMonitor();
        boolean labelLemmas=m_labelLemmas!=null && m_labelLemmas.isActive();
        if (labelLemmas)
            m_labelLemmas.checkNumberOfBacktrackings();
        // the nodes that follow prototypes take their new lemmas first
        if (labelLemmas && m_labelLemmas.copyNewPrototypeConcepts())
            return true;
        m_lemmasAdded=false;
        // a node can become unblocked only where the blocking status changes
        Node firstNodeWithChangedBlocking=m_blockingStrategy.getFirstNodeWithChangedBlocking(m_tableau);
        m_blockingStrategy.computeBlocking(finalChance);
        updateFirstNodeToExpand(firstNodeWithChangedBlocking);
        boolean extensionsChanged=false;
        Node node;
        if (m_expandFromFirstNode) {
            // e.g. after clearing: find the nodes with unprocessed existentials
            m_nodesWithExistentials.clear();
            for (Node tableauNode=m_tableau.getFirstTableauNode();tableauNode!=null;tableauNode=tableauNode.getNextTableauNode())
                if (tableauNode.isActive() && tableauNode.hasUnprocessedExistentials())
                    m_nodesWithExistentials.add(tableauNode);
            node=m_nodesWithExistentials.isEmpty() ? null : m_nodesWithExistentials.first();
        }
        else {
            for (Iterator<Node> iterator=m_nodesWithCurrentlySatisfiedExistentials.iterator();iterator.hasNext();) {
                Node satisfiedNode=iterator.next();
                if (!satisfiedNode.isActive() || !satisfiedNode.hasUnprocessedExistentials()) {
                    iterator.remove();
                    m_removedNodesWithCurrentlySatisfiedExistentials.add(satisfiedNode);
                }
                else if (!satisfiedNode.isBlocked() && hasExistentialToExpand(satisfiedNode)) {
                    // the search goes through the nodes after it too
                    m_nodesWithExistentials.add(satisfiedNode);
                    updateFirstNodeToExpand(satisfiedNode);
                    break;
                }
            }
            node=(m_firstNodeToExpand==null ? null : m_nodesWithExistentials.ceiling(m_firstNodeToExpand));
            if (VERIFY)
                verifyFirstNodeToExpand(node);
        }
        m_expandFromFirstNode=false;
        m_firstNodeToExpand=null;
        while (node!=null && (!extensionsChanged || !m_expandNodeAtATime) && !(m_lemmasAdded && m_extensionManager.containsClash())) {
            if (labelLemmas && node.isActive() && !node.isBlocked() && node.hasUnprocessedExistentials() && waits(node)) {
                // a waiting node is left out of the searches until it is released (see nodeReleased): with 275,000
                // waiting nodes in the consistency check of ore_ont_1194, every search went through all of them
                Node nextNode=m_nodesWithExistentials.higher(node);
                m_nodesWithExistentials.remove(node);
                node=nextNode;
                continue;
            }
            if (node.isActive() && !node.isBlocked() && node.hasUnprocessedExistentials()) {
                m_nodeBeingExpanded=node;
                if (m_nodesWithCurrentlySatisfiedExistentials.remove(node))
                    m_removedNodesWithCurrentlySatisfiedExistentials.add(node);
                // The node's set of unprocessed existentials may be changed during operation, so make a local copy to loop over.
                m_processedExistentials.clear();
                m_processedExistentials.addAll(node.getUnprocessedExistentials());
                for (int index=m_processedExistentials.size()-1;index>=0;index--) {
                    ExistentialConcept existentialConcept=m_processedExistentials.get(index);
                    if (existentialConcept instanceof AtLeast) {
                        AtLeast atLeast=(AtLeast)existentialConcept;
                        switch (isSatisfied(atLeast,node)) {
                        case NOT_SATISFIED:
                            expandExistential(atLeast,node);
                            extensionsChanged=true;
                            break;
                        case PERMANENTLY_SATISFIED: // not satisfied by a nominal so that the NN/NI rule can break the existential
                            m_existentialExpansionManager.markExistentialProcessed(existentialConcept,node);
                            if (monitor!=null)
                                monitor.existentialSatisfied(existentialConcept,node);
                            break;
                        case CURRENTLY_SATISFIED: // satisfied until the NN/NI rule is applied and after which the existential might no longer be satisfied
                            m_nodesWithCurrentlySatisfiedExistentials.add(node);
                            if (monitor!=null)
                                monitor.existentialSatisfied(existentialConcept,node);
                            break;
                        default:
                            break;
                        }
                    }
                    else if (existentialConcept instanceof ExistsDescriptionGraph) {
                        ExistsDescriptionGraph existsDescriptionGraph=(ExistsDescriptionGraph)existentialConcept;
                        if (!m_descriptionGraphManager.isSatisfied(existsDescriptionGraph,node)) {
                            m_descriptionGraphManager.expand(existsDescriptionGraph,node);
                            extensionsChanged=true;
                        }
                        else {
                            if (monitor!=null)
                                monitor.existentialSatisfied(existsDescriptionGraph,node);
                        }
                        m_existentialExpansionManager.markExistentialProcessed(existentialConcept,node);
                    }
                    else
                        throw new IllegalStateException("Unsupported type of existential.");
                    m_interruptFlag.checkInterrupt();
                }
            }
            m_nodeBeingExpanded=null;
            Node nextNode=m_nodesWithExistentials.higher(node);
            // an inactive node can only become active again by backtracking
            if (!node.isActive() || !node.hasUnprocessedExistentials())
                m_nodesWithExistentials.remove(node);
            node=nextNode;
            m_interruptFlag.checkInterrupt();
        }
        // the search may have stopped early: the nodes from here on weren't checked
        updateFirstNodeToExpand(node);
        if (labelLemmas && !extensionsChanged && !m_lemmasAdded && m_labelLemmas.hasWaitingNodes() && !m_extensionManager.containsClash())
            return m_labelLemmas.releaseWaitingNodes();
        return extensionsChanged || m_lemmasAdded;
    }
    /**
     * @return true if the node waits for the lemmas of its label (see LabelLemmas)
     */
    protected boolean waits(Node node) {
        if (node.getNodeType()!=NodeType.TREE_NODE)
            return false;
        // the branching point of a new prototype is pushed while the search is at the node
        m_nodeBeingExpanded=node;
        int action=m_labelLemmas.nodeToExpand(node);
        m_nodeBeingExpanded=null;
        if (action==LabelLemmas.WAIT_CHANGED)
            m_lemmasAdded=true;
        return action!=LabelLemmas.EXPAND;
    }
    /**
     * @return the label lemmas, or null if they aren't used
     */
    public LabelLemmas getLabelLemmas() {
        return m_labelLemmas;
    }
    /**
     * Called by the label lemmas for a node that stops waiting, or whose waiting is undone by backtracking.
     */
    protected void nodeReleased(Node node) {
        m_nodesWithExistentials.add(node);
        updateFirstNodeToExpand(node);
    }
    /** @return true if the node has an existential that isn't satisfied */
    protected boolean hasExistentialToExpand(Node node) {
        for (ExistentialConcept existentialConcept : node.getUnprocessedExistentials())
            if (!(existentialConcept instanceof AtLeast) || isSatisfied((AtLeast)existentialConcept,node)==SatType.NOT_SATISFIED)
                return true;
        return false;
    }
    /**
     * Throws an exception if the search from the given node misses a node with existentials to expand.
     */
    protected void verifyFirstNodeToExpand(Node firstNode) {
        for (Node node=m_tableau.getFirstTableauNode();node!=null;node=node.getNextTableauNode())
            if (node.isActive() && !node.isBlocked() && hasExistentialToExpand(node) && (m_labelLemmas==null || !m_labelLemmas.isWaiting(node)) && (!m_nodesWithExistentials.contains(node) || firstNode==null || node.getNodeID()<firstNode.getNodeID()))
                throw new IllegalStateException("The search for existentials to expand misses node "+node.getNodeID()+".");
    }
    /**
     * @param node a node that may have existentials to expand, or null
     */
    protected void updateFirstNodeToExpand(Node node) {
        if (!m_expandFromFirstNode && node!=null && (m_firstNodeToExpand==null || node.getNodeID()<m_firstNodeToExpand.getNodeID()))
            m_firstNodeToExpand=node;
    }
    @Override
    public void assertionAdded(Concept concept,Node node,boolean isCore) {
        m_blockingStrategy.assertionAdded(concept,node,isCore);
        if (m_labelLemmas!=null)
            m_labelLemmas.conceptAdded(concept,node);
        if (concept instanceof ExistentialConcept) {
            m_nodesWithExistentials.add(node);
            updateFirstNodeToExpand(node);
        }
    }
    @Override
    public void assertionCoreSet(Concept concept,Node node) {
        m_blockingStrategy.assertionCoreSet(concept,node);
    }
    @Override
    public void assertionRemoved(Concept concept,Node node,boolean isCore) {
        m_blockingStrategy.assertionRemoved(concept,node,isCore);
    }
    @Override
    public void assertionAdded(DataRange range,Node node,boolean isCore) {
        m_blockingStrategy.assertionAdded(range,node,isCore);
    }
    @Override
    public void assertionCoreSet(DataRange range,Node node) {
        m_blockingStrategy.assertionCoreSet(range,node);
    }
    @Override
    public void assertionRemoved(DataRange range,Node node,boolean isCore) {
        m_blockingStrategy.assertionRemoved(range,node,isCore);
    }
    @Override
    public void assertionAdded(AtomicRole atomicRole,Node nodeFrom,Node nodeTo,boolean isCore) {
        m_blockingStrategy.assertionAdded(atomicRole,nodeFrom,nodeTo,isCore);
    }
    @Override
    public void assertionCoreSet(AtomicRole atomicRole,Node nodeFrom,Node nodeTo) {
        m_blockingStrategy.assertionCoreSet(atomicRole,nodeFrom,nodeTo);
    }
    @Override
    public void assertionRemoved(AtomicRole atomicRole,Node nodeFrom,Node nodeTo,boolean isCore) {
        m_blockingStrategy.assertionRemoved(atomicRole,nodeFrom,nodeTo,isCore);
    }
    @Override
    public void nodesMerged(Node mergeFrom,Node mergeInto) {
        m_blockingStrategy.nodesMerged(mergeFrom,mergeInto);
        updateFirstNodeToExpand(mergeFrom);
        updateFirstNodeToExpand(mergeInto);
    }
    @Override
    public void nodesUnmerged(Node mergeFrom,Node mergeInto) {
        m_blockingStrategy.nodesUnmerged(mergeFrom,mergeInto);
        unprocessedExistentialsAdded(mergeFrom);
        unprocessedExistentialsAdded(mergeInto);
    }
    @Override
    public void nodeStatusChanged(Node node) {
        m_blockingStrategy.nodeStatusChanged(node);
        unprocessedExistentialsAdded(node);
    }
    @Override
    public void unprocessedExistentialsAdded(Node node) {
        if (node.isActive() && node.hasUnprocessedExistentials())
            m_nodesWithExistentials.add(node);
        updateFirstNodeToExpand(node);
    }
    @Override
    public void nodeInitialized(Node node) {
        m_blockingStrategy.nodeInitialized(node);
    }
    @Override
    public void nodeDestroyed(Node node) {
        m_blockingStrategy.nodeDestroyed(node);
        // nodes are destroyed in the reverse order of their creation, so those after it are gone
        if (m_firstNodeToExpand==node)
            m_firstNodeToExpand=null;
        m_nodesWithExistentials.remove(node);
        m_nodesWithCurrentlySatisfiedExistentials.remove(node);
        if (m_labelLemmas!=null)
            m_labelLemmas.nodeDestroyed(node);
    }
    @Override
    public void branchingPointPushed() {
        int level=m_tableau.getCurrentBranchingPointLevel();
        if (level>=m_firstNodeToExpandByBranchingPoint.length) {
            int newLength=Math.max(level+1,m_firstNodeToExpandByBranchingPoint.length*3/2);
            m_firstNodeToExpandByBranchingPoint=Arrays.copyOf(m_firstNodeToExpandByBranchingPoint,newLength);
            m_expandFromFirstNodeByBranchingPoint=Arrays.copyOf(m_expandFromFirstNodeByBranchingPoint,newLength);
            m_removedNodesWithCurrentlySatisfiedExistentialsByBranchingPoint=Arrays.copyOf(m_removedNodesWithCurrentlySatisfiedExistentialsByBranchingPoint,newLength);
        }
        m_removedNodesWithCurrentlySatisfiedExistentialsByBranchingPoint[level]=m_removedNodesWithCurrentlySatisfiedExistentials.size();
        Node firstNodeToExpand=m_firstNodeToExpand;
        if (m_nodeBeingExpanded!=null && (firstNodeToExpand==null || m_nodeBeingExpanded.getNodeID()<firstNodeToExpand.getNodeID()))
            firstNodeToExpand=m_nodeBeingExpanded;
        m_firstNodeToExpandByBranchingPoint[level]=firstNodeToExpand;
        m_expandFromFirstNodeByBranchingPoint[level]=m_expandFromFirstNode;
        if (m_labelLemmas!=null)
            m_labelLemmas.branchingPointPushed(level);
    }
    @Override
    public void backtrack() {
        // the state when the branching point was pushed; the nodes that backtracking gives
        // unprocessed existentials again or makes active again are added as it does so
        int level=m_tableau.getCurrentBranchingPointLevel();
        m_firstNodeToExpand=m_firstNodeToExpandByBranchingPoint[level];
        m_expandFromFirstNode=m_expandFromFirstNodeByBranchingPoint[level];
        // the nodes created after the branching point are destroyed after this, which removes them again
        for (int index=m_removedNodesWithCurrentlySatisfiedExistentials.size()-1;index>=m_removedNodesWithCurrentlySatisfiedExistentialsByBranchingPoint[level];index--)
            m_nodesWithCurrentlySatisfiedExistentials.add(m_removedNodesWithCurrentlySatisfiedExistentials.remove(index));
        if (m_labelLemmas!=null)
            m_labelLemmas.backtrack(level);
    }
    @Override
    public void modelFound() {
        m_blockingStrategy.modelFound();
        if (m_labelLemmas!=null && m_labelLemmas.isActive())
            m_labelLemmas.modelFound();
    }
    @Override
    public boolean isExact() {
        return m_blockingStrategy.isExact();
    }
    @Override
    public void dlClauseBodyCompiled(List<DLClauseEvaluator.Worker> workers,DLClause dlClause,List<Variable> variables,Object[] valuesBuffer,boolean[] coreVariables) {
        m_blockingStrategy.dlClauseBodyCompiled(workers,dlClause,variables,valuesBuffer,coreVariables);
    }
    protected SatType isSatisfied(AtLeast atLeast,Node forNode) {
        int cardinality=atLeast.getNumber();
        if (cardinality<=0)
            return SatType.PERMANENTLY_SATISFIED;
        Role onRole=atLeast.getOnRole();
        ExtensionTable.Retrieval retrieval;
        int toNodeIndex;
        if (onRole instanceof AtomicRole) {
            retrieval=m_ternaryExtensionTableSearch01Bound;
            retrieval.getBindingsBuffer()[0]=onRole;
            retrieval.getBindingsBuffer()[1]=forNode;
            toNodeIndex=2;
        }
        else {
            retrieval=m_ternaryExtensionTableSearch02Bound;
            retrieval.getBindingsBuffer()[0]=((InverseRole)onRole).getInverseOf();
            retrieval.getBindingsBuffer()[2]=forNode;
            toNodeIndex=1;
        }
        if (cardinality==1) {
            retrieval.open();
            Object[] tupleBuffer=retrieval.getTupleBuffer();
            while (!retrieval.afterLast()) {
                Node toNode=(Node)tupleBuffer[toNodeIndex];
                if (atLeast instanceof AtLeastDataRange) {
                    LiteralDataRange toDataRange=((AtLeastDataRange)atLeast).getToDataRange();
                    if (m_extensionManager.containsDataRangeAssertion(toDataRange,toNode)) {
                        if (isPermanentSatisfier(forNode,toNode) && m_blockingStrategy.isPermanentAssertion(toDataRange,toNode))
                            return SatType.PERMANENTLY_SATISFIED;
                        else
                            return SatType.CURRENTLY_SATISFIED;
                    }
                }
                else {
                    LiteralConcept toConcept=((AtLeastConcept)atLeast).getToConcept();
                    if ((!toNode.isBlocked() || forNode.isParentOf(toNode)) && m_extensionManager.containsConceptAssertion(toConcept,toNode)) {
                        if (isPermanentSatisfier(forNode,toNode) && m_blockingStrategy.isPermanentAssertion(toConcept,toNode))
                            return SatType.PERMANENTLY_SATISFIED;
                        else
                            return SatType.CURRENTLY_SATISFIED;
                    }
                }
                retrieval.next();
            }
            return SatType.NOT_SATISFIED;
        }
        else {
            m_auxiliaryNodes1.clear();
            retrieval.open();
            Object[] tupleBuffer=retrieval.getTupleBuffer();
            boolean allSatisfiersArePermanent=true;
            while (!retrieval.afterLast()) {
                Node toNode=(Node)tupleBuffer[toNodeIndex];
                if (atLeast instanceof AtLeastDataRange) {
                    LiteralDataRange toDataRange=((AtLeastDataRange)atLeast).getToDataRange();
                    if (m_extensionManager.containsDataRangeAssertion(toDataRange,toNode)) {
                        if (!isPermanentSatisfier(forNode,toNode) || !m_blockingStrategy.isPermanentAssertion(toDataRange,toNode))
                            allSatisfiersArePermanent=false;
                        m_auxiliaryNodes1.add(toNode);
                    }
                }
                else {
                    LiteralConcept toConcept=((AtLeastConcept)atLeast).getToConcept();
                    if ((!toNode.isBlocked() || forNode.isParentOf(toNode)) && m_extensionManager.containsConceptAssertion(toConcept,toNode)) {
                        if (!isPermanentSatisfier(forNode,toNode) || !m_blockingStrategy.isPermanentAssertion(toConcept,toNode))
                            allSatisfiersArePermanent=false;
                        m_auxiliaryNodes1.add(toNode);
                    }
                }
                retrieval.next();
            }
            if (m_auxiliaryNodes1.size()>=cardinality) {
                m_auxiliaryNodes2.clear();
                if (containsSubsetOfNUnequalNodes(forNode,m_auxiliaryNodes1,0,m_auxiliaryNodes2,cardinality))
                    return allSatisfiersArePermanent ? SatType.PERMANENTLY_SATISFIED : SatType.CURRENTLY_SATISFIED;
            }
            return SatType.NOT_SATISFIED;
        }
    }
    protected boolean isPermanentSatisfier(Node forNode,Node toNode) {
        return forNode==toNode || forNode.getParent()==toNode || toNode.getParent()==forNode || toNode.isRootNode();
    }
    protected boolean containsSubsetOfNUnequalNodes(Node forNode,List<Node> nodes,int startAt,List<Node> selectedNodes,int cardinality) {
        if (selectedNodes.size()==cardinality)
            return true;
        else {
            outer: for (int index=startAt;index<nodes.size();index++) {
                Node node=nodes.get(index);
                for (int selectedNodeIndex=0;selectedNodeIndex<selectedNodes.size();selectedNodeIndex++) {
                    Node selectedNode=selectedNodes.get(selectedNodeIndex);
                    if (!m_extensionManager.containsAssertion(Inequality.INSTANCE,node,selectedNode) && !m_extensionManager.containsAssertion(Inequality.INSTANCE,selectedNode,node))
                        continue outer;
                }
                selectedNodes.add(node);
                if (containsSubsetOfNUnequalNodes(forNode,nodes,index+1,selectedNodes,cardinality))
                    return true;
                selectedNodes.remove(selectedNodes.size()-1);
            }
            return false;
        }
    }
    /**
     * This method performs the actual expansion.
     */
    protected abstract void expandExistential(AtLeast atLeast,Node forNode);

    /** orders nodes as in the tableau */
    protected static class NodeOrder implements Comparator<Node>,Serializable {
        private static final long serialVersionUID=1L;
        protected static final NodeOrder INSTANCE=new NodeOrder();

        @Override
        public int compare(Node node1,Node node2) {
            return Integer.compare(node1.getNodeID(),node2.getNodeID());
        }
    }
}
