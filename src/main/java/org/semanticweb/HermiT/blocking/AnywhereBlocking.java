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
package org.semanticweb.HermiT.blocking;

import java.io.Serializable;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.TreeSet;

import org.semanticweb.HermiT.model.AtomicRole;
import org.semanticweb.HermiT.model.Concept;
import org.semanticweb.HermiT.model.DLClause;
import org.semanticweb.HermiT.model.DLOntology;
import org.semanticweb.HermiT.model.DataRange;
import org.semanticweb.HermiT.model.Variable;
import org.semanticweb.HermiT.tableau.DLClauseEvaluator;
import org.semanticweb.HermiT.tableau.Node;
import org.semanticweb.HermiT.tableau.Tableau;
/**
 * Anywhere blocking strategy.
 *
 * A node that can be blocked is blocked indirectly if its parent is blocked, and otherwise
 * directly by the first node in the tableau with the same blocking signature whose parent isn't
 * blocked, if that isn't the node itself. The nodes of a signature whose parent isn't blocked form
 * a group, whose first node blocks the others.
 *
 * The blocking status used to be recomputed for every node from the first changed one to the last
 * one, after every iteration of the tableau, which processes one disjunction: with many
 * individuals, this went through the tableau thousands of times. Now only the changed nodes are
 * updated, in the order of the tableau, together with the nodes whose status depends on theirs:
 * the next first node of a group they leave, the first node of a group they become the first of,
 * and the children of a node whose status changes. These all come later in the tableau, so the
 * nodes before the one being updated are final.
 */
public class AnywhereBlocking implements BlockingStrategy,Serializable {
    private static final long serialVersionUID=-2959900333817197464L;
    /** if set, every computation of blocking is checked against one from scratch */
    protected static final boolean VERIFY=Boolean.getBoolean("org.semanticweb.HermiT.verifyBlocking");

    protected final DirectBlockingChecker m_directBlockingChecker;
    protected final BlockingSignatureCache m_blockingSignatureCache;
    protected Tableau m_tableau;
    protected boolean m_useBlockingSignatureCache;
    /** the nodes whose blocking status has to be updated, in the order of the tableau */
    protected final TreeSet<Node> m_nodesToUpdate=new TreeSet<>(NodeOrder.INSTANCE);
    /** the groups of nodes with the same blocking signature, by its hash code */
    protected final Map<Integer,List<SignatureGroup>> m_groupsByHashCode=new HashMap<>();
    /** the children of each node in the tableau, in the order of their creation */
    protected final Map<Node,List<Node>> m_children=new IdentityHashMap<>();

    /**
     * @param directBlockingChecker directBlockingChecker
     * @param blockingSignatureCache blockingSignatureCache
     */
    public AnywhereBlocking(DirectBlockingChecker directBlockingChecker,BlockingSignatureCache blockingSignatureCache) {
        m_directBlockingChecker=directBlockingChecker;
        m_blockingSignatureCache=blockingSignatureCache;
    }
    @Override
    public void initialize(Tableau tableau) {
        m_tableau=tableau;
        m_directBlockingChecker.initialize(tableau);
        updateBlockingSignatureCacheUsage();
    }
    @Override
    public void additionalDLOntologySet(DLOntology additionalDLOntology) {
        updateBlockingSignatureCacheUsage();
    }
    @Override
    public void additionalDLOntologyCleared() {
        updateBlockingSignatureCacheUsage();
    }
    protected void updateBlockingSignatureCacheUsage() {
        m_useBlockingSignatureCache=(m_tableau.getAdditionalHyperresolutionManager()==null);
    }
    @Override
    public void clear() {
        m_nodesToUpdate.clear();
        m_groupsByHashCode.clear();
        m_children.clear();
        m_directBlockingChecker.clear();
    }
    @Override
    public void computeBlocking(boolean finalChance) {
        if (!m_nodesToUpdate.isEmpty()) {
            // the signatures of the nodes may have changed, so take them out of their groups first,
            // while the groups' other nodes still have the signature they were grouped by
            for (Node node : new ArrayList<>(m_nodesToUpdate))
                removeFromGroup(node);
            boolean checkBlockingSignatureCache=(m_useBlockingSignatureCache && m_blockingSignatureCache!=null && !m_blockingSignatureCache.isEmpty());
            while (!m_nodesToUpdate.isEmpty())
                updateBlocking(m_nodesToUpdate.pollFirst(),checkBlockingSignatureCache);
            if (VERIFY)
                verifyBlocking(checkBlockingSignatureCache);
        }
    }
    protected void updateBlocking(Node node,boolean checkBlockingSignatureCache) {
        removeFromGroup(node);
        if (node.isActive() && isBlockable(node)) {
            boolean wasBlocked=node.isBlocked();
            Node parent=node.getParent();
            if (parent==null)
                node.setBlocked(null,false);
            else if (parent.isBlocked())
                node.setBlocked(parent,false);
            else if (checkBlockingSignatureCache && m_blockingSignatureCache.containsSignature(node))
                node.setBlocked(Node.SIGNATURE_CACHE_BLOCKER,true);
            else
                addToGroup(node);
            if (node.isBlocked()!=wasBlocked)
                updateChildren(node);
            m_directBlockingChecker.clearBlockingInfoChanged(node);
        }
    }
    protected void addToGroup(Node node) {
        int hashCode=m_directBlockingChecker.blockingHashCode(node);
        List<SignatureGroup> groups=m_groupsByHashCode.computeIfAbsent(hashCode,key->new ArrayList<>(1));
        SignatureGroup group=null;
        for (SignatureGroup candidate : groups)
            if (m_directBlockingChecker.hasSameBlockingSignature(candidate.m_nodes.first(),node)) {
                group=candidate;
                break;
            }
        if (group==null) {
            group=new SignatureGroup(hashCode);
            groups.add(group);
        }
        Node previousFirst=group.m_nodes.isEmpty() ? null : group.m_nodes.first();
        group.m_nodes.add(node);
        node.setBlockingCargo(group);
        if (previousFirst==null)
            node.setBlocked(null,false);
        else if (node.getNodeID()<previousFirst.getNodeID()) {
            // the node now blocks the group's other nodes
            node.setBlocked(null,false);
            boolean previousFirstWasBlocked=previousFirst.isBlocked();
            for (Node other : group.m_nodes)
                if (other!=node)
                    other.setBlocked(node,true);
            if (!previousFirstWasBlocked)
                updateChildren(previousFirst);
        }
        else
            node.setBlocked(previousFirst,true);
    }
    protected void removeFromGroup(Node node) {
        SignatureGroup group=(SignatureGroup)node.getBlockingCargo();
        if (group!=null) {
            node.setBlockingCargo(null);
            boolean wasFirst=(group.m_nodes.first()==node);
            group.m_nodes.remove(node);
            if (group.m_nodes.isEmpty()) {
                List<SignatureGroup> groups=m_groupsByHashCode.get(group.m_hashCode);
                groups.remove(group);
                if (groups.isEmpty())
                    m_groupsByHashCode.remove(group.m_hashCode);
            }
            else if (wasFirst) {
                // the group's next node becomes the blocker of the others
                m_nodesToUpdate.add(group.m_nodes.first());
            }
        }
    }
    protected void updateChildren(Node node) {
        List<Node> children=m_children.get(node);
        if (children!=null)
            m_nodesToUpdate.addAll(children);
    }
    /**
     * Checks the blocking status of every node against the one computed from scratch.
     *
     * @param checkBlockingSignatureCache whether the signature cache is used
     */
    protected void verifyBlocking(boolean checkBlockingSignatureCache) {
        Map<Integer,List<Node>> blockers=new HashMap<>();
        for (Node node=m_tableau.getFirstTableauNode();node!=null;node=node.getNextTableauNode()) {
            if (node.isActive() && isBlockable(node)) {
                Node parent=node.getParent();
                Node blocker=null;
                boolean directly=false;
                if (parent!=null && parent.isBlocked())
                    blocker=parent;
                else if (parent!=null && checkBlockingSignatureCache && m_blockingSignatureCache.containsSignature(node)) {
                    blocker=Node.SIGNATURE_CACHE_BLOCKER;
                    directly=true;
                }
                else if (parent!=null) {
                    List<Node> candidates=blockers.computeIfAbsent(m_directBlockingChecker.blockingHashCode(node),key->new ArrayList<>(1));
                    for (Node candidate : candidates)
                        if (m_directBlockingChecker.hasSameBlockingSignature(candidate,node)) {
                            blocker=candidate;
                            directly=true;
                            break;
                        }
                    if (blocker==null)
                        candidates.add(node);
                }
                if (node.getBlocker()!=blocker || (blocker!=null && node.isDirectlyBlocked()!=directly))
                    throw new IllegalStateException("Node "+node.getNodeID()+" should be "+(blocker==null ? "unblocked" : (directly ? "directly" : "indirectly")+" blocked by "+(blocker==Node.SIGNATURE_CACHE_BLOCKER ? "the signature cache" : blocker.getNodeID()))+", but is "+(node.getBlocker()==null ? "unblocked" : "blocked by "+(node.getBlocker()==Node.SIGNATURE_CACHE_BLOCKER ? "the signature cache" : node.getBlocker().getNodeID())));
            }
        }
    }
    @Override
    public Node getFirstNodeWithChangedBlocking(Tableau tableau) {
        return m_nodesToUpdate.isEmpty() ? null : m_nodesToUpdate.first();
    }
    @Override
    public boolean isPermanentAssertion(Concept concept,Node node) {
        return true;
    }
    @Override
    public boolean isPermanentAssertion(DataRange range,Node node) {
        return true;
    }
    @Override
    public void assertionAdded(Concept concept,Node node,boolean isCore) {
        labelChanged(m_directBlockingChecker.assertionAdded(concept,node,isCore));
    }
    @Override
    public void assertionCoreSet(Concept concept,Node node) {
    }
    @Override
    public void assertionRemoved(Concept concept,Node node,boolean isCore) {
        labelChanged(m_directBlockingChecker.assertionRemoved(concept,node,isCore));
    }
    @Override
    public void assertionAdded(DataRange range,Node node,boolean isCore) {
        m_directBlockingChecker.assertionAdded(range,node,isCore);
    }
    @Override
    public void assertionCoreSet(DataRange range,Node node) {
    }
    @Override
    public void assertionRemoved(DataRange range,Node node,boolean isCore) {
        m_directBlockingChecker.assertionRemoved(range,node,isCore);
    }
    @Override
    public void assertionAdded(AtomicRole atomicRole,Node nodeFrom,Node nodeTo,boolean isCore) {
        nodeChanged(m_directBlockingChecker.assertionAdded(atomicRole,nodeFrom,nodeTo,isCore));
    }
    @Override
    public void nodesMerged(Node mergeFrom,Node mergeInto) {
        nodeChanged(m_directBlockingChecker.nodesMerged(mergeFrom,mergeInto));
    }
    @Override
    public void nodesUnmerged(Node mergeFrom,Node mergeInto) {
        nodeChanged(m_directBlockingChecker.nodesUnmerged(mergeFrom,mergeInto));
    }
    @Override
    public void assertionCoreSet(AtomicRole atomicRole,Node nodeFrom,Node nodeTo) {
    }
    @Override
    public void assertionRemoved(AtomicRole atomicRole,Node nodeFrom,Node nodeTo,boolean isCore) {
        nodeChanged(m_directBlockingChecker.assertionRemoved(atomicRole,nodeFrom,nodeTo,isCore));
    }
    @Override
    public void nodeStatusChanged(Node node) {
        if (isBlockable(node))
            m_nodesToUpdate.add(node);
        updateChildren(node);
    }
    /**
     * @param node node whose label changed, or null
     */
    protected final void labelChanged(Node node) {
        if (node!=null) {
            if (isBlockable(node))
                m_nodesToUpdate.add(node);
            // the children's blocking signature can contain the parent's label
            updateChildren(node);
        }
    }
    /**
     * @param node node whose blocking signature may have changed, or null
     */
    protected final void nodeChanged(Node node) {
        if (node!=null) {
            if (isBlockable(node))
                m_nodesToUpdate.add(node);
            else
                updateChildren(node);
        }
    }
    protected boolean isBlockable(Node node) {
        return m_directBlockingChecker.canBeBlocked(node) || m_directBlockingChecker.canBeBlocker(node);
    }
    @Override
    public void nodeInitialized(Node node) {
        m_directBlockingChecker.nodeInitialized(node);
        node.setBlockingCargo(null);
        Node parent=node.getParent();
        if (parent!=null)
            m_children.computeIfAbsent(parent,key->new ArrayList<>(2)).add(node);
    }
    @Override
    public void nodeDestroyed(Node node) {
        // nodes are destroyed in the reverse order of their creation, so a node is the last of its
        // parent's children, and the last of its group
        m_nodesToUpdate.remove(node);
        removeFromGroup(node);
        m_children.remove(node);
        Node parent=node.getParent();
        if (parent!=null) {
            List<Node> siblings=m_children.get(parent);
            if (siblings!=null) {
                if (!siblings.isEmpty() && siblings.get(siblings.size()-1)==node)
                    siblings.remove(siblings.size()-1);
                else
                    siblings.remove(node);
                if (siblings.isEmpty())
                    m_children.remove(parent);
            }
        }
        m_directBlockingChecker.nodeDestroyed(node);
    }
    @Override
    public void modelFound() {
        if (m_useBlockingSignatureCache && m_blockingSignatureCache!=null) {
            // Since we've found a model, we know what is blocked and what is not, so we don't need to update the blocking status.
            assert m_nodesToUpdate.isEmpty();
            Node node=m_tableau.getFirstTableauNode();
            while (node!=null) {
                if (node.isActive() && !node.isBlocked() && m_directBlockingChecker.canBeBlocker(node))
                    m_blockingSignatureCache.addNode(node);
                node=node.getNextTableauNode();
            }
        }
    }
    @Override
    public boolean isExact() {
        return true;
    }
    @Override
    public void dlClauseBodyCompiled(List<DLClauseEvaluator.Worker> workers,DLClause dlClause,List<Variable> variables,Object[] valuesBuffer,boolean[] coreVariables) {
        for (int i=0;i<coreVariables.length;i++) {
            coreVariables[i]=true;
        }
    }

    /** orders nodes as in the tableau */
    protected static class NodeOrder implements Comparator<Node>,Serializable {
        private static final long serialVersionUID=1L;
        protected static final NodeOrder INSTANCE=new NodeOrder();

        @Override
        public int compare(Node node1,Node node2) {
            return Integer.compare(node1.getNodeID(),node2.getNodeID());
        }
    }

    /** nodes with the same blocking signature whose parents aren't blocked */
    protected static class SignatureGroup implements Serializable {
        private static final long serialVersionUID=1L;

        protected final int m_hashCode;
        protected final TreeSet<Node> m_nodes=new TreeSet<>(NodeOrder.INSTANCE);

        protected SignatureGroup(int hashCode) {
            m_hashCode=hashCode;
        }
    }
}
