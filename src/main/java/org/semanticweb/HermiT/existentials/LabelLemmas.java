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
package org.semanticweb.HermiT.existentials;

import java.io.Serializable;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

import org.semanticweb.HermiT.model.Atom;
import org.semanticweb.HermiT.model.AtomicConcept;
import org.semanticweb.HermiT.model.AtomicRole;
import org.semanticweb.HermiT.model.DLClause;
import org.semanticweb.HermiT.model.DLOntology;
import org.semanticweb.HermiT.model.Individual;
import org.semanticweb.HermiT.model.Variable;
import org.semanticweb.HermiT.tableau.BranchingPoint;
import org.semanticweb.HermiT.tableau.DependencySet;
import org.semanticweb.HermiT.tableau.DependencySetFactory;
import org.semanticweb.HermiT.tableau.ExtensionManager;
import org.semanticweb.HermiT.tableau.ExtensionTable;
import org.semanticweb.HermiT.tableau.GroundDisjunction;
import org.semanticweb.HermiT.tableau.Node;
import org.semanticweb.HermiT.tableau.Tableau;

/**
 * Label lemmas for the creation order strategy. Before a tree node is expanded, the atomic concepts of its label, its
 * key, are given to a prototype: a new node with the key and nothing else, whose tree is built like any other. The
 * atomic concepts that the prototype gets from its key alone are lemmas: they are copied to the nodes with the same
 * key, which wait with their expansion until nothing else is left to do. Without this, a node could be expanded with
 * part of its label and blocked only after its subtree was built, level after level, until memory was used up.
 * <p>
 * Lemmas are used only where the tree of a prototype stays apart from the other nodes: in ontologies without
 * nominals, description graphs or clauses whose bodies aren't connected, with no additional ontology and with exact
 * blocking. A concept of a prototype then follows from its key alone if its dependency set has no branching point
 * other than the prototype's own, which is pushed when the prototype is created and has nothing to choose. A clash
 * that backtracks to it shows that the key is unsatisfiable, and is moved to the node that the prototype was created
 * for. A deterministic tableau keeps no dependency sets: there, every concept of a prototype follows from its key.
 * <p>
 * The lemmas of the prototypes of a test and the unsatisfiable keys are kept for the later tests of the tableau.
 * <p>
 * With blocking by prototype, a waiting node whose label is that of its prototype isn't expanded: a copy of the
 * prototype's tree is a tree for it. Each neighbour of the copy of the prototype has the same label and edge as in
 * the prototype's tree, and the prototype has no parent, so that the DL-clauses with one neighbour hold as they do at
 * the prototype. A DL-clause with several neighbours could match one of the node's own neighbours (its parent, and
 * its children if it waits again after it was expanded), which the tableau has, together with a copy of a child of
 * the prototype; the node is expanded if one can, as far as their roles show. A waiting node that took the stored
 * lemmas of its key is left as it is if its label is that of the key's prototype in the model of an earlier test:
 * there, the tree of the prototype was apart from the other nodes, so that a copy of it is a tree for the node too.
 */
public class LabelLemmas implements Serializable {
    private static final long serialVersionUID=-3209175536640522375L;
    /** if true, the bookkeeping is checked at every branching point and model, which is slow */
    protected static final boolean VERIFY=Boolean.getBoolean("org.semanticweb.HermiT.verifyLemmas");
    /** how often a node that got other concepts while it waited takes a new key before it is expanded anyway */
    protected static final int MAXIMUM_NUMBER_OF_REKEYS=4;
    /**
     * after this many backtrackings, a test is done again without lemmas: in small ontologies with many choices, the
     * nodes that wait and the trees of the prototypes made the search for a model much longer, and going on without
     * lemmas left the trees of the prototypes to be completed
     */
    protected static final int MAXIMUM_NUMBER_OF_BACKTRACKINGS=100;
    /** {@link #nodeToExpand(Node)}: expand the node */
    public static final int EXPAND=0;
    /** {@link #nodeToExpand(Node)}: the node waits */
    public static final int WAIT=1;
    /** {@link #nodeToExpand(Node)}: the node waits, and assertions were added */
    public static final int WAIT_CHANGED=2;
    protected static final Object NO_STATE="no state";
    protected static final Object PROTOTYPE_CREATED="prototype created";
    protected static final Object FOLLOWER_ADDED="follower added";

    protected final AbstractExpansionStrategy m_strategy;
    protected Tableau m_tableau;
    protected ExtensionManager m_extensionManager;
    protected DependencySetFactory m_dependencySetFactory;
    protected ExtensionTable.Retrieval m_labelRetrieval;
    /** true if the permanent ontology and the blocking strategy allow lemmas */
    protected boolean m_lemmasAllowed;
    /** the lemmas of the keys of the prototypes of earlier tests, with the keys */
    protected final Map<Set<AtomicConcept>,AtomicConcept[]> m_lemmasByKey;
    /** the keys found to be unsatisfiable */
    protected final Set<Set<AtomicConcept>> m_unsatisfiableKeys;
    /** for blocking by prototype: the prototypes of the keys in the models of earlier tests */
    protected final Map<Set<AtomicConcept>,StoredPrototype> m_storedPrototypesByKey;
    protected final Map<Set<AtomicConcept>,Prototype> m_prototypesByKey;
    protected final Map<Node,Prototype> m_prototypesByNode;
    protected final Map<Node,NodeState> m_nodeStates;
    protected final TreeSet<Node> m_waitingNodes;
    /** pairs of a prototype and a concept that it got while nodes followed it, to be copied to them */
    protected final ArrayDeque<Object> m_newPrototypeConcepts;
    /** the changes to undo on backtracking, as pairs of a node and its old state or of a prototype and the change */
    protected final List<Object> m_undoLog;
    protected int[] m_undoLogSizeByBranchingPoint;
    protected final Map<Node,DependencySet> m_keyDependencySets;
    protected final List<AtomicConcept> m_conceptsToCopy;
    protected long m_numberOfPrototypes;
    protected long m_numberOfStoredLemmaUses;
    protected long m_numberOfCopies;
    /** true if a waiting node with the label of its prototype is left as it is (see above) */
    protected final boolean m_blockingByPrototype;
    /**
     * the DL-clauses with two or more neighbour variables: for each such variable, its role atoms as pairs of a role
     * and Boolean.TRUE if the centre is the first argument
     */
    protected final List<List<List<Object[]>>> m_multiNeighbourClauses;
    /** true if a DL-clause with two or more neighbours has a role atom between two of them or a neighbour without one */
    protected boolean m_hasUnguardedClause;
    protected ExtensionTable.Retrieval m_fromNodeRetrieval;
    protected ExtensionTable.Retrieval m_toNodeRetrieval;
    protected long m_numberOfNodesBlockedByPrototypes;
    protected int m_numberOfBacktrackingsInTest;
    /** true if the current test is done without lemmas */
    protected boolean m_offInTest;
    /** true if the next test is the current one again, without lemmas */
    protected boolean m_offInNextTest;
    protected long m_numberOfTestsWithoutLemmas;

    /**
     * @param strategy the strategy whose nodes wait
     */
    public LabelLemmas(AbstractExpansionStrategy strategy) {
        this(strategy,false);
    }
    /**
     * @param strategy the strategy whose nodes wait
     * @param blockingByPrototype true if a waiting node with the label of its prototype isn't expanded
     */
    public LabelLemmas(AbstractExpansionStrategy strategy,boolean blockingByPrototype) {
        m_strategy=strategy;
        m_blockingByPrototype=blockingByPrototype;
        m_multiNeighbourClauses=new ArrayList<>();
        m_lemmasByKey=new HashMap<>();
        m_unsatisfiableKeys=new HashSet<>();
        m_storedPrototypesByKey=new HashMap<>();
        m_prototypesByKey=new HashMap<>();
        m_prototypesByNode=new IdentityHashMap<>();
        m_nodeStates=new IdentityHashMap<>();
        m_waitingNodes=new TreeSet<>(AbstractExpansionStrategy.NodeOrder.INSTANCE);
        m_newPrototypeConcepts=new ArrayDeque<>();
        m_undoLog=new ArrayList<>();
        m_undoLogSizeByBranchingPoint=new int[16];
        m_keyDependencySets=new IdentityHashMap<>();
        m_conceptsToCopy=new ArrayList<>();
    }
    /**
     * @param tableau the tableau of the strategy
     * @param exactBlocking true if the blocking strategy is exact
     */
    public void initialize(Tableau tableau,boolean exactBlocking) {
        m_tableau=tableau;
        m_extensionManager=m_tableau.getExtensionManager();
        m_dependencySetFactory=m_tableau.getDependencySetFactory();
        m_labelRetrieval=m_extensionManager.getBinaryExtensionTable().createRetrieval(new boolean[] { false,true },ExtensionTable.View.TOTAL);
        m_lemmasAllowed=exactBlocking && lemmasAllowed(m_tableau.getPermanentDLOntology());
        m_fromNodeRetrieval=m_extensionManager.getTernaryExtensionTable().createRetrieval(new boolean[] { false,true,false },ExtensionTable.View.TOTAL);
        m_toNodeRetrieval=m_extensionManager.getTernaryExtensionTable().createRetrieval(new boolean[] { false,false,true },ExtensionTable.View.TOTAL);
        m_multiNeighbourClauses.clear();
        m_hasUnguardedClause=false;
        if (m_blockingByPrototype)
            for (DLClause dlClause : m_tableau.getPermanentDLOntology().getDLClauses())
                addMultiNeighbourClause(dlClause);
        m_lemmasByKey.clear();
        m_unsatisfiableKeys.clear();
        m_storedPrototypesByKey.clear();
        clear();
    }
    /**
     * @param dlOntology an ontology
     * @return true if the tree of a prototype stays apart from the other nodes with the ontology's clauses
     */
    public static boolean lemmasAllowed(DLOntology dlOntology) {
        if (dlOntology.hasNominals() || !dlOntology.getAllDescriptionGraphs().isEmpty())
            return false;
        for (DLClause dlClause : dlOntology.getDLClauses()) {
            for (int atomIndex=0;atomIndex<dlClause.getHeadLength();atomIndex++)
                if (!atomAllowed(dlClause.getHeadAtom(atomIndex)))
                    return false;
            for (int atomIndex=0;atomIndex<dlClause.getBodyLength();atomIndex++)
                if (!atomAllowed(dlClause.getBodyAtom(atomIndex)))
                    return false;
            if (!isBodyConnected(dlClause))
                return false;
        }
        return true;
    }
    /**
     * The NI rule of an annotated equality (from an at-most restriction) merges into new root nodes only the
     * neighbours of a root node that aren't its children: in the tree of a prototype, there are none.
     */
    protected static boolean atomAllowed(Atom atom) {
        for (int argumentIndex=0;argumentIndex<atom.getArity();argumentIndex++)
            if (atom.getArgument(argumentIndex) instanceof Individual)
                return false;
        return true;
    }
    protected static boolean isBodyConnected(DLClause dlClause) {
        if (dlClause.getBodyLength()<=1)
            return true;
        Set<Variable> connected=new HashSet<>();
        Atom firstAtom=dlClause.getBodyAtom(0);
        for (int argumentIndex=0;argumentIndex<firstAtom.getArity();argumentIndex++)
            if (firstAtom.getArgument(argumentIndex) instanceof Variable)
                connected.add((Variable)firstAtom.getArgument(argumentIndex));
        boolean changed=true;
        while (changed) {
            changed=false;
            for (int atomIndex=1;atomIndex<dlClause.getBodyLength();atomIndex++) {
                Atom atom=dlClause.getBodyAtom(atomIndex);
                boolean touches=false;
                for (int argumentIndex=0;argumentIndex<atom.getArity();argumentIndex++)
                    if (connected.contains(atom.getArgument(argumentIndex)))
                        touches=true;
                if (touches)
                    for (int argumentIndex=0;argumentIndex<atom.getArity();argumentIndex++)
                        if (atom.getArgument(argumentIndex) instanceof Variable && connected.add((Variable)atom.getArgument(argumentIndex)))
                            changed=true;
            }
        }
        for (int atomIndex=0;atomIndex<dlClause.getBodyLength();atomIndex++) {
            Atom atom=dlClause.getBodyAtom(atomIndex);
            for (int argumentIndex=0;argumentIndex<atom.getArity();argumentIndex++)
                if (atom.getArgument(argumentIndex) instanceof Variable && !connected.contains(atom.getArgument(argumentIndex)))
                    return false;
        }
        return true;
    }
    protected void addMultiNeighbourClause(DLClause dlClause) {
        Variable centre=Variable.create("X");
        Map<Variable,List<Object[]>> roleAtomsByNeighbour=new HashMap<>();
        for (int atomIndex=0;atomIndex<dlClause.getBodyLength();atomIndex++) {
            Atom atom=dlClause.getBodyAtom(atomIndex);
            for (int argumentIndex=0;argumentIndex<atom.getArity();argumentIndex++)
                if (atom.getArgument(argumentIndex) instanceof Variable && !centre.equals(atom.getArgument(argumentIndex)) && !roleAtomsByNeighbour.containsKey(atom.getArgument(argumentIndex)))
                    roleAtomsByNeighbour.put((Variable)atom.getArgument(argumentIndex),new ArrayList<>());
        }
        if (roleAtomsByNeighbour.size()<2)
            return;
        for (int atomIndex=0;atomIndex<dlClause.getBodyLength();atomIndex++) {
            Atom atom=dlClause.getBodyAtom(atomIndex);
            if (atom.getDLPredicate() instanceof AtomicRole) {
                if (centre.equals(atom.getArgument(0)) && roleAtomsByNeighbour.containsKey(atom.getArgument(1)))
                    roleAtomsByNeighbour.get(atom.getArgument(1)).add(new Object[] { atom.getDLPredicate(),Boolean.TRUE });
                else if (centre.equals(atom.getArgument(1)) && roleAtomsByNeighbour.containsKey(atom.getArgument(0)))
                    roleAtomsByNeighbour.get(atom.getArgument(0)).add(new Object[] { atom.getDLPredicate(),Boolean.FALSE });
                else if (!atom.getArgument(0).equals(atom.getArgument(1)))
                    m_hasUnguardedClause=true;
            }
        }
        for (List<Object[]> roleAtoms : roleAtomsByNeighbour.values())
            if (roleAtoms.isEmpty())
                m_hasUnguardedClause=true;
        m_multiNeighbourClauses.add(new ArrayList<>(roleAtomsByNeighbour.values()));
    }
    /**
     * @return true if the waiting node's subtree can be a copy of the tree of its prototype, or of the prototype of
     *         its key in the model of an earlier test: same label, and no DL-clause can match one of the node's
     *         own neighbours together with a child of the prototype
     */
    protected boolean blockedByPrototype(Node node,NodeState state) {
        if (state.m_prototype!=null) {
            Node prototypeNode=state.m_prototype.m_node;
            if (!prototypeNode.isActive())
                return false;
            Set<Object> label=label(node);
            if (!label.equals(label(prototypeNode)))
                return false;
            return blockedByPrototype(node,roles(m_fromNodeRetrieval,1,prototypeNode,null),roles(m_toNodeRetrieval,2,prototypeNode,null));
        }
        StoredPrototype storedPrototype=state.m_key==null ? null : m_storedPrototypesByKey.get(state.m_key);
        if (storedPrototype==null || !label(node).equals(storedPrototype.m_label))
            return false;
        return blockedByPrototype(node,storedPrototype.m_toChildren,storedPrototype.m_fromChildren);
    }
    protected boolean blockedByPrototype(Node node,Set<AtomicRole> toChildren,Set<AtomicRole> fromChildren) {
        if (m_hasUnguardedClause)
            return false;
        if (m_multiNeighbourClauses.isEmpty()) {
            m_numberOfNodesBlockedByPrototypes++;
            return true;
        }
        // the node's own neighbours: its parent, and its children if it waits again after it was expanded
        Set<AtomicRole> toNeighbours=roles(m_fromNodeRetrieval,1,node,null);
        Set<AtomicRole> fromNeighbours=roles(m_toNodeRetrieval,2,node,null);
        for (List<List<Object[]>> neighbours : m_multiNeighbourClauses) {
            // with two or more neighbours that all match, one matching an own neighbour and one a child of the
            // prototype are different ones
            boolean allMatch=true;
            boolean ownMatches=false;
            boolean childMatches=false;
            for (List<Object[]> roleAtoms : neighbours) {
                boolean matchesOwn=true;
                boolean matchesChild=true;
                for (Object[] roleAtom : roleAtoms) {
                    boolean fromCentre=roleAtom[1]==Boolean.TRUE;
                    if (!(fromCentre ? toNeighbours : fromNeighbours).contains(roleAtom[0]))
                        matchesOwn=false;
                    if (!(fromCentre ? toChildren : fromChildren).contains(roleAtom[0]))
                        matchesChild=false;
                }
                if (!matchesOwn && !matchesChild)
                    allMatch=false;
                ownMatches|=matchesOwn;
                childMatches|=matchesChild;
            }
            if (allMatch && ownMatches && childMatches)
                return false;
        }
        m_numberOfNodesBlockedByPrototypes++;
        return true;
    }
    /** @return the concepts and data ranges of the node other than owl:Thing */
    protected Set<Object> label(Node node) {
        Set<Object> result=new HashSet<>();
        m_labelRetrieval.getBindingsBuffer()[1]=node;
        m_labelRetrieval.open();
        Object[] tupleBuffer=m_labelRetrieval.getTupleBuffer();
        while (!m_labelRetrieval.afterLast()) {
            if (tupleBuffer[0]!=AtomicConcept.THING)
                result.add(tupleBuffer[0]);
            m_labelRetrieval.next();
        }
        return result;
    }
    /** @return the roles of the edges between the node, at the bound position, and the other node, or any node if null */
    protected Set<AtomicRole> roles(ExtensionTable.Retrieval retrieval,int boundPosition,Node node,Node otherNode) {
        Set<AtomicRole> result=new HashSet<>();
        retrieval.getBindingsBuffer()[boundPosition]=node;
        retrieval.open();
        Object[] tupleBuffer=retrieval.getTupleBuffer();
        while (!retrieval.afterLast()) {
            if (tupleBuffer[0] instanceof AtomicRole && (otherNode==null || tupleBuffer[3-boundPosition]==otherNode))
                result.add((AtomicRole)tupleBuffer[0]);
            retrieval.next();
        }
        return result;
    }
    /** Forgets the prototypes and nodes of the test; the lemmas and unsatisfiable keys are kept. */
    public void clear() {
        m_prototypesByKey.clear();
        m_prototypesByNode.clear();
        m_nodeStates.clear();
        m_waitingNodes.clear();
        m_newPrototypeConcepts.clear();
        m_undoLog.clear();
        m_keyDependencySets.clear();
        m_conceptsToCopy.clear();
        m_numberOfBacktrackingsInTest=0;
        m_offInTest=m_offInNextTest;
        m_offInNextTest=false;
        if (m_labelRetrieval!=null) {
            m_labelRetrieval.clear();
            m_fromNodeRetrieval.clear();
            m_toNodeRetrieval.clear();
        }
    }
    /**
     * @return true if lemmas are used in the current test
     */
    public boolean isActive() {
        return m_lemmasAllowed && !m_offInTest && m_tableau.getAdditionalHyperresolutionManager()==null;
    }
    /**
     * @param node a node
     * @return true if the node waits
     */
    public boolean isWaiting(Node node) {
        NodeState state=m_nodeStates.get(node);
        return !m_offInTest && state!=null && state.m_waiting;
    }
    /**
     * Called when the strategy starts a search for existentials to expand: throws TestWithoutLemmasException if the
     * test backtracked too often, so that the tableau does it again without lemmas.
     */
    public void checkNumberOfBacktrackings() {
        if (m_numberOfBacktrackingsInTest>MAXIMUM_NUMBER_OF_BACKTRACKINGS) {
            m_offInNextTest=true;
            m_numberOfTestsWithoutLemmas++;
            throw new TestWithoutLemmasException();
        }
    }
    /**
     * @return true if nodes wait
     */
    public boolean hasWaitingNodes() {
        return !m_waitingNodes.isEmpty();
    }
    /**
     * Called for an active, unblocked tree node with unprocessed existentials that the strategy is about to expand.
     *
     * @param node the node
     * @return EXPAND, WAIT or WAIT_CHANGED
     */
    public int nodeToExpand(Node node) {
        NodeState state=m_nodeStates.get(node);
        if (state!=null) {
            if (state.m_waiting)
                return WAIT;
            if (state.m_labelSize==node.getNumberOfPositiveAtomicConcepts())
                return EXPAND;
        }
        return follow(node,state==null ? 0 : state.m_rekeys);
    }
    protected int follow(Node node,int rekeys) {
        Set<AtomicConcept> key=atomicConcepts(node);
        if (key.isEmpty()) {
            setState(node,new NodeState(null,false,0,node.getNumberOfPositiveAtomicConcepts()));
            return EXPAND;
        }
        DependencySet keyDependencySet=keyDependencySet(key,node);
        if (m_unsatisfiableKeys.contains(key)) {
            m_extensionManager.setClash(keyDependencySet);
            return WAIT_CHANGED;
        }
        boolean changed=false;
        // a prototype of the test stands for the waiting nodes with blocking by prototype; its lemmas are stored
        Prototype prototype=m_prototypesByKey.get(key);
        AtomicConcept[] lemmas=prototype==null ? m_lemmasByKey.get(key) : null;
        if (lemmas!=null) {
            m_numberOfStoredLemmaUses++;
            for (AtomicConcept concept : lemmas)
                if (m_extensionManager.addConceptAssertion(concept,node,keyDependencySet,true)) {
                    m_numberOfCopies++;
                    changed=true;
                }
            setState(node,new NodeState(null,true,rekeys,node.getNumberOfPositiveAtomicConcepts(),key));
        }
        else {
            if (prototype==null) {
                prototype=createPrototype(node,key);
                changed=true;
            }
            else
                changed=copyLemmas(prototype,node,keyDependencySet);
            setState(node,new NodeState(prototype,true,rekeys,0));
            prototype.m_followers.add(node);
            log(prototype,FOLLOWER_ADDED);
        }
        return changed ? WAIT_CHANGED : WAIT;
    }
    protected Prototype createPrototype(Node node,Set<AtomicConcept> key) {
        m_numberOfPrototypes++;
        DependencySet dependencySet=m_dependencySetFactory.emptySet();
        int level=-1;
        if (!m_tableau.isDeterministic()) {
            // the followers are to have all lemmas when the branching point is pushed: see branchingPointPushed
            copyNewPrototypeConcepts();
            KeyBranchingPoint branchingPoint=new KeyBranchingPoint(m_tableau,this,node,key);
            m_tableau.pushBranchingPoint(branchingPoint);
            level=branchingPoint.getLevel();
            dependencySet=m_dependencySetFactory.addBranchingPoint(dependencySet,level);
        }
        Node prototypeNode=m_tableau.createNewNINode(dependencySet);
        Prototype prototype=new Prototype(key,prototypeNode,level);
        m_prototypesByKey.put(key,prototype);
        m_prototypesByNode.put(prototypeNode,prototype);
        log(prototype,PROTOTYPE_CREATED);
        for (AtomicConcept concept : key)
            m_extensionManager.addConceptAssertion(concept,prototypeNode,dependencySet,true);
        return prototype;
    }
    /** Copies the lemmas that the prototype has so far to the node. */
    protected boolean copyLemmas(Prototype prototype,Node node,DependencySet keyDependencySet) {
        m_conceptsToCopy.clear();
        lemmas(prototype,m_conceptsToCopy);
        boolean changed=false;
        for (AtomicConcept concept : m_conceptsToCopy)
            if (m_extensionManager.addConceptAssertion(concept,node,keyDependencySet,true)) {
                m_numberOfCopies++;
                changed=true;
            }
        m_conceptsToCopy.clear();
        return changed;
    }
    /** Adds the atomic concepts of the prototype that follow from its key to the list. */
    protected void lemmas(Prototype prototype,List<AtomicConcept> concepts) {
        m_labelRetrieval.getBindingsBuffer()[1]=prototype.m_node;
        m_labelRetrieval.open();
        Object[] tupleBuffer=m_labelRetrieval.getTupleBuffer();
        while (!m_labelRetrieval.afterLast()) {
            if (tupleBuffer[0] instanceof AtomicConcept && tupleBuffer[0]!=AtomicConcept.THING && (prototype.m_level<0 || followsFromKey(m_labelRetrieval.getDependencySet(),prototype.m_level)))
                concepts.add((AtomicConcept)tupleBuffer[0]);
            m_labelRetrieval.next();
        }
    }
    protected boolean followsFromKey(DependencySet dependencySet,int level) {
        return dependencySet.isEmpty() || (dependencySet.getMaximumBranchingPoint()==level && m_dependencySetFactory.removeBranchingPoint(dependencySet,level).isEmpty());
    }
    /** @return the atomic concepts of the node other than owl:Thing */
    protected Set<AtomicConcept> atomicConcepts(Node node) {
        Set<AtomicConcept> result=new HashSet<>();
        m_labelRetrieval.getBindingsBuffer()[1]=node;
        m_labelRetrieval.open();
        Object[] tupleBuffer=m_labelRetrieval.getTupleBuffer();
        while (!m_labelRetrieval.afterLast()) {
            if (tupleBuffer[0] instanceof AtomicConcept && tupleBuffer[0]!=AtomicConcept.THING)
                result.add((AtomicConcept)tupleBuffer[0]);
            m_labelRetrieval.next();
        }
        return Collections.unmodifiableSet(result);
    }
    /** @return the union of the dependency sets of the key's concepts at the node, or null if the node lacks one */
    protected DependencySet keyDependencySet(Set<AtomicConcept> key,Node node) {
        DependencySet result=m_dependencySetFactory.emptySet();
        for (AtomicConcept concept : key) {
            if (!m_extensionManager.containsConceptAssertion(concept,node))
                return null;
            DependencySet dependencySet=m_extensionManager.getConceptAssertionDependencySet(concept,node);
            if (dependencySet!=null && !dependencySet.isEmpty())
                result=m_dependencySetFactory.unionWith(result,dependencySet);
        }
        return result;
    }
    /**
     * Called when nothing else is to be done before the existentials are expanded.
     *
     * @return true if the strategy is to copy lemmas
     */
    public boolean copyNewPrototypeConcepts() {
        boolean changed=false;
        while (!m_newPrototypeConcepts.isEmpty()) {
            Prototype prototype=(Prototype)m_newPrototypeConcepts.poll();
            AtomicConcept concept=(AtomicConcept)m_newPrototypeConcepts.poll();
            if (m_prototypesByNode.get(prototype.m_node)!=prototype || !m_extensionManager.containsConceptAssertion(concept,prototype.m_node))
                continue;
            if (prototype.m_level>=0 && !followsFromKey(m_extensionManager.getConceptAssertionDependencySet(concept,prototype.m_node),prototype.m_level))
                continue;
            for (Node follower : prototype.m_followers) {
                NodeState state=m_nodeStates.get(follower);
                if (state!=null && state.m_waiting && state.m_prototype==prototype && follower.isActive()) {
                    DependencySet keyDependencySet=m_keyDependencySets.get(follower);
                    if (keyDependencySet==null) {
                        keyDependencySet=keyDependencySet(prototype.m_key,follower);
                        if (keyDependencySet==null)
                            throw new IllegalStateException("Node "+follower.getNodeID()+" follows a prototype but lacks a concept of its key.");
                        m_keyDependencySets.put(follower,keyDependencySet);
                    }
                    if (m_extensionManager.addConceptAssertion(concept,follower,keyDependencySet,true)) {
                        m_numberOfCopies++;
                        changed=true;
                    }
                }
            }
        }
        // dependency sets are freed on backtracking
        m_keyDependencySets.clear();
        return changed;
    }
    /**
     * Called when the strategy has nothing to expand and no disjunction is waiting: the waiting nodes that need
     * it are expanded or take new keys.
     *
     * @return true if a node stopped waiting
     */
    public boolean releaseWaitingNodes() {
        // the waiting nodes take their disjuncts first: these belong to their labels too
        for (GroundDisjunction groundDisjunction=m_tableau.getFirstUnprocessedGroundDisjunction();groundDisjunction!=null;groundDisjunction=groundDisjunction.getPreviousGroundDisjunction())
            if (!groundDisjunction.isPruned() && !groundDisjunction.isSatisfied(m_tableau))
                return false;
        // the trees of the prototypes are complete and without clash: their lemmas are kept for after backtracking
        storeLemmas();
        boolean released=false;
        for (Node node : new ArrayList<>(m_waitingNodes)) {
            if (!node.isActive() || node.isBlocked() || !node.hasUnprocessedExistentials())
                continue;
            NodeState state=m_nodeStates.get(node);
            if (m_blockingByPrototype && blockedByPrototype(node,state))
                continue;
            int labelSize=node.getNumberOfPositiveAtomicConcepts();
            boolean onlyLemmas;
            if (state.m_prototype==null)
                onlyLemmas=state.m_labelSize==labelSize;
            else {
                m_conceptsToCopy.clear();
                lemmas(state.m_prototype,m_conceptsToCopy);
                onlyLemmas=atomicConcepts(node).equals(new HashSet<>(m_conceptsToCopy));
                m_conceptsToCopy.clear();
            }
            if (onlyLemmas || state.m_rekeys>=MAXIMUM_NUMBER_OF_REKEYS)
                setState(node,new NodeState(null,false,0,labelSize));
            else
                // it got other concepts: it takes a new key
                setState(node,new NodeState(null,false,state.m_rekeys+1,-1));
            m_strategy.nodeReleased(node);
            released=true;
        }
        return released;
    }
    /**
     * @param concept a concept added to the node
     * @param node the node
     */
    public void conceptAdded(Object concept,Node node) {
        if (!m_offInTest && !m_prototypesByNode.isEmpty() && concept instanceof AtomicConcept) {
            Prototype prototype=m_prototypesByNode.get(node);
            if (prototype!=null && !prototype.m_followers.isEmpty()) {
                m_newPrototypeConcepts.add(prototype);
                m_newPrototypeConcepts.add(concept);
            }
        }
    }
    /**
     * @param level the level of the branching point pushed
     */
    public void branchingPointPushed(int level) {
        if (level>=m_undoLogSizeByBranchingPoint.length)
            m_undoLogSizeByBranchingPoint=java.util.Arrays.copyOf(m_undoLogSizeByBranchingPoint,Math.max(level+1,m_undoLogSizeByBranchingPoint.length*3/2));
        m_undoLogSizeByBranchingPoint[level]=m_undoLog.size();
        // the lemmas of the prototypes have been copied to their followers: backtracking to the branching point
        // removes copies and lemmas added after it, and the copies that are kept still have their lemmas
        if (VERIFY && !m_offInTest)
            verifyFollowers();
    }
    /**
     * @param level the level of the branching point backtracked to
     */
    public void backtrack(int level) {
        int size=m_undoLogSizeByBranchingPoint[level];
        for (int index=m_undoLog.size()-2;index>=size;index-=2) {
            Object object=m_undoLog.get(index);
            Object change=m_undoLog.get(index+1);
            if (object instanceof Node)
                restoreState((Node)object,change==NO_STATE ? null : (NodeState)change);
            else {
                Prototype prototype=(Prototype)object;
                if (change==FOLLOWER_ADDED)
                    prototype.m_followers.remove(prototype.m_followers.size()-1);
                else {
                    m_prototypesByKey.remove(prototype.m_key);
                    m_prototypesByNode.remove(prototype.m_node);
                }
            }
        }
        while (m_undoLog.size()>size)
            m_undoLog.remove(m_undoLog.size()-1);
        // backtracking removes the concepts of the prototypes added after the branching point
        m_newPrototypeConcepts.clear();
        m_numberOfBacktrackingsInTest++;
    }
    /**
     * @param node a node destroyed on backtracking
     */
    public void nodeDestroyed(Node node) {
        if (VERIFY && (m_nodeStates.containsKey(node) || m_prototypesByNode.containsKey(node)))
            throw new IllegalStateException("Node "+node.getNodeID()+" is destroyed with a state.");
    }
    /** Checks that no node waits that needs expanding and keeps the lemmas of the prototypes. */
    public void modelFound() {
        for (Node node : m_waitingNodes)
            if (node.isActive() && !node.isBlocked() && m_strategy.hasExistentialToExpand(node) && !(m_blockingByPrototype && blockedByPrototype(node,m_nodeStates.get(node))))
                throw new IllegalStateException("A model was found while node "+node.getNodeID()+" waits with existentials to expand.");
        storeLemmas();
        if (m_blockingByPrototype)
            for (Prototype prototype : m_prototypesByKey.values())
                if (!m_storedPrototypesByKey.containsKey(prototype.m_key) && prototype.m_node.isActive())
                    m_storedPrototypesByKey.put(prototype.m_key,new StoredPrototype(label(prototype.m_node),roles(m_fromNodeRetrieval,1,prototype.m_node,null),roles(m_toNodeRetrieval,2,prototype.m_node,null)));
    }
    /** Keeps the lemmas of the prototypes for later: they follow from the keys whatever the test does next. */
    protected void storeLemmas() {
        for (Prototype prototype : m_prototypesByKey.values())
            if (!m_lemmasByKey.containsKey(prototype.m_key) && prototype.m_node.isActive()) {
                m_conceptsToCopy.clear();
                lemmas(prototype,m_conceptsToCopy);
                m_lemmasByKey.put(prototype.m_key,m_conceptsToCopy.toArray(new AtomicConcept[m_conceptsToCopy.size()]));
                m_conceptsToCopy.clear();
            }
    }
    /**
     * Sets a clash for the node that the branching point's prototype was created for: its key is unsatisfiable.
     */
    protected void keyUnsatisfiable(KeyBranchingPoint branchingPoint,DependencySet clashDependencySet) {
        DependencySet keyDependencySet=keyDependencySet(branchingPoint.m_key,branchingPoint.m_node);
        if (keyDependencySet==null || !branchingPoint.m_node.isActive())
            throw new IllegalStateException("Node "+branchingPoint.m_node.getNodeID()+" lost its key on backtracking.");
        DependencySet otherDependencySet=m_dependencySetFactory.removeBranchingPoint(clashDependencySet,branchingPoint.getLevel());
        if (otherDependencySet.isEmpty())
            m_unsatisfiableKeys.add(branchingPoint.m_key);
        m_extensionManager.setClash(m_dependencySetFactory.unionWith(otherDependencySet,keyDependencySet));
    }
    protected void setState(Node node,NodeState state) {
        NodeState oldState=m_nodeStates.get(node);
        log(node,oldState==null ? NO_STATE : oldState);
        restoreState(node,state);
    }
    protected void restoreState(Node node,NodeState state) {
        if (state==null)
            m_nodeStates.remove(node);
        else
            m_nodeStates.put(node,state);
        if (state!=null && state.m_waiting)
            m_waitingNodes.add(node);
        else if (m_waitingNodes.remove(node))
            // the search for existentials left the node out while it waited
            m_strategy.nodeReleased(node);
    }
    protected void log(Object object,Object change) {
        // a deterministic tableau doesn't backtrack
        if (!m_tableau.isDeterministic()) {
            m_undoLog.add(object);
            m_undoLog.add(change);
        }
    }
    /** Checks that every waiting node has the lemmas of its prototype. */
    protected void verifyFollowers() {
        if (!m_newPrototypeConcepts.isEmpty())
            throw new IllegalStateException("A branching point is pushed before the lemmas are copied.");
        int numberOfWaitingNodes=0;
        for (NodeState state : m_nodeStates.values())
            if (state.m_waiting)
                numberOfWaitingNodes++;
        if (numberOfWaitingNodes!=m_waitingNodes.size())
            throw new IllegalStateException("The waiting nodes don't match the states.");
        Map<Prototype,List<AtomicConcept>> lemmasByPrototype=new IdentityHashMap<>();
        for (Node node : m_waitingNodes) {
            NodeState state=m_nodeStates.get(node);
            if (state==null || !state.m_waiting)
                throw new IllegalStateException("Node "+node.getNodeID()+" waits without a state.");
            Prototype prototype=state.m_prototype;
            if (prototype==null)
                continue;
            if (m_prototypesByKey.get(prototype.m_key)!=prototype || !prototype.m_followers.contains(node))
                throw new IllegalStateException("Node "+node.getNodeID()+" follows a prototype that is gone.");
            if (node.isActive()) {
                for (AtomicConcept concept : prototype.m_key)
                    if (!m_extensionManager.containsConceptAssertion(concept,node))
                        throw new IllegalStateException("Node "+node.getNodeID()+" lacks a concept of its key.");
                List<AtomicConcept> lemmas=lemmasByPrototype.get(prototype);
                if (lemmas==null) {
                    lemmas=new ArrayList<>();
                    lemmas(prototype,lemmas);
                    lemmasByPrototype.put(prototype,lemmas);
                }
                for (AtomicConcept concept : lemmas)
                    if (!m_extensionManager.containsConceptAssertion(concept,node))
                        throw new IllegalStateException("Node "+node.getNodeID()+" lacks the lemma "+concept+".");
            }
        }
    }
    /**
     * @return the lemmas found so far by key: each concept follows from its key
     */
    public Map<Set<AtomicConcept>,AtomicConcept[]> getLemmas() {
        return Collections.unmodifiableMap(m_lemmasByKey);
    }
    /**
     * @return the keys found to be unsatisfiable
     */
    public Set<Set<AtomicConcept>> getUnsatisfiableKeys() {
        return Collections.unmodifiableSet(m_unsatisfiableKeys);
    }
    /**
     * @return the number of prototypes, of uses of stored lemmas and of copied lemmas so far
     */
    public String getStatistics() {
        return "prototypes "+m_numberOfPrototypes+", uses of stored lemmas "+m_numberOfStoredLemmaUses+", copies "+m_numberOfCopies+", stored keys "+m_lemmasByKey.size()+", unsatisfiable keys "+m_unsatisfiableKeys.size()+", tests done again without lemmas "+m_numberOfTestsWithoutLemmas+", blocked by prototypes "+m_numberOfNodesBlockedByPrototypes;
    }

    protected static final class Prototype implements Serializable {
        private static final long serialVersionUID=3462563468208409817L;
        protected final Set<AtomicConcept> m_key;
        protected final Node m_node;
        /** the level of the prototype's branching point, or -1 in a deterministic tableau */
        protected final int m_level;
        /** the nodes that followed it, some of which may follow another prototype or none now */
        protected final List<Node> m_followers;

        protected Prototype(Set<AtomicConcept> key,Node node,int level) {
            m_key=key;
            m_node=node;
            m_level=level;
            m_followers=new ArrayList<>();
        }
    }

    protected static final class NodeState implements Serializable {
        private static final long serialVersionUID=-1817140478113286574L;
        /** the prototype that a waiting node follows, or null if it took stored lemmas */
        protected final Prototype m_prototype;
        protected final boolean m_waiting;
        /** how often the node took a new key */
        protected final int m_rekeys;
        /** the number of positive atomic concepts the node had when it took stored lemmas or stopped waiting */
        protected final int m_labelSize;
        /** the key of a node that took stored lemmas, or null */
        protected final Set<AtomicConcept> m_key;

        protected NodeState(Prototype prototype,boolean waiting,int rekeys,int labelSize) {
            this(prototype,waiting,rekeys,labelSize,null);
        }
        protected NodeState(Prototype prototype,boolean waiting,int rekeys,int labelSize,Set<AtomicConcept> key) {
            m_key=key;
            m_prototype=prototype;
            m_waiting=waiting;
            m_rekeys=rekeys;
            m_labelSize=labelSize;
        }
    }

    /** The label of a prototype in the model of an earlier test, and the roles of the edges to and from its children. */
    protected static final class StoredPrototype implements Serializable {
        private static final long serialVersionUID=2290431513604315264L;
        protected final Set<Object> m_label;
        protected final Set<AtomicRole> m_toChildren;
        protected final Set<AtomicRole> m_fromChildren;

        protected StoredPrototype(Set<Object> label,Set<AtomicRole> toChildren,Set<AtomicRole> fromChildren) {
            m_label=label;
            m_toChildren=toChildren;
            m_fromChildren=fromChildren;
        }
    }

    /** Thrown to make the tableau do the current test again without lemmas. */
    public static class TestWithoutLemmasException extends RuntimeException {
        private static final long serialVersionUID=4618703385392761340L;
    }

    /** The branching point of a prototype: it has nothing to choose, so that a clash that backtracks to it shows that the key is unsatisfiable. */
    protected static final class KeyBranchingPoint extends BranchingPoint {
        private static final long serialVersionUID=8014462713580236069L;
        protected final LabelLemmas m_labelLemmas;
        protected final Node m_node;
        protected final Set<AtomicConcept> m_key;

        protected KeyBranchingPoint(Tableau tableau,LabelLemmas labelLemmas,Node node,Set<AtomicConcept> key) {
            super(tableau);
            m_labelLemmas=labelLemmas;
            m_node=node;
            m_key=key;
        }
        @Override
        public void startNextChoice(Tableau tableau,DependencySet clashDependencySet) {
            m_labelLemmas.keyUnsatisfiable(this,clashDependencySet);
        }
    }
}
