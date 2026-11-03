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

package org.semanticweb.HermiT.hierarchy;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Queue;
import java.util.Set;

import org.semanticweb.HermiT.Prefixes;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.HermiT.graph.Graph;
import org.semanticweb.HermiT.hierarchy.DeterministicClassification.GraphNode;
import org.semanticweb.HermiT.hierarchy.RoleElementManager.RoleElement;
import org.semanticweb.HermiT.model.Atom;
import org.semanticweb.HermiT.model.AtomicConcept;
import org.semanticweb.HermiT.model.AtomicRole;
import org.semanticweb.HermiT.model.DLClause;
import org.semanticweb.HermiT.model.DLOntology;
import org.semanticweb.HermiT.model.DLPredicate;
import org.semanticweb.HermiT.model.Individual;
import org.semanticweb.HermiT.model.Inequality;
import org.semanticweb.HermiT.model.InverseRole;
import org.semanticweb.HermiT.model.Role;
import org.semanticweb.HermiT.monitor.TableauMonitor;
import org.semanticweb.HermiT.tableau.DependencySet;
import org.semanticweb.HermiT.tableau.ExtensionManager;
import org.semanticweb.HermiT.tableau.ExtensionTable;
import org.semanticweb.HermiT.tableau.InterruptFlag;
import org.semanticweb.HermiT.tableau.Node;
import org.semanticweb.HermiT.tableau.NodeType;
import org.semanticweb.HermiT.tableau.ReasoningTaskDescription;
import org.semanticweb.HermiT.tableau.Tableau;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLClassExpression;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLNamedIndividual;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.reasoner.ReasonerProgressMonitor;
/**InstanceManager.*/
public class InstanceManager {
    /**
     * The number of axioms with the concepts for reading off the successors of the properties
     * that aren't simple in one tableau run. Each run builds a model of the whole ABox with them,
     * so with 10,000 the runs took time quadratic in the number of individuals (20,000 pizzas
     * linked to their toppings: 199 seconds for the first query); one run with all of them needs
     * little more memory (14 seconds with a heap of 2 GB).
     */
    public static final int thresholdForAdditionalAxioms=1000000;

    protected final InterruptFlag m_interruptFlag;
    protected final Reasoner m_reasoner;
    protected final TableauMonitor m_tableauMonitor;
    protected final Individual[] m_individuals;
    protected final HashSet<AtomicRole> m_complexRoles;
    protected final Map<AtomicConcept,AtomicConceptElement> m_conceptToElement;
    protected final AtomicConcept m_topConcept;
    protected final AtomicConcept m_bottomConcept;
    protected Hierarchy<AtomicConcept> m_currentConceptHierarchy;
    protected final RoleElementManager m_roleElementManager;
    protected final RoleElement m_topRoleElement;
    protected final RoleElement m_bottomRoleElement;
    protected Hierarchy<RoleElement> m_currentRoleHierarchy;
    protected final boolean m_usesInverseRoles;
    protected final Map<Individual, Node> m_nodesForIndividuals;
    protected final Map<Node,Individual> m_individualsForNodes;
    protected final Map<Node,Set<Node>> m_canonicalNodeToDetMergedNodes;
    protected final Map<Node,Set<Node>> m_canonicalNodeToNonDetMergedNodes;
    protected boolean m_isInconsistent;
    protected boolean m_realizationCompleted;
    protected boolean m_roleRealizationCompleted;
    protected boolean m_usesClassifiedConceptHierarchy;
    protected boolean m_classesInitialised;
    protected boolean m_propertiesInitialised;
    protected boolean m_readingOffFoundPossibleConceptInstance;
    protected boolean m_readingOffFoundPossiblePropertyInstance;
    protected final Map<Individual,Set<Individual>> m_individualToEquivalenceClass;
    /**
     * for each individual whose same individuals aren't known yet, the individuals it may be the
     * same as, including itself: at first those in the same node in the first model, then those
     * also in the same node in the models of the tests made since; the individuals of a set share
     * it, and it always contains whole equivalence classes
     */
    protected Map<Individual,Set<Individual>> m_individualToPossiblySameIndividuals;
    protected final ExtensionTable.Retrieval m_binaryRetrieval0Bound;
    protected final ExtensionTable.Retrieval m_binaryRetrieval1Bound;
    protected final ExtensionTable.Retrieval m_ternaryRetrieval1Bound;
    protected int m_currentIndividualIndex=0;
    /**
     * for each individual, the elements it has been added to as a known or possible instance (it
     * may have been removed since): the search for its types, and the check whether it is known
     * below a concept, go through these instead of the whole hierarchy, which took time
     * quadratic in the number of individuals and concepts
     */
    protected final Map<Individual,Set<AtomicConceptElement>> m_individualToElements=new HashMap<>();
    /**
     * with the system property org.semanticweb.HermiT.verifyTypesIndex, every check that uses
     * {@link #m_individualToElements} is compared with a search of the whole hierarchy
     */
    protected static final boolean VERIFY_TYPES_INDEX=Boolean.getBoolean("org.semanticweb.HermiT.verifyTypesIndex");

    /**
     * @param interruptFlag interruptFlag
     * @param reasoner reasoner
     * @param atomicConceptHierarchy atomicConceptHierarchy
     * @param objectRoleHierarchy objectRoleHierarchy
     */
    public InstanceManager(InterruptFlag interruptFlag,Reasoner reasoner,Hierarchy<AtomicConcept> atomicConceptHierarchy,Hierarchy<Role> objectRoleHierarchy) {
        m_interruptFlag=interruptFlag;
        m_interruptFlag.startTask();
        try {
            m_reasoner=reasoner;
            m_tableauMonitor=m_reasoner.getTableau().getTableauMonitor();
            DLOntology dlo=m_reasoner.getDLOntology();
            m_individuals=new ArrayList<>(dlo.getAllIndividuals()).toArray(new Individual[0]);
            m_complexRoles=new HashSet<>();
            m_individualToEquivalenceClass=new HashMap<>();
            m_nodesForIndividuals=new HashMap<>();
            for (Individual individual : m_individuals) {
                m_nodesForIndividuals.put(individual,null);
                Set<Individual> equivalentIndividuals=new HashSet<>();
                equivalentIndividuals.add(individual);
                m_individualToEquivalenceClass.put(individual, equivalentIndividuals);
                m_interruptFlag.checkInterrupt();
            }
            m_individualsForNodes=new HashMap<>();
            m_canonicalNodeToDetMergedNodes=new HashMap<>();
            m_canonicalNodeToNonDetMergedNodes=new HashMap<>();
            m_individualToPossiblySameIndividuals=null;

            m_topConcept=AtomicConcept.THING;
            m_bottomConcept=AtomicConcept.NOTHING;
            m_conceptToElement=new HashMap<>();
            m_conceptToElement.put(m_topConcept, newElement(m_topConcept, null, null));
            Graph<AtomicConcept> knownConceptSubsumptions=null;
            Set<AtomicConcept> atomicConcepts=null;
            if (atomicConceptHierarchy!=null)
                setToClassifiedConceptHierarchy(atomicConceptHierarchy);
            else {
                knownConceptSubsumptions=new Graph<>();
                atomicConcepts=new HashSet<>();
                atomicConcepts.add(m_topConcept);
                atomicConcepts.add(m_bottomConcept);
                for (AtomicConcept atomicConcept : dlo.getAllAtomicConcepts()) {
                    if (!Prefixes.isInternalIRI(atomicConcept.getIRI())) {
                        atomicConcepts.add(atomicConcept);
                        addKnownConceptSubsumption(knownConceptSubsumptions,atomicConcept,atomicConcept);
                        addKnownConceptSubsumption(knownConceptSubsumptions,atomicConcept,m_topConcept);
                        addKnownConceptSubsumption(knownConceptSubsumptions,m_bottomConcept,atomicConcept);
                    }
                    m_interruptFlag.checkInterrupt();
                }
                addKnownConceptSubsumption(knownConceptSubsumptions,m_bottomConcept,m_bottomConcept);
            }

            m_roleElementManager=new RoleElementManager();
            Graph<Role> knownRoleSubsumptions=null;
            m_topRoleElement=m_roleElementManager.getRoleElement(AtomicRole.TOP_OBJECT_ROLE);
            m_bottomRoleElement=m_roleElementManager.getRoleElement(AtomicRole.BOTTOM_OBJECT_ROLE);
            m_usesInverseRoles=dlo.hasInverseRoles();
            Set<Role> roles=null;
            Set<Role> complexRoles=dlo.getAllComplexObjectRoles();
            if (objectRoleHierarchy!=null) {
                setToClassifiedRoleHierarchy(objectRoleHierarchy);
                for (Role role : complexRoles)
                    if (role instanceof AtomicRole && role!=AtomicRole.TOP_OBJECT_ROLE && role!=AtomicRole.BOTTOM_OBJECT_ROLE)
                        m_complexRoles.add((AtomicRole)role);
            }
            else {
                knownRoleSubsumptions=new Graph<>();
                roles=new HashSet<>();
                roles.add(AtomicRole.TOP_OBJECT_ROLE);
                roles.add(AtomicRole.BOTTOM_OBJECT_ROLE);
                roles.addAll(dlo.getAllAtomicObjectRoles());
                for (Role role : roles) {
                    addKnownRoleSubsumption(knownRoleSubsumptions,role,role);
                    addKnownRoleSubsumption(knownRoleSubsumptions,role,AtomicRole.TOP_OBJECT_ROLE);
                    addKnownRoleSubsumption(knownRoleSubsumptions,AtomicRole.BOTTOM_OBJECT_ROLE,role);
                    if (complexRoles.contains(role) && role instanceof AtomicRole && role!=AtomicRole.TOP_OBJECT_ROLE && role!=AtomicRole.BOTTOM_OBJECT_ROLE)
                        m_complexRoles.add((AtomicRole)role);
                    m_interruptFlag.checkInterrupt();
                }
                addKnownRoleSubsumption(knownRoleSubsumptions,AtomicRole.BOTTOM_OBJECT_ROLE,AtomicRole.BOTTOM_OBJECT_ROLE);
            }
            if (atomicConceptHierarchy==null || objectRoleHierarchy==null) {
                updateKnownSubsumptionsUsingToldSubsumers(dlo.getDLClauses(),knownConceptSubsumptions,atomicConcepts,knownRoleSubsumptions,roles);
            }
            if (atomicConceptHierarchy==null)
                m_currentConceptHierarchy=buildTransitivelyReducedConceptHierarchy(knownConceptSubsumptions);
            if (objectRoleHierarchy==null)
                m_currentRoleHierarchy=buildTransitivelyReducedRoleHierarchy(knownRoleSubsumptions);
            ExtensionManager extensionManager=m_reasoner.getTableau().getExtensionManager();
            m_binaryRetrieval0Bound=extensionManager.getBinaryExtensionTable().createRetrieval(new boolean[] { true, false }, ExtensionTable.View.TOTAL);
            m_binaryRetrieval1Bound=extensionManager.getBinaryExtensionTable().createRetrieval(new boolean[] { false, true }, ExtensionTable.View.TOTAL);
            m_ternaryRetrieval1Bound=extensionManager.getTernaryExtensionTable().createRetrieval(new boolean[] { false,true,false }, ExtensionTable.View.TOTAL);
        }
        finally {
            m_interruptFlag.endTask();
        }
    }
    protected void addKnownConceptSubsumption(Graph<AtomicConcept> knownSubsumptions,AtomicConcept subConcept,AtomicConcept superConcept) {
        knownSubsumptions.addEdge(subConcept,superConcept);
    }
    protected void addKnownRoleSubsumption(Graph<Role> knownSubsumptions,Role subRole,Role superRole) {
        knownSubsumptions.addEdge(subRole,superRole);
        if (m_usesInverseRoles)
            knownSubsumptions.addEdge(subRole.getInverse(),superRole.getInverse());
    }
    protected void updateKnownSubsumptionsUsingToldSubsumers(Collection<DLClause> dlClauses, Graph<AtomicConcept> knownConceptSubsumptions,Set<AtomicConcept> concepts,Graph<Role> knownRoleSubsumptions,Set<Role> roles) {
        boolean requiresConceptSubsumers=knownConceptSubsumptions!=null;
        boolean requiresRoleSubsumers=knownRoleSubsumptions!=null;
        if (requiresConceptSubsumers || requiresRoleSubsumers) {
            for (DLClause dlClause : dlClauses) {
                if (dlClause.getHeadLength()==1 && dlClause.getBodyLength()==1) {
                    DLPredicate headPredicate=dlClause.getHeadAtom(0).getDLPredicate();
                    DLPredicate bodyPredicate=dlClause.getBodyAtom(0).getDLPredicate();
                    if (requiresConceptSubsumers && headPredicate instanceof AtomicConcept && bodyPredicate instanceof AtomicConcept) {
                        AtomicConcept headConcept=(AtomicConcept)headPredicate;
                        AtomicConcept bodyConcept=(AtomicConcept)bodyPredicate;
                        if (concepts.contains(headConcept) && concepts.contains(bodyConcept))
                            addKnownConceptSubsumption(knownConceptSubsumptions,bodyConcept,headConcept);
                    }
                    else if (requiresRoleSubsumers && headPredicate instanceof AtomicRole && bodyPredicate instanceof AtomicRole) {
                        AtomicRole headRole=(AtomicRole)headPredicate;
                        AtomicRole bodyRole=(AtomicRole)bodyPredicate;
                        if (roles.contains(headRole) && roles.contains(bodyRole)) {
                            if (dlClause.getBodyAtom(0).getArgument(0)!=dlClause.getHeadAtom(0).getArgument(0))
                                // r -> s^- and r^- -> s
                                addKnownRoleSubsumption(knownRoleSubsumptions,InverseRole.create(bodyRole),headRole);
                            else
                                // r-> s and r^- -> s^-
                                addKnownRoleSubsumption(knownRoleSubsumptions,bodyRole,headRole);
                        }
                    }
                }
                m_interruptFlag.checkInterrupt();
            }
        }
    }
    protected Hierarchy<AtomicConcept> buildTransitivelyReducedConceptHierarchy(Graph<AtomicConcept> knownSubsumptions) {
        final Map<AtomicConcept,GraphNode<AtomicConcept>> allSubsumers=new HashMap<>();
        for (AtomicConcept element : knownSubsumptions.getElements())
            allSubsumers.put(element,new GraphNode<>(element,knownSubsumptions.getSuccessors(element)));
        m_interruptFlag.checkInterrupt();
        return DeterministicClassification.buildHierarchy(m_topConcept,m_bottomConcept,allSubsumers);
    }
    /**
     * @param atomicConceptHierarchy atomicConceptHierarchy
     */
    public void setToClassifiedConceptHierarchy(Hierarchy<AtomicConcept> atomicConceptHierarchy) {
        if (atomicConceptHierarchy!=m_currentConceptHierarchy) {
            m_currentConceptHierarchy=atomicConceptHierarchy;
            if (m_classesInitialised && m_individuals.length>0) {
                for (HierarchyNode<AtomicConcept> node : m_currentConceptHierarchy.getAllNodesSet()) {
                    if (node.m_representative!=m_bottomConcept) {
                        AtomicConcept representativeConcept=node.getRepresentative();
                        // sets of the elements' kind, sized as before, which the element takes over
                        Set<Individual> known=new AtomicConceptElement.ReportingSet();
                        Set<Individual> possible=null;
                        for (AtomicConcept concept : node.getEquivalentElements()) {
                            if (m_conceptToElement.containsKey(concept)) {
                                AtomicConceptElement element=m_conceptToElement.get(concept);
                                known.addAll(element.m_knownInstances);
                                if (possible==null)
                                    possible=new AtomicConceptElement.ReportingSet(element.m_possibleInstances);
                                else
                                    possible.retainAll(element.m_possibleInstances);
                                m_conceptToElement.remove(concept);
                            }
                        }
                        if (possible!=null)
                            possible.removeAll(known);
                        if (!known.isEmpty()||possible!=null||representativeConcept==m_topConcept)
                            m_conceptToElement.put(representativeConcept, newElement(representativeConcept, known, possible));
                    }
                }
                // clean up known and possibles
                Queue<HierarchyNode<AtomicConcept>> toProcess=new LinkedList<>();
                toProcess.addAll(m_currentConceptHierarchy.m_bottomNode.m_parentNodes);
                while (!toProcess.isEmpty()) {
                    HierarchyNode<AtomicConcept> current=toProcess.remove();
                    AtomicConcept currentConcept=current.getRepresentative();
                    AtomicConceptElement currentElement=m_conceptToElement.get(currentConcept);
                    if (currentElement!=null) {
                        Set<HierarchyNode<AtomicConcept>> ancestors=current.getAncestorNodes();
                        ancestors.remove(current);
                        for (HierarchyNode<AtomicConcept> ancestor : ancestors) {
                            AtomicConcept ancestorConcept=ancestor.getRepresentative();
                            AtomicConceptElement ancestorElement=m_conceptToElement.get(ancestorConcept);
                            if (ancestorElement!=null) {
                                ancestorElement.m_knownInstances.removeAll(currentElement.m_knownInstances);
                                ancestorElement.m_possibleInstances.removeAll(currentElement.m_knownInstances);
                                ancestorElement.m_possibleInstances.removeAll(currentElement.m_possibleInstances);
                            }
                        }
                        for (HierarchyNode<AtomicConcept> parent : current.getParentNodes())
                            if (!toProcess.contains(parent))
                                toProcess.add(parent);
                    }
                    m_interruptFlag.checkInterrupt();
                }
            }
            m_usesClassifiedConceptHierarchy=true;
        }
    }
    protected Hierarchy<RoleElement> buildTransitivelyReducedRoleHierarchy(Graph<Role> knownSubsumptions) {
        final Map<Role,GraphNode<Role>> allSubsumers=new HashMap<>();
        for (Role role : knownSubsumptions.getElements())
            allSubsumers.put(role,new GraphNode<>(role,knownSubsumptions.getSuccessors(role)));
        m_interruptFlag.checkInterrupt();
        return transformRoleHierarchy(DeterministicClassification.buildHierarchy(AtomicRole.TOP_OBJECT_ROLE,AtomicRole.BOTTOM_OBJECT_ROLE,allSubsumers));
    }
    /**
     * Removes the inverses from the given hierarchy and then converts Role hierarchy nodes to RoleElement hierarchy nodes, which can store
     * known and possible instances.
     * @param roleHierarchy roleHierarchy
     * @return a hierarchy containing role element nodes and no inverses
     */
    protected Hierarchy<RoleElement> transformRoleHierarchy(final Hierarchy<Role> roleHierarchy) {
        Hierarchy<AtomicRole> newHierarchy=removeInverses(roleHierarchy);
        Hierarchy.Transformer<Role,RoleElement> transformer=new Hierarchy.Transformer<Role,RoleElement>() {
            @Override
            public RoleElement transform(Role role) {
                m_interruptFlag.checkInterrupt();
                if (!(role instanceof AtomicRole))
                    throw new IllegalArgumentException("Internal error: The instance manager should only use atomic roles, but here we got a hierarchy element for an inverse role:" + role);
                return m_roleElementManager.getRoleElement((AtomicRole)role);
            }
            @Override
            public RoleElement determineRepresentative(Role oldRepresentative,Set<RoleElement> newEquivalentElements) {
                RoleElement representative=transform(oldRepresentative);
                for (RoleElement newEquiv : newEquivalentElements) {
                    if (!newEquiv.equals(representative)) {
                        newEquiv.m_knownRelations.forEach((individual, set)->representative.m_knownRelations.computeIfAbsent(individual, x->new HashSet<>()).addAll(set));
                        newEquiv.m_possibleRelations.forEach((individual, set)->Optional.ofNullable(representative.m_possibleRelations.get(individual)).ifPresent(s->s.retainAll(set)));
                        newEquiv.m_knownRelations.clear();
                        newEquiv.m_possibleRelations.clear();
                    }
                }
                m_interruptFlag.checkInterrupt();
                return representative;
            }
        };
        return newHierarchy.transform(transformer,null);
    }
    protected Hierarchy<AtomicRole> removeInverses(Hierarchy<Role> hierarchy) {
        final Map<AtomicRole,GraphNode<AtomicRole>> allSubsumers=new HashMap<>();
        Set<AtomicRole> toProcess=new HashSet<>();
        Set<AtomicRole> visited=new HashSet<>();
        toProcess.add(m_bottomRoleElement.m_role);
        while (!toProcess.isEmpty()) {
            AtomicRole current=toProcess.iterator().next();
            visited.add(current);
            HierarchyNode<Role> currentNode=hierarchy.getNodeForElement(current);
            Set<AtomicRole> atomicRepresentatives=new HashSet<>();
            findNextHierarchyNodeWithAtomic(atomicRepresentatives, currentNode);
            allSubsumers.put(current,new GraphNode<>(current,atomicRepresentatives));
            toProcess.addAll(atomicRepresentatives);
            toProcess.removeAll(visited);
            m_interruptFlag.checkInterrupt();
        }
        Hierarchy<AtomicRole> newHierarchy=DeterministicClassification.buildHierarchy(m_topRoleElement.m_role,m_bottomRoleElement.m_role,allSubsumers);
        for (AtomicRole element : newHierarchy.m_nodesByElements.keySet()) {
            HierarchyNode<Role> oldNode=hierarchy.getNodeForElement(element);
            HierarchyNode<AtomicRole> newNode=newHierarchy.getNodeForElement(element);
            for (Role equivalent : oldNode.m_equivalentElements) {
                if (equivalent instanceof AtomicRole)
                    newNode.m_equivalentElements.add((AtomicRole)equivalent);
            }
            m_interruptFlag.checkInterrupt();
        }
        return newHierarchy;
    }
    /**
     * @param roleHierarchy roleHierarchy
     */
    public void setToClassifiedRoleHierarchy(final Hierarchy<Role> roleHierarchy) {
        m_currentRoleHierarchy=transformRoleHierarchy(roleHierarchy);
        // clean up known and possibles
        if (m_propertiesInitialised && m_individuals.length>0) {
            Queue<HierarchyNode<RoleElement>> toProcess=new LinkedList<>();
            toProcess.add(m_currentRoleHierarchy.m_bottomNode);
            while (!toProcess.isEmpty()) {
                HierarchyNode<RoleElement> current=toProcess.remove();
                RoleElement currentRepresentative=current.getRepresentative();
                Set<HierarchyNode<RoleElement>> ancestors=current.getAncestorNodes();
                ancestors.remove(current);
                for (HierarchyNode<RoleElement> ancestor : ancestors) {
                    RoleElement ancestorRepresentative=ancestor.m_representative;
                    Map<Individual,Set<Individual>> ancestorKnowRelations=ancestorRepresentative.m_knownRelations;
                    Map<Individual,Set<Individual>> ancestorPossibleRelations=ancestorRepresentative.m_possibleRelations;
                    currentRepresentative.m_knownRelations.forEach((individual, set)->{
                        Set<Individual> successors=ancestorKnowRelations.get(individual);
                        if (successors!=null) {
                            successors.removeAll(set);
                            if (successors.isEmpty())
                                ancestorKnowRelations.remove(individual);
                        }
                        successors=ancestorPossibleRelations.get(individual);
                        if (successors!=null) {
                            successors.removeAll(set);
                            if (successors.isEmpty())
                                ancestorPossibleRelations.remove(individual);
                        }
                    });
                    currentRepresentative.m_possibleRelations.forEach((individual, set)->{
                        Set<Individual> successors=ancestorPossibleRelations.get(individual);
                        if (successors!=null) {
                            successors.removeAll(set);
                            if (successors.isEmpty())
                                ancestorPossibleRelations.remove(individual);
                        }
                    });
                }
                for (HierarchyNode<RoleElement> parent : current.getParentNodes())
                    if (!toProcess.contains(parent))
                        toProcess.add(parent);
                m_interruptFlag.checkInterrupt();
            }
        }
    }
    protected void findNextHierarchyNodeWithAtomic(Set<AtomicRole> atomicRepresentatives, HierarchyNode<Role> current) {
        for (HierarchyNode<Role> successor : current.getParentNodes()) {
            Set<AtomicRole> suitable=new HashSet<>();
            for (Role role : successor.getEquivalentElements()) {
                if (role instanceof AtomicRole)
                    suitable.add((AtomicRole)role);
            }
            if (!suitable.isEmpty())
                atomicRepresentatives.add(suitable.iterator().next());
            else if (successor!=current)
                findNextHierarchyNodeWithAtomic(atomicRepresentatives, successor);
        }
    }
    /**
     * @param factory factory
     * @param monitor monitor
     * @param _completedSteps completedSteps
     * @param steps steps
     * @return axioms
     */
    public OWLAxiom[] getAxiomsForReadingOffCompexProperties(OWLDataFactory factory, ReasonerProgressMonitor monitor, int _completedSteps, int steps) {
        if (!m_complexRoles.isEmpty()) {
            int noAdditionalAxioms=0;
            List<OWLAxiom> additionalAxioms=new ArrayList<>();
            m_interruptFlag.startTask();
            int completedSteps=_completedSteps;
            try {
                for (;m_currentIndividualIndex<m_individuals.length && noAdditionalAxioms < thresholdForAdditionalAxioms;m_currentIndividualIndex++) {
                    Individual ind=m_individuals[m_currentIndividualIndex];
                    completedSteps+=m_complexRoles.size();
                    if (monitor!=null)
                        monitor.reasonerTaskProgressChanged(completedSteps,steps);
                    addAxiomsForReadingOffComplexProperties(factory,ind.getIRI(),additionalAxioms);
                    noAdditionalAxioms+=2*m_complexRoles.size();
                    m_interruptFlag.checkInterrupt();
                }
            } finally {
                m_interruptFlag.endTask();
            }
            OWLAxiom[] additionalAxiomsArray=new OWLAxiom[additionalAxioms.size()];
            return additionalAxioms.toArray(additionalAxiomsArray);
        }
        else {
            m_currentIndividualIndex=m_individuals.length-1;
            return new OWLAxiom[0];
        }
    }
    /**
     * Adds the axioms for reading off the complex property instances of an individual: A_a(a), and
     * A_a implies forall r.A_a^r for each complex role r.
     *
     * @param factory factory
     * @param indIRI the IRI of the individual
     * @param additionalAxioms receives the axioms
     */
    public void addAxiomsForReadingOffComplexProperties(OWLDataFactory factory, String indIRI, List<OWLAxiom> additionalAxioms) {
        OWLClass classForIndividual=factory.getOWLClass(IRI.create("internal:individual-concept#"+indIRI));
        for (AtomicRole objectRole : m_complexRoles) {
            OWLObjectProperty objectProperty=factory.getOWLObjectProperty(IRI.create(objectRole.getIRI()));
            additionalAxioms.add(factory.getOWLClassAssertionAxiom(classForIndividual,factory.getOWLNamedIndividual(IRI.create(indIRI)))); // A_a(a)
            OWLClass classForRoleAndIndividual=factory.getOWLClass(IRI.create("internal:individual-concept#"+objectRole.getIRI()+"#"+indIRI));
            additionalAxioms.add(factory.getOWLSubClassOfAxiom(classForIndividual,factory.getOWLObjectAllValuesFrom(objectProperty,classForRoleAndIndividual))); // A_a implies forall r.A_a^r
        }
    }
    /**
     * The individuals whose axioms getAxiomsForReadingOffCompexProperties would give next, without
     * making the axioms, which are the same for every individual (see addAxiomsForReadingOffComplexProperties).
     *
     * @param monitor monitor
     * @param _completedSteps completedSteps
     * @param steps steps
     * @return the individuals, none if there are no complex roles or all have been read off
     */
    public List<Individual> getIndividualsForReadingOffComplexProperties(ReasonerProgressMonitor monitor, int _completedSteps, int steps) {
        List<Individual> individuals=new ArrayList<>();
        if (!m_complexRoles.isEmpty()) {
            int noAdditionalAxioms=0;
            m_interruptFlag.startTask();
            int completedSteps=_completedSteps;
            try {
                for (;m_currentIndividualIndex<m_individuals.length && noAdditionalAxioms < thresholdForAdditionalAxioms;m_currentIndividualIndex++) {
                    individuals.add(m_individuals[m_currentIndividualIndex]);
                    completedSteps+=m_complexRoles.size();
                    if (monitor!=null)
                        monitor.reasonerTaskProgressChanged(completedSteps,steps);
                    noAdditionalAxioms+=2*m_complexRoles.size();
                    m_interruptFlag.checkInterrupt();
                }
            } finally {
                m_interruptFlag.endTask();
            }
        }
        else
            m_currentIndividualIndex=m_individuals.length-1;
        return individuals;
    }
    /**
     * @param monitor monitor
     * @param completedSteps completedSteps
     * @param steps steps
     */
    public void initializeKnowAndPossibleClassInstances(ReasonerProgressMonitor monitor, int completedSteps, int steps) {
        if (!m_classesInitialised) {
            m_interruptFlag.startTask();
            try {
                initializeIndividualsForNodes();
                if (!m_propertiesInitialised) {
                    // nothing has been read-off yet
                    initializeSameAs();
                }
                readOffClassInstancesByIndividual(monitor, completedSteps, steps);
                if (!m_readingOffFoundPossibleConceptInstance && m_usesClassifiedConceptHierarchy)
                    m_realizationCompleted=true;
                m_classesInitialised=true;
                m_individualsForNodes.clear();
                m_canonicalNodeToDetMergedNodes.clear();
                m_canonicalNodeToNonDetMergedNodes.clear();
            } finally {
                m_interruptFlag.endTask();
            }
        }
    }
    protected int readOffClassInstancesByIndividual(ReasonerProgressMonitor monitor, int completed, int steps) {
        int completedSteps=completed;
        for (Individual ind : m_individuals) {
            Node nodeForIndividual=m_nodesForIndividuals.get(ind);
            // read of concept instances and normal role instances only once, we don't slice that
            boolean hasType=readOffTypes(ind,nodeForIndividual);
            if (!hasType) {
                AtomicConceptElement topElement=m_conceptToElement.get(m_topConcept);
                if (topElement==null) {
                    topElement=newElement(m_topConcept, null, null);
                    m_conceptToElement.put(m_topConcept, topElement);
                }
                topElement.m_knownInstances.add(ind);
            }
            completedSteps++;
            if (monitor!=null)
                monitor.reasonerTaskProgressChanged(completedSteps,steps);
            m_interruptFlag.checkInterrupt();
        }
        return completedSteps;
    }
    /**
     * @param monitor monitor
     * @param startIndividualIndex startIndividualIndex
     * @param completed completedSteps
     * @param steps steps
     * @return completed steps
     */
    public int initializeKnowAndPossiblePropertyInstances(ReasonerProgressMonitor monitor, int startIndividualIndex, int completed, int steps) {
        int completedSteps=completed;
        if (!m_propertiesInitialised) {
            m_interruptFlag.startTask();
            try {
                initializeIndividualsForNodes();
                if (!m_classesInitialised)
                    // nothing has been read-off yet
                    initializeSameAs();
                completedSteps=readOffPropertyInstancesByIndividual(monitor, completedSteps, steps, startIndividualIndex);
                if (m_currentIndividualIndex>=m_individuals.length-1) {
                    // we are done now with everything
                    if (!m_readingOffFoundPossiblePropertyInstance)
                        m_roleRealizationCompleted=true;
                    m_propertiesInitialised=true;
                }
                m_individualsForNodes.clear();
            } finally {
                m_interruptFlag.endTask();
            }
        }
        return completedSteps;
    }
    protected int readOffPropertyInstancesByIndividual(ReasonerProgressMonitor monitor, int completed, int steps, int startIndividualIndex) {
        int completedSteps=completed;
        // first round we go over all individuals
        int endIndex=(startIndividualIndex==0) ? m_individuals.length : m_currentIndividualIndex;
        for (int index=startIndividualIndex;index<endIndex;index++) {
            Individual ind=m_individuals[index];
            Node nodeForIndividual=m_nodesForIndividuals.get(ind);
            if (startIndividualIndex==0) {
                // read of normal role instances only once, we don't slice that
                // if the node was merged, we don't read off anything, this is handled, when we process the canonical node for the merged one
                if (!nodeForIndividual.isMerged())
                    readOffPropertyInstances(nodeForIndividual);
                completedSteps++;
                if (monitor!=null)
                    monitor.reasonerTaskProgressChanged(completedSteps,steps);
            }
            // read-off complex role instances only for the slice for which extra axioms have been added
            if (index<m_currentIndividualIndex)
                completedSteps=readOffComplexRoleSuccessors(ind, monitor, completedSteps, steps);
            m_interruptFlag.checkInterrupt();
        }
        return completedSteps;
    }
    protected void initializeIndividualsForNodes() {
        for (Individual ind : m_individuals) {
            Node node=m_nodesForIndividuals.get(ind);
            m_individualsForNodes.put(node, ind);
            if (node.isMerged()) {
                Node canonicalNode=node.getCanonicalNode();
                if (node.getCanonicalNodeDependencySet()==null) {
                    // deterministically merged
                    Set<Node> merged=m_canonicalNodeToDetMergedNodes.get(canonicalNode);
                    if (merged==null) {
                        merged=new HashSet<>();
                        m_canonicalNodeToDetMergedNodes.put(canonicalNode,merged);
                    }
                    merged.add(node);
                } else {
                    // nondeterministically merged
                    Set<Node> merged=m_canonicalNodeToNonDetMergedNodes.get(canonicalNode);
                    if (merged==null) {
                        merged=new HashSet<>();
                        m_canonicalNodeToNonDetMergedNodes.put(canonicalNode,merged);
                    }
                    merged.add(node);
                }
            }
            m_interruptFlag.checkInterrupt();
        }
    }
    protected void initializeSameAs() {
        // The deterministic merges first, so that the equivalence classes are complete when the
        // nondeterministic merges refer to them. Each equivalence class used to be extended
        // only for one of its members, so the others kept an incomplete class, and the classes
        // were the keys of a map while being changed.
        m_individualToPossiblySameIndividuals=new HashMap<>();
        for (Node node : m_individualsForNodes.keySet()) {
            Node mergedInto=node.getMergedInto();
            if (mergedInto!=null && node.getMergedIntoDependencySet().isEmpty()) {
                Individual individual2=m_individualsForNodes.get(mergedInto);
                if (individual2!=null)
                    mergeEquivalenceClasses(m_individualsForNodes.get(node),individual2);
            }
            m_interruptFlag.checkInterrupt();
        }
        // any two individuals in the same node may be the same, not just each and the one it was
        // merged into: i3 and i8 may both have been merged into i20, and be the same while i20
        // is neither
        Map<Node,Set<Individual>> individualsForCanonicalNodes=new HashMap<>();
        for (Map.Entry<Node,Individual> entry : m_individualsForNodes.entrySet())
            individualsForCanonicalNodes.computeIfAbsent(entry.getKey().getCanonicalNode(),node->new HashSet<>()).add(entry.getValue());
        for (Set<Individual> individuals : individualsForCanonicalNodes.values()) {
            setPossiblySame(individuals);
            m_interruptFlag.checkInterrupt();
        }
    }
    /**
     * @param individual1 individual1
     * @param individual2 individual2
     * @return the merged equivalence class of both, which every member now maps to
     */
    protected Set<Individual> mergeEquivalenceClasses(Individual individual1,Individual individual2) {
        Set<Individual> class1=m_individualToEquivalenceClass.get(individual1);
        Set<Individual> class2=m_individualToEquivalenceClass.get(individual2);
        if (class1!=class2) {
            class1.addAll(class2);
            for (Individual individual : class2)
                m_individualToEquivalenceClass.put(individual,class1);
        }
        return class1;
    }
    protected boolean readOffTypes(Individual ind, Node nodeForIndividual) {
        boolean hasBeenAdded=false;
        m_binaryRetrieval1Bound.getBindingsBuffer()[1]=nodeForIndividual.getCanonicalNode();
        m_binaryRetrieval1Bound.open();
        Object[] tupleBuffer=m_binaryRetrieval1Bound.getTupleBuffer();
        while (!m_binaryRetrieval1Bound.afterLast()) {
            Object predicate=tupleBuffer[0];
            if (predicate instanceof AtomicConcept) {
                AtomicConcept atomicConcept=(AtomicConcept)predicate;
                if (!atomicConcept.equals(m_topConcept) && !Prefixes.isInternalIRI(atomicConcept.getIRI())) {
                    HierarchyNode<AtomicConcept> node=m_currentConceptHierarchy.getNodeForElement(atomicConcept);
                    AtomicConcept representative=node.getRepresentative();
                    AtomicConceptElement element=m_conceptToElement.get(representative);
                    if (element==null) {
                        element=newElement(representative, null, null);
                        m_conceptToElement.put(representative, element);
                    }
                    hasBeenAdded=true;
                    // the type is known only if neither it nor the merges that made the
                    // canonical node the individual's depend on a choice: otherwise it may only
                    // hold in this model, e.g. if the individual was merged with one of several
                    // others it could be
                    if (nodeForIndividual.addCanonicalNodeDependencySet(m_binaryRetrieval1Bound.getDependencySet()).isEmpty())
                        addKnownConceptInstance(node, element, ind);
                    else {
                        addPossibleConceptInstance(node, element, ind);
                        m_readingOffFoundPossibleConceptInstance=true;
                    }
                }
            }
            m_interruptFlag.checkInterrupt();
            m_binaryRetrieval1Bound.next();
        }
        return hasBeenAdded;
    }
    protected void readOffPropertyInstances(Node nodeForIndividual) {
        // nodeForIndividual is always a canonical node
        m_ternaryRetrieval1Bound.getBindingsBuffer()[1]=nodeForIndividual;
        m_ternaryRetrieval1Bound.open();
        Object[] tupleBuffer=m_ternaryRetrieval1Bound.getTupleBuffer();
        while (!m_ternaryRetrieval1Bound.afterLast()) {
            Object roleObject=tupleBuffer[0];
            Node successorNode=((Node)tupleBuffer[2]);
            if (roleObject instanceof AtomicRole && !successorNode.isMerged() && successorNode.getNodeType()==NodeType.NAMED_NODE && m_individualsForNodes.containsKey(successorNode) && successorNode.isActive()) {
                AtomicRole atomicrole=(AtomicRole)roleObject;
                if (!atomicrole.equals(AtomicRole.TOP_OBJECT_ROLE) && m_roleElementManager.m_roleToElement.containsKey(atomicrole)) {
                    // the latter condition ensures that we do not accidentally try and read of something for data properties
                    RoleElement representative=m_currentRoleHierarchy.getNodeForElement(m_roleElementManager.getRoleElement(atomicrole)).getRepresentative();
                    // determine equivalent and possibly equivalent named nodes for the node
                    Set<Node> equivalentToNode=m_canonicalNodeToDetMergedNodes.get(nodeForIndividual);
                    if (equivalentToNode==null)
                        equivalentToNode=new HashSet<>();
                    equivalentToNode.add(nodeForIndividual);
                    Set<Node> possiblyEquivalentToNode=m_canonicalNodeToNonDetMergedNodes.get(nodeForIndividual);
                    if (possiblyEquivalentToNode==null)
                        possiblyEquivalentToNode=new HashSet<>();
                    // determine equivalent and possibly equivalent named nodes for the successor node
                    Set<Node> equivalentToSuccessor=m_canonicalNodeToDetMergedNodes.get(successorNode);
                    if (equivalentToSuccessor==null)
                        equivalentToSuccessor=new HashSet<>();
                    equivalentToSuccessor.add(successorNode);
                    Set<Node> possiblyEquivalentToSuccessor=m_canonicalNodeToNonDetMergedNodes.get(successorNode);
                    if (possiblyEquivalentToSuccessor==null)
                        possiblyEquivalentToSuccessor=new HashSet<>();
                    
                    for (Node sourceNode : equivalentToNode) {
                        Individual sourceIndividual=m_individualsForNodes.get(sourceNode);
                        for (Node targetNode : equivalentToSuccessor) {
                            Individual targetIndividual=m_individualsForNodes.get(targetNode);
                            if (m_ternaryRetrieval1Bound.getDependencySet().isEmpty()) {
                                addKnownRoleInstance(representative, sourceIndividual, targetIndividual);
                            } else {
                                m_readingOffFoundPossiblePropertyInstance=true;
                                addPossibleRoleInstance(representative, sourceIndividual, targetIndividual);
                            }
                        }
                        for (Node targetNode : possiblyEquivalentToSuccessor) {
                            Individual targetIndividual=m_individualsForNodes.get(targetNode);
                            m_readingOffFoundPossiblePropertyInstance=true;
                            addPossibleRoleInstance(representative, sourceIndividual, targetIndividual);
                        }
                    }

                    for (Node sourceNode : new ArrayList<>(possiblyEquivalentToNode)) {
                        Individual sourceIndividual=m_individualsForNodes.get(sourceNode);
                        possiblyEquivalentToSuccessor.addAll(equivalentToSuccessor);
                        for (Node targetNode : possiblyEquivalentToSuccessor) {
                            Individual targetIndividual=m_individualsForNodes.get(targetNode);
                            m_readingOffFoundPossiblePropertyInstance=true;
                            addPossibleRoleInstance(representative, sourceIndividual, targetIndividual);
                        }
                    }
                }
            }
            m_interruptFlag.checkInterrupt();
            m_ternaryRetrieval1Bound.next();
        }
    }
    protected int readOffComplexRoleSuccessors(Individual ind, ReasonerProgressMonitor monitor, int completed, int steps) {
        int completedSteps=completed;
        String indIRI=ind.getIRI();
        AtomicConcept conceptForRole;
        for (AtomicRole atomicRole : m_complexRoles) {
            conceptForRole=AtomicConcept.create("internal:individual-concept#"+atomicRole.getIRI()+"#"+indIRI);
            m_binaryRetrieval0Bound.getBindingsBuffer()[0]=conceptForRole;
            m_binaryRetrieval0Bound.open();
            Object[] tupleBuffer=m_binaryRetrieval0Bound.getTupleBuffer();
            while (!m_binaryRetrieval0Bound.afterLast()) {
                Node node=(Node)tupleBuffer[1];
                if (node.isActive() && node.getNodeType()==NodeType.NAMED_NODE && m_individualsForNodes.containsKey(node)) {
                    RoleElement representative=m_currentRoleHierarchy.getNodeForElement(m_roleElementManager.getRoleElement(atomicRole)).getRepresentative();
                    //Individual successor=m_individualsForNodes.get(node.getCanonicalNode());
                    // determine equivalent and possibly equivalent named nodes for the successor node
                    Set<Node> equivalentToSuccessor=m_canonicalNodeToDetMergedNodes.get(node);
                    if (equivalentToSuccessor==null)
                        equivalentToSuccessor=new HashSet<>();
                    equivalentToSuccessor.add(node);
                    Set<Node> possiblyEquivalentToSuccessor=m_canonicalNodeToNonDetMergedNodes.get(node);
                    if (possiblyEquivalentToSuccessor==null)
                        possiblyEquivalentToSuccessor=new HashSet<>();
                    for (Node targetNode : equivalentToSuccessor) {
                        Individual targetIndividual=m_individualsForNodes.get(targetNode);
                        if (m_binaryRetrieval0Bound.getDependencySet().isEmpty()) {
                            addKnownRoleInstance(representative, ind, targetIndividual);
                        } else {
                            m_readingOffFoundPossiblePropertyInstance=true;
                            addPossibleRoleInstance(representative, ind, targetIndividual);
                        }
                    }
                    for (Node targetNode : possiblyEquivalentToSuccessor) {
                        Individual targetIndividual=m_individualsForNodes.get(targetNode);
                        m_readingOffFoundPossiblePropertyInstance=true;
                        addPossibleRoleInstance(representative, ind, targetIndividual);
                    }
                }
                m_interruptFlag.checkInterrupt();
                m_binaryRetrieval0Bound.next();
            }
            completedSteps++;
            if (monitor!=null)
                monitor.reasonerTaskProgressChanged(completedSteps,steps);
        }
        return completedSteps;
    }
    /**
     * @param concept the concept the element is stored for in {@link #m_conceptToElement}
     * @param known known instances, taken over if a {@link AtomicConceptElement.ReportingSet},
     *        otherwise copied, or null
     * @param possible possible instances, as known
     * @return a new element that records its instances in {@link #m_individualToElements}
     */
    protected AtomicConceptElement newElement(AtomicConcept concept,Set<Individual> known,Set<Individual> possible) {
        return new AtomicConceptElement(concept,known,possible,(individual,element)->m_individualToElements.computeIfAbsent(individual,key->new HashSet<>()).add(element));
    }
    /**
     * @param individual individual
     * @return the nodes of the hierarchy whose representative's element has the individual as a
     *         known or possible instance
     */
    protected List<HierarchyNode<AtomicConcept>> getNodesWithInstance(Individual individual) {
        List<HierarchyNode<AtomicConcept>> result=new ArrayList<>();
        Set<AtomicConceptElement> elements=m_individualToElements.get(individual);
        if (elements!=null) {
            for (Iterator<AtomicConceptElement> iterator=elements.iterator();iterator.hasNext();) {
                AtomicConceptElement element=iterator.next();
                // an element that gets the individual again records it again
                if (!element.isKnown(individual) && !element.isPossible(individual))
                    iterator.remove();
                else if (m_conceptToElement.get(element.getConcept())==element) {
                    HierarchyNode<AtomicConcept> node=m_currentConceptHierarchy.getNodeForElement(element.getConcept());
                    if (node!=null && node.getRepresentative().equals(element.getConcept()))
                        result.add(node);
                }
            }
        }
        if (VERIFY_TYPES_INDEX) {
            Set<HierarchyNode<AtomicConcept>> expected=new HashSet<>();
            for (HierarchyNode<AtomicConcept> node : m_currentConceptHierarchy.getAllNodesSet()) {
                AtomicConceptElement element=m_conceptToElement.get(node.getRepresentative());
                if (element!=null && (element.isKnown(individual) || element.isPossible(individual)))
                    expected.add(node);
            }
            if (!expected.equals(new HashSet<>(result)))
                throw new IllegalStateException("Nodes with instance "+individual+": index "+result+", hierarchy "+expected);
        }
        return result;
    }
    /**
     * @param node node
     * @param ancestor ancestor
     * @return true if ANCESTOR is NODE or one of its ancestors
     */
    protected static boolean isAtOrBelow(HierarchyNode<AtomicConcept> node,HierarchyNode<AtomicConcept> ancestor) {
        if (node==ancestor)
            return true;
        Set<HierarchyNode<AtomicConcept>> visited=new HashSet<>();
        Queue<HierarchyNode<AtomicConcept>> toVisit=new LinkedList<>(node.getParentNodes());
        while (!toVisit.isEmpty()) {
            HierarchyNode<AtomicConcept> current=toVisit.poll();
            if (current==ancestor)
                return true;
            if (visited.add(current))
                toVisit.addAll(current.getParentNodes());
        }
        return false;
    }
    /**
     * @param currentNode node
     * @param instance individual
     * @param orPossible true to look for a possible instance too
     * @return true if the element of CURRENTNODE or of one of its descendants has INSTANCE as a
     *         known instance, or with ORPOSSIBLE as a possible one
     */
    protected boolean isInstanceAtOrBelow(HierarchyNode<AtomicConcept> currentNode,Individual instance,boolean orPossible) {
        boolean result=false;
        for (HierarchyNode<AtomicConcept> node : getNodesWithInstance(instance)) {
            AtomicConceptElement element=m_conceptToElement.get(node.getRepresentative());
            if ((element.isKnown(instance) || (orPossible && element.isPossible(instance))) && isAtOrBelow(node,currentNode)) {
                result=true;
                break;
            }
            m_interruptFlag.checkInterrupt();
        }
        if (VERIFY_TYPES_INDEX) {
            boolean expected=false;
            for (HierarchyNode<AtomicConcept> node : currentNode.getDescendantNodes()) {
                AtomicConceptElement element=m_conceptToElement.get(node.getRepresentative());
                if (element!=null && (element.m_knownInstances.contains(instance) || (orPossible && element.m_possibleInstances.contains(instance))))
                    expected=true;
            }
            if (result!=expected)
                throw new IllegalStateException("Instance "+instance+" at or below "+currentNode+": index "+result+", hierarchy "+expected);
        }
        return result;
    }
    protected void addKnownConceptInstance(HierarchyNode<AtomicConcept> currentNode, AtomicConceptElement element, Individual instance) {
        if (isInstanceAtOrBelow(currentNode,instance,false))
            return;
        element.m_knownInstances.add(instance);
        Set<HierarchyNode<AtomicConcept>> nodes=currentNode.getAncestorNodes();
        nodes.remove(currentNode);
        for (HierarchyNode<AtomicConcept> node : nodes) {
            AtomicConceptElement ancestorElement=m_conceptToElement.get(node.getRepresentative());
            if (ancestorElement!=null) {
                ancestorElement.m_knownInstances.remove(instance);
                ancestorElement.m_possibleInstances.remove(instance);
            }
        }
    }
    protected void addPossibleConceptInstance(HierarchyNode<AtomicConcept> currentNode, AtomicConceptElement element, Individual instance) {
        if (isInstanceAtOrBelow(currentNode,instance,true))
            return;
        element.m_possibleInstances.add(instance);
        Set<HierarchyNode<AtomicConcept>> nodes=currentNode.getAncestorNodes();
        nodes.remove(currentNode);
        for (HierarchyNode<AtomicConcept> node : nodes) {
            AtomicConceptElement ancestorElement=m_conceptToElement.get(node.getRepresentative());
            if (ancestorElement!=null) {
                ancestorElement.m_possibleInstances.remove(instance);
                if (ancestorElement.m_possibleInstances.isEmpty() && ancestorElement.m_knownInstances.isEmpty() && node.getRepresentative()!=m_topConcept)
                    m_conceptToElement.remove(node.getRepresentative());
            }
            m_interruptFlag.checkInterrupt();
        }
    }
    protected void addKnownRoleInstance(RoleElement element, Individual individual1, Individual individual2) {
        if (!element.equals(m_topRoleElement)) {
            HierarchyNode<RoleElement> currentNode=m_currentRoleHierarchy.getNodeForElement(element);
            Set<HierarchyNode<RoleElement>> nodes=currentNode.getDescendantNodes();
            for (HierarchyNode<RoleElement> node : nodes) {
                for (RoleElement descendantElement : node.getEquivalentElements()) {
                    if (descendantElement.isKnown(individual1,individual2))
                        return;
                }
                m_interruptFlag.checkInterrupt();
            }
            element.addKnown(individual1, individual2);
            nodes=currentNode.getAncestorNodes();
            nodes.remove(currentNode);
            for (HierarchyNode<RoleElement> node : nodes) {
                node.getRepresentative().removeKnown(individual1, individual2);
                m_interruptFlag.checkInterrupt();
            }
        }
    }
    protected void addPossibleRoleInstance(RoleElement element, Individual individual1, Individual individual2) {
        if (!element.equals(m_topRoleElement)) {
            HierarchyNode<RoleElement> currentNode=m_currentRoleHierarchy.getNodeForElement(element);
            Set<HierarchyNode<RoleElement>> nodes=currentNode.getDescendantNodes();
            for (HierarchyNode<RoleElement> node : nodes) {
                for (RoleElement descendantElement : node.getEquivalentElements()) {
                    if (descendantElement.isPossible(individual1, individual2))
                        return;
                }
                m_interruptFlag.checkInterrupt();
            }
            element.addPossible(individual1, individual2);
            nodes=currentNode.getAncestorNodes();
            nodes.remove(currentNode);
            for (HierarchyNode<RoleElement> node : nodes) {
                for (RoleElement ancestorElement : node.getEquivalentElements()) {
                    if (ancestorElement.isPossible(individual1,individual2))
                        ancestorElement.removePossible(individual1, individual2);
                }
                m_interruptFlag.checkInterrupt();
            }
        }
    }
    /**
     * Set inconsistent.
     */
    public void setInconsistent() {
        m_isInconsistent=true;
        m_realizationCompleted=true;
        m_roleRealizationCompleted=true;
        m_usesClassifiedConceptHierarchy=true;
        m_currentConceptHierarchy=null;
        m_currentRoleHierarchy=null;
    }
    /**
     * @param monitor monitor
     */
    public void realize(ReasonerProgressMonitor monitor) {
        assert m_usesClassifiedConceptHierarchy;
        if (m_readingOffFoundPossibleConceptInstance && !m_realizationCompleted) {
            if (monitor!=null)
                monitor.reasonerTaskStarted("Computing instances for all classes");
            int numHierarchyNodes=m_currentConceptHierarchy.m_nodesByElements.values().size();
            int currentHierarchyNode=0;
            Queue<HierarchyNode<AtomicConcept>> toProcess=new LinkedList<>();
            Set<HierarchyNode<AtomicConcept>> visited=new HashSet<>();
            toProcess.addAll(m_currentConceptHierarchy.m_bottomNode.m_parentNodes);
            while (!toProcess.isEmpty()) {
                if (monitor!=null)
                    monitor.reasonerTaskProgressChanged(currentHierarchyNode,numHierarchyNodes);
                HierarchyNode<AtomicConcept> current=toProcess.remove();
                visited.add(current);
                currentHierarchyNode++;
                AtomicConcept atomicConcept=current.getRepresentative();
                AtomicConceptElement atomicConceptElement=m_conceptToElement.get(atomicConcept);
                if (atomicConceptElement!=null) {
                    Set<HierarchyNode<AtomicConcept>> parents=current.getParentNodes();
                    for (HierarchyNode<AtomicConcept> parent : parents) {
                        if (!visited.contains(parent) && !toProcess.contains(parent))
                            toProcess.add(parent);
                    }
                    if (atomicConceptElement.hasPossibles()) {
                        Set<Individual> nonInstances=new HashSet<>();
                        // a copy: the model of a test can refute other possible instances, which
                        // moves them to the parents (see isInstance())
                        Set<Individual> possibleInstances=new HashSet<>(atomicConceptElement.getPossibleInstances());
                        for (Individual individual : possibleInstances) {
                            if (!atomicConceptElement.isPossible(individual))
                                continue;
                            if (isInstance(individual, atomicConcept))
                                atomicConceptElement.m_knownInstances.add(individual);
                            else
                                nonInstances.add(individual);
                        }
                        atomicConceptElement.m_possibleInstances.removeAll(possibleInstances);
                        for (HierarchyNode<AtomicConcept> parent : parents) {
                            AtomicConcept parentRepresentative=parent.getRepresentative();
                            AtomicConceptElement parentElement=m_conceptToElement.get(parentRepresentative);
                            if (parentElement==null) {
                                // a set of its own: the parents' possible instances are checked
                                // and cleared one by one, so a shared set lost them for the rest
                                parentElement=newElement(parentRepresentative, null, new AtomicConceptElement.ReportingSet(nonInstances));
                                m_conceptToElement.put(parentRepresentative, parentElement);
                            }
                            else if (parentRepresentative.equals(m_topConcept))
                                m_conceptToElement.get(m_topConcept).m_knownInstances.addAll(nonInstances);
                            else
                                parentElement.addPossibles(nonInstances);
                        }
                    }
                }
                m_interruptFlag.checkInterrupt();
            }
            if (monitor!=null)
                monitor.reasonerTaskStopped();
        }
        m_realizationCompleted=true;
    }
    /**
     * @param monitor monitor
     */
    public void realizeObjectRoles(ReasonerProgressMonitor monitor) {
        if (m_readingOffFoundPossiblePropertyInstance && !m_roleRealizationCompleted) {
            if (monitor!=null)
                monitor.reasonerTaskStarted("Computing instances for all object properties...");
            int numHierarchyNodes=m_currentRoleHierarchy.m_nodesByElements.values().size();
            int currentHierarchyNode=0;
            Queue<HierarchyNode<RoleElement>> toProcess=new LinkedList<>();
            Set<HierarchyNode<RoleElement>> visited=new HashSet<>();
            toProcess.add(m_currentRoleHierarchy.m_bottomNode);
            while (!toProcess.isEmpty()) {
                if (monitor!=null)
                    monitor.reasonerTaskProgressChanged(currentHierarchyNode,numHierarchyNodes);
                HierarchyNode<RoleElement> current=toProcess.remove();
                visited.add(current);
                currentHierarchyNode++;
                RoleElement roleElement=current.getRepresentative();
                Role role=roleElement.getRole();
                Set<HierarchyNode<RoleElement>> parents=current.getParentNodes();
                for (HierarchyNode<RoleElement> parent : parents)
                    if (!toProcess.contains(parent) && !visited.contains(parent))
                        toProcess.add(parent);
                if (roleElement.hasPossibles()) {
                    roleElement.m_possibleRelations.forEach((individual, set)->{
                        Set<Individual> nonInstances=new HashSet<>();
                        for (Individual successor : set) {
                            if (isRoleInstance(role, individual, successor))
                                roleElement.addKnown(individual, successor);
                            else {
                                nonInstances.add(individual);
                            }
                        }
                        for (HierarchyNode<RoleElement> parent : parents) {
                            RoleElement parentRepresentative=parent.getRepresentative();
                            if (!parentRepresentative.equals(m_topRoleElement))
                                parentRepresentative.addPossibles(individual, nonInstances);
                        }
                    });
                    roleElement.m_possibleRelations.clear();
                }
                m_interruptFlag.checkInterrupt();
            }
            if (monitor!=null)
                monitor.reasonerTaskStopped();
        }
        m_roleRealizationCompleted=true;
    }
    /**
     * @param individual individual
     * @param direct direct
     * @return types
     */
    public Set<HierarchyNode<AtomicConcept>> getTypes(Individual individual,boolean direct) {
        if (m_isInconsistent)
            return Collections.singleton(m_currentConceptHierarchy.m_bottomNode);
        Set<HierarchyNode<AtomicConcept>> result=new HashSet<>();
        assert !direct || m_usesClassifiedConceptHierarchy;
        Queue<HierarchyNode<AtomicConcept>> toProcess=new LinkedList<>();
        // the nodes in toProcess, and the nodes that are a type found or above one: checking
        // these with the list and with isDescendantElement, which collects all descendants of a
        // node, took most of the time of realisation, for every individual
        Set<HierarchyNode<AtomicConcept>> queued=new HashSet<>();
        Set<HierarchyNode<AtomicConcept>> aboveResult=new HashSet<>();
        Set<HierarchyNode<AtomicConcept>> visited=new HashSet<>();
        // The search went up from the bottom node through the whole hierarchy, for every
        // individual. It now starts at the nodes that have the individual as a known or possible
        // instance: the others hold no type of it, and a refuted possible type is passed on to the
        // parents, which the search reaches from the node. As from the bottom, nodes below others
        // go first, so that the types found there prune the nodes above them.
        List<HierarchyNode<AtomicConcept>> start=getNodesWithInstance(individual);
        Map<HierarchyNode<AtomicConcept>,Integer> startBelow=new HashMap<>();
        for (HierarchyNode<AtomicConcept> node : start) {
            int below=0;
            for (HierarchyNode<AtomicConcept> other : start)
                if (other!=node && isAtOrBelow(other,node))
                    below++;
            startBelow.put(node,below);
        }
        start.sort(Comparator.comparing(startBelow::get));
        for (HierarchyNode<AtomicConcept> node : start)
            if (queued.add(node))
                toProcess.add(node);
        while (!toProcess.isEmpty()) {
            HierarchyNode<AtomicConcept> current=toProcess.remove();
            queued.remove(current);
            if (aboveResult.contains(current)) {
                visited.add(current);
                current=null;
            }
            if (current!=null) {
                Set<HierarchyNode<AtomicConcept>> parents=current.getParentNodes();
                AtomicConcept atomicConcept=current.getRepresentative();
                AtomicConceptElement atomicConceptElement=m_conceptToElement.get(atomicConcept);
                if (atomicConceptElement!=null && atomicConceptElement.isPossible(individual)) {
                    if (isInstance(individual, atomicConcept)) {
                        atomicConceptElement.setToKnown(individual);
                    }
                    else {
                        for (HierarchyNode<AtomicConcept> parent : parents) {
                            AtomicConcept parentRepresentative=parent.getRepresentative();
                            AtomicConceptElement parentElement=m_conceptToElement.get(parentRepresentative);
                            if (parentElement==null) {
                                parentElement=newElement(parentRepresentative, null, null);
                                m_conceptToElement.put(parentRepresentative,parentElement);
                            }
                            parentElement.addPossible(individual);
                        }
                    }
                }
                if (atomicConceptElement!=null && atomicConceptElement.isKnown(individual)) {
                    Set<HierarchyNode<AtomicConcept>> ancestors=current.getAncestorNodes();
                    if (direct)
                        result.add(current);
                    else
                        result.addAll(ancestors);
                    aboveResult.addAll(ancestors);
                }
                else {
                    for (HierarchyNode<AtomicConcept> parent : parents)
                        if (!queued.contains(parent) && !visited.contains(parent)) {
                            toProcess.add(parent);
                            queued.add(parent);
                        }
                }
            }
        }
        if (direct && result.size()>1) {
            // the search skips a node only if a type found before is below it; on another path,
            // it can reach a node (e.g. owl:Thing) before a type below it, so keep only the lowest
            Set<HierarchyNode<AtomicConcept>> lowest=new HashSet<>(result);
            for (HierarchyNode<AtomicConcept> node : result)
                for (HierarchyNode<AtomicConcept> ancestor : node.getAncestorNodes())
                    if (ancestor!=node)
                        lowest.remove(ancestor);
            return lowest;
        }
        return result;
    }
    /**
     * @param individual individual
     * @param atomicConcept atomicConcept
     * @param direct direct
     * @return true if has type
     */
    public boolean hasType(Individual individual,AtomicConcept atomicConcept,boolean direct) {
        HierarchyNode<AtomicConcept> node=m_currentConceptHierarchy.getNodeForElement(atomicConcept);
        if (node==null)
            return false;
        return hasType(individual, node, direct);
    }
    /**
     * @param individual individual
     * @param node node
     * @param direct direct
     * @return true if has type
     */
    public boolean hasType(Individual individual,HierarchyNode<AtomicConcept> node,boolean direct) {
        assert !direct || m_usesClassifiedConceptHierarchy;
        AtomicConcept representative=node.getRepresentative();
        if (representative==m_bottomConcept)
            return false;
        AtomicConceptElement element=m_conceptToElement.get(representative);
        if ((element!=null && element.isKnown(individual)) || (!direct && node==m_currentConceptHierarchy.m_topNode))
            return true;
        if (element!=null && element.isPossible(individual)) {
            if (isInstance(individual, representative)) {
                element.setToKnown(individual);
                return true;
            }
            else {
                element.m_possibleInstances.remove(individual);
                if (element.m_knownInstances.isEmpty() && element.m_possibleInstances.isEmpty() && representative!=m_topConcept)
                    m_conceptToElement.remove(representative);
                for (HierarchyNode<AtomicConcept> parent : node.getParentNodes()) {
                    AtomicConcept parentConcept=parent.getRepresentative();
                    AtomicConceptElement parentElement=m_conceptToElement.get(parentConcept);
                    if (parentElement==null) {
                        parentElement=newElement(parentConcept, null, null);
                        m_conceptToElement.put(parentConcept, parentElement);
                    }
                    parentElement.addPossible(individual);
                }
            }
        }
        else if (!direct)
            for (HierarchyNode<AtomicConcept> child : node.getChildNodes())
                if (hasType(individual, child, false))
                    return true;
        return false;
    }
    /**
     * @param atomicConcept atomicConcept
     * @param direct direct
     * @return instances
     */
    public Set<Individual> getInstances(AtomicConcept atomicConcept, boolean direct) {
        Set<Individual> result=new HashSet<>();
        HierarchyNode<AtomicConcept> node=m_currentConceptHierarchy.getNodeForElement(atomicConcept);
        if (node==null) return result; // unknown concept
        getInstancesForNode(node,result,direct);
        return result;
    }
    /**
     * @param node node
     * @param direct direct
     * @return instances
     */
    public Set<Individual> getInstances(HierarchyNode<AtomicConcept> node,boolean direct) {
        Set<Individual> result=new HashSet<>();
        HierarchyNode<AtomicConcept> nodeFromCurrentHierarchy=m_currentConceptHierarchy.getNodeForElement(node.m_representative);
        if (nodeFromCurrentHierarchy==null) {
            // complex concept instances
            if (!direct) {
                for (HierarchyNode<AtomicConcept> child : node.getChildNodes()) {
                    getInstancesForNode(child, result, direct);
                }
            }
        }
        else
            getInstancesForNode(nodeFromCurrentHierarchy, result, direct);
        return result;
    }
    protected void getInstancesForNode(HierarchyNode<AtomicConcept> node,Set<Individual> result,boolean direct) {
        assert !direct || m_usesClassifiedConceptHierarchy;
        AtomicConcept representative=node.getRepresentative();
        if (!direct && representative.equals(m_topConcept)) {
            for (Individual individual : m_individuals)
                if (isResultRelevantIndividual(individual))
                    result.add(individual);
            return;
        }
        AtomicConceptElement representativeElement=m_conceptToElement.get(representative);
        if (representativeElement!=null) {
            Set<Individual> possibleInstances=representativeElement.getPossibleInstances();
            if (!possibleInstances.isEmpty()) {
                for (Individual possibleInstance : new HashSet<>(possibleInstances)) {
                    // the model of an earlier test may have refuted it (see isInstance())
                    if (!representativeElement.isPossible(possibleInstance))
                        continue;
                    if (isInstance(possibleInstance, representative))
                        representativeElement.setToKnown(possibleInstance);
                    else {
                        representativeElement.m_possibleInstances.remove(possibleInstance);
                        if (representativeElement.m_knownInstances.isEmpty() && representativeElement.m_possibleInstances.isEmpty() && representative!=m_topConcept)
                            m_conceptToElement.remove(representative);
                        for (HierarchyNode<AtomicConcept> parent : node.getParentNodes()) {
                            AtomicConcept parentConcept=parent.getRepresentative();
                            AtomicConceptElement parentElement=m_conceptToElement.get(parentConcept);
                            if (parentElement==null) {
                                parentElement=newElement(parentConcept, null, null);
                                m_conceptToElement.put(parentConcept, parentElement);
                            }
                            parentElement.addPossible(possibleInstance);
                        }
                    }
                }
            }
            for (Individual individual : representativeElement.getKnownInstances()) {
                if (isResultRelevantIndividual(individual)) {
                    boolean isDirect=true;
                    if (direct) {
                        for (HierarchyNode<AtomicConcept> child : node.getChildNodes()) {
                            if (hasType(individual, child, false)) {
                                isDirect=false;
                                break;
                            }
                        }
                    }
                    if (!direct || isDirect)
                        result.add(individual);
                }
            }
        }
        if (!direct)
            for (HierarchyNode<AtomicConcept> child : node.getChildNodes())
                if (child!=m_currentConceptHierarchy.m_bottomNode)
                    getInstancesForNode(child, result, false);
    }

    /**
     * @param role role
     * @param individual1 individual1
     * @param individual2 individual2
     * @return true if has object role
     */
    public boolean hasObjectRoleRelationship(AtomicRole role, Individual individual1, Individual individual2) {
        RoleElement element=m_roleElementManager.getRoleElement(role);
        HierarchyNode<RoleElement> currentNode=m_currentRoleHierarchy.getNodeForElement(element);
        if (currentNode==null)
            return false;
        return hasObjectRoleRelationship(currentNode, individual1, individual2);
    }
    /**
     * @param node node
     * @param individual1 individual1
     * @param individual2 individual2
     * @return true if has object role
     */
    public boolean hasObjectRoleRelationship(HierarchyNode<RoleElement> node,Individual individual1,Individual individual2) {
        RoleElement representativeElement=node.getRepresentative();
        if (representativeElement.isKnown(individual1, individual2) || representativeElement.equals(m_topRoleElement))
            return true;
        // the sub-properties first: a pair that isn't an instance of one of them becomes a possible
        // instance of this property
        for (HierarchyNode<RoleElement> child : node.getChildNodes())
            if (hasObjectRoleRelationship(child,individual1,individual2))
                return true;
        List<Individual> individuals=Arrays.asList(m_individuals);
        boolean containsUnknown=!individuals.contains(individual1) || !individuals.contains(individual2);
        if (representativeElement.isPossible(individual1,individual2) || containsUnknown) {
            if (isRoleInstance(representativeElement.getRole(),individual1,individual2)) {
                if (!containsUnknown)
                    representativeElement.setToKnown(individual1,individual2);
                return true;
            }
            else
                for (HierarchyNode<RoleElement> parent : node.getParentNodes())
                    parent.getRepresentative().addPossible(individual1,individual2);
        }
        return false;
    }
    /**
     * @param role role
     * @return object property instances
     */
    public Map<Individual,Set<Individual>> getObjectPropertyInstances(AtomicRole role) {
        Map<Individual,Set<Individual>> result=new HashMap<>();
        HierarchyNode<RoleElement> node=m_currentRoleHierarchy.getNodeForElement(m_roleElementManager.getRoleElement(role));
        if (node==null)
            return result;
        getObjectPropertyInstances(node,result);
        return result;
    }
    protected void getObjectPropertyInstances(HierarchyNode<RoleElement> node,Map<Individual,Set<Individual>> result) {
        RoleElement representativeElement=node.getRepresentative();
        if (representativeElement.equals(m_topRoleElement) || m_isInconsistent) {
            Set<Individual> allResultRelevantIndividuals=new HashSet<>();
            for (Individual individual : m_individuals)
                if (isResultRelevantIndividual(individual)) {
                    allResultRelevantIndividuals.add(individual);
                    result.put(individual, allResultRelevantIndividuals);
                }
            return;
        }
        // the sub-properties first, as for the values
        for (HierarchyNode<RoleElement> child : node.getChildNodes())
            getObjectPropertyInstances(child,result);
        Map<Individual,Set<Individual>> possibleInstances=representativeElement.getPossibleRelations();
        for (Individual possibleInstance : new ArrayList<>(possibleInstances.keySet())) {
            for (Individual possibleSuccessor : new ArrayList<>(possibleInstances.get(possibleInstance))) {
                if (isRoleInstance(representativeElement.getRole(),possibleInstance,possibleSuccessor))
                    representativeElement.setToKnown(possibleInstance,possibleSuccessor);
                else
                    for (HierarchyNode<RoleElement> parent : node.getParentNodes())
                        parent.getRepresentative().addPossible(possibleInstance,possibleSuccessor);
            }
        }
        Map<Individual,Set<Individual>> knownInstances=representativeElement.getKnownRelations();
        knownInstances.forEach((instance1, set)->{
            if (isResultRelevantIndividual(instance1)) {
                Set<Individual> successors=result.get(instance1);
                boolean isNew=false;
                if (successors==null) {
                    successors=new HashSet<>();
                    isNew=true;
                }
                for (Individual instance2 : set) {
                    if (isResultRelevantIndividual(instance2)) {
                        successors.add(instance2);
                    }
                }
                if (isNew && !successors.isEmpty())
                    result.put(instance1, successors);
            }
        });
    }
    /**
     * @param role role
     * @param individual individual
     * @return object property values
     */
    public Set<Individual> getObjectPropertyValues(AtomicRole role,Individual individual) {
        Set<Individual> result=new HashSet<>();
        HierarchyNode<RoleElement> node=m_currentRoleHierarchy.getNodeForElement(m_roleElementManager.getRoleElement(role));
        getObjectPropertyValues(node,individual, result);
        return result;
    }
    /**
     * @param role role
     * @param individual individual
     * @return object property subjects
     */
    public Set<Individual> getObjectPropertySubjects(AtomicRole role,Individual individual) {
        Set<Individual> result=new HashSet<>();
        HierarchyNode<RoleElement> node=m_currentRoleHierarchy.getNodeForElement(m_roleElementManager.getRoleElement(role));
        getObjectPropertySubjects(node, individual, result);
        return result;
    }
    protected void getObjectPropertySubjects(HierarchyNode<RoleElement> node, Individual object, Set<Individual> result) {
        RoleElement representativeElement=node.getRepresentative();
        if (representativeElement.equals(m_topRoleElement) || m_isInconsistent) {
            for (Individual ind : m_individuals)
                if (isResultRelevantIndividual(ind))
                    result.add(ind);
            return;
        }
        // the sub-properties first, as for the values
        for (HierarchyNode<RoleElement> child : node.getChildNodes())
            getObjectPropertySubjects(child, object, result);
        Map<Individual,Set<Individual>> relevantRelations=representativeElement.getKnownRelations();
        for (Individual subject : new ArrayList<>(relevantRelations.keySet())) {
            if (isResultRelevantIndividual(subject) && relevantRelations.get(subject).contains(object))
                result.add(subject);
        }
        relevantRelations=representativeElement.getPossibleRelations();
        for (Individual possibleSubject : new ArrayList<>(relevantRelations.keySet())) {
            if (isResultRelevantIndividual(possibleSubject) && relevantRelations.get(possibleSubject).contains(object) && isRoleInstance(representativeElement.getRole(),possibleSubject,object)) {
                representativeElement.setToKnown(possibleSubject,object);
                result.add(possibleSubject);
            }
            else if (relevantRelations.get(possibleSubject).contains(object))
                for (HierarchyNode<RoleElement> parent : node.getParentNodes())
                    parent.getRepresentative().addPossible(possibleSubject,object);
        }
    }
    protected void getObjectPropertyValues(HierarchyNode<RoleElement> node, Individual subject, Set<Individual> result) {
        RoleElement representativeElement=node.getRepresentative();
        if (representativeElement.equals(m_topRoleElement) || m_isInconsistent) {
            for (Individual ind : m_individuals)
                if (isResultRelevantIndividual(ind))
                    result.add(ind);
            return;
        }
        // the sub-properties first: a possible successor that isn't one of a sub-property becomes a
        // possible one of this property, which it then tests too; with this property first, it
        // was only found by the next query
        for (HierarchyNode<RoleElement> child : node.getChildNodes())
            getObjectPropertyValues(child, subject, result);
        Set<Individual> possibleSuccessors=representativeElement.getPossibleRelations().get(subject);
        if (possibleSuccessors!=null) {
            for (Individual possibleSuccessor : new HashSet<>(possibleSuccessors)) {
                if (isRoleInstance(representativeElement.getRole(),subject,possibleSuccessor))
                    representativeElement.setToKnown(subject,possibleSuccessor);
                else
                    for (HierarchyNode<RoleElement> parent : node.getParentNodes())
                        parent.getRepresentative().addPossible(subject,possibleSuccessor);
            }
        }
        Set<Individual> knownSuccessors=representativeElement.getKnownRelations().get(subject);
        if (knownSuccessors!=null) {
            for (Individual successor : knownSuccessors)
                if (isResultRelevantIndividual(successor))
                    result.add(successor);
        }
    }
    /**
     * @param individual individual
     * @return same individuals
     */
    public Set<Individual> getSameAsIndividuals(Individual individual) {
        // test each individual that a member of the class may be the same as; an individual
        // that is, brings its class and the individuals it may be the same as
        // test the individual against one it may be the same as: if it is, their classes merge;
        // if not, the model of the test shows which of them can be different, as they are in
        // different nodes there, which splits the set. So every test makes progress, and a set
        // of n individuals takes less than 2n tests, also for n instances of an enumeration such
        // as {red, green, blue}, whose individuals the first model merges into one node
        Set<Individual> equivalenceClass=m_individualToEquivalenceClass.get(individual);
        Set<Individual> possiblySame=m_individualToPossiblySameIndividuals.get(individual);
        while (possiblySame!=null) {
            Individual other=null;
            for (Individual candidate : possiblySame)
                if (!equivalenceClass.contains(candidate)) {
                    other=candidate;
                    break;
                }
            Map<Individual,Node> nodes=new HashMap<>();
            for (Individual candidate : possiblySame)
                nodes.put(candidate,null);
            if (isSameIndividual(individual,other,nodes)) {
                equivalenceClass=mergeEquivalenceClasses(individual,other);
                setPossiblySame(possiblySame);
            }
            else {
                Map<Node,Set<Individual>> individualsForNodes=new HashMap<>();
                for (Map.Entry<Individual,Node> entry : nodes.entrySet())
                    individualsForNodes.computeIfAbsent(entry.getValue().getCanonicalNode(),node->new HashSet<>()).add(entry.getKey());
                if (individualsForNodes.size()<2)
                    throw new IllegalStateException("The model of "+individual+" != "+other+" has them in the same node.");
                for (Set<Individual> individuals : individualsForNodes.values())
                    setPossiblySame(individuals);
            }
            possiblySame=m_individualToPossiblySameIndividuals.get(individual);
            m_interruptFlag.checkInterrupt();
        }
        return equivalenceClass;
    }
    /**
     * @param individuals individuals that may be the same, whole equivalence classes
     */
    protected void setPossiblySame(Set<Individual> individuals) {
        Set<Individual> equivalenceClass=m_individualToEquivalenceClass.get(individuals.iterator().next());
        boolean known=equivalenceClass.containsAll(individuals);
        for (Individual individual : individuals)
            if (known)
                m_individualToPossiblySameIndividuals.remove(individual);
            else
                m_individualToPossiblySameIndividuals.put(individual,individuals);
    }
    /**
     * @param individual1 individual1
     * @param individual2 individual2
     * @return true if same
     */
    public boolean isSameIndividual(Individual individual1, Individual individual2) {
        return isSameIndividual(individual1,individual2,null);
    }
    /**
     * @param individual1 individual1
     * @param individual2 individual2
     * @param nodesForIndividuals individuals whose nodes are put in, which are those of a model if
     *        the result is false, until the next test
     * @return true if same
     */
    protected boolean isSameIndividual(Individual individual1, Individual individual2, Map<Individual,Node> nodesForIndividuals) {
        return (!m_reasoner.getTableau().isSatisfiable(true,false,Collections.singleton(Atom.create(Inequality.INSTANCE,individual1,individual2)),null,null,null,nodesForIndividuals,new ReasoningTaskDescription(true,"is {0} same as {1}",individual1,individual2)));
    }
    /**
     * @param progressMonitor progressMonitor
     */
    public void computeSameAsEquivalenceClasses(ReasonerProgressMonitor progressMonitor) {
        if (!m_individualToPossiblySameIndividuals.isEmpty()) {
            int steps=m_individualToPossiblySameIndividuals.size();
            if (steps>0 && progressMonitor!=null)
                progressMonitor.reasonerTaskStarted("Precompute same individuals");
            while (!m_individualToPossiblySameIndividuals.isEmpty()) {
                getSameAsIndividuals(m_individualToPossiblySameIndividuals.keySet().iterator().next());
                if (progressMonitor!=null)
                    progressMonitor.reasonerTaskProgressChanged(steps-m_individualToPossiblySameIndividuals.size(), steps);
            }
            if (progressMonitor!=null)
                progressMonitor.reasonerTaskStopped();
        }
    }
    protected boolean isInstance(Individual individual,AtomicConcept atomicConcept) {
        Map<Individual,Node> nodesForIndividuals=new HashMap<>();
        for (Individual ind : m_individuals)
            nodesForIndividuals.put(ind,null);
        // with a dummy dependency, what follows from the assumption doesn't look as if it held in every model
        boolean result = !m_reasoner.getTableau().isSatisfiable(true,false,null,null,null,Collections.singleton(Atom.create(atomicConcept,individual)),nodesForIndividuals,ReasoningTaskDescription.isInstanceOf(atomicConcept,individual));
        if (m_tableauMonitor!=null) {
            if (result)
                m_tableauMonitor.possibleInstanceIsInstance();
            else 
                m_tableauMonitor.possibleInstanceIsNotInstance();
        }
        if (!result)
            refutePossibleInstances(nodesForIndividuals);
        return result;
    }
    /**
     * After a satisfiable test, the tableau is a model: a possible instance of a concept that
     * doesn't have the concept in its label there isn't an instance of it. As after a failed test,
     * it is then a possible instance of the concept's parents, or a known one if the parent holds
     * for it in the model without depending on a choice. Testing every possible instance on its own
     * took most of the time of realisation with many individuals: e.g. 310 tests of the whole ABox,
     * 71 of them positive, for 100 pizzas linked to their toppings. The facts that a test assumes
     * have to depend on the dummy branching point, so that what follows from them doesn't look as if
     * it held in every model.
     *
     * @param nodesForIndividuals the nodes of the individuals in the model
     */
    protected void refutePossibleInstances(Map<Individual,Node> nodesForIndividuals) {
        ExtensionManager extensionManager=m_reasoner.getTableau().getExtensionManager();
        boolean changed=true;
        while (changed) {
            changed=false;
            for (Map.Entry<AtomicConcept,AtomicConceptElement> entry : new ArrayList<>(m_conceptToElement.entrySet())) {
                AtomicConcept concept=entry.getKey();
                AtomicConceptElement element=entry.getValue();
                if (!element.hasPossibles() || concept.equals(m_topConcept))
                    continue;
                HierarchyNode<AtomicConcept> hierarchyNode=m_currentConceptHierarchy.getNodeForElement(concept);
                for (Individual individual : new ArrayList<>(element.getPossibleInstances())) {
                    Node node=nodesForIndividuals.get(individual);
                    if (node==null || extensionManager.containsConceptAssertion(concept,node.getCanonicalNode()))
                        continue;
                    element.m_possibleInstances.remove(individual);
                    for (HierarchyNode<AtomicConcept> parent : hierarchyNode.getParentNodes()) {
                        AtomicConcept parentConcept=parent.getRepresentative();
                        AtomicConceptElement parentElement=m_conceptToElement.computeIfAbsent(parentConcept,key->newElement(key,null,null));
                        if (parentConcept.equals(m_topConcept))
                            parentElement.m_knownInstances.add(individual);
                        else if (parentElement.isKnown(individual))
                            continue;
                        else if (holdsInEveryModel(extensionManager,parentConcept,node)) {
                            parentElement.m_possibleInstances.remove(individual);
                            addKnownConceptInstance(parent,parentElement,individual);
                        }
                        else if (parentElement.addPossible(individual))
                            changed=true;
                    }
                }
            }
        }
    }
    /**
     * @return true if the concept holds for the node in the model without depending on a choice or
     *         an assumption of the test, so that it holds in every model
     */
    protected static boolean holdsInEveryModel(ExtensionManager extensionManager,AtomicConcept concept,Node node) {
        DependencySet dependencySet=extensionManager.getConceptAssertionDependencySet(concept,node.getCanonicalNode());
        return dependencySet!=null && node.addCanonicalNodeDependencySet(dependencySet).isEmpty();
    }
    /**
     * @return the possible types of each individual that has some, with the concepts above and
     *         equivalent to them: the choice that leads to a possible type can be one of a concept
     *         above it, e.g. a pizza that is non-vegetarian has a meat or fish topping, and is then a
     *         meaty pizza if it is a meat topping
     */
    public Map<Individual,Set<AtomicConcept>> getPossibleTypes() {
        Map<Individual,Set<AtomicConcept>> result=new HashMap<>();
        if (!m_readingOffFoundPossibleConceptInstance)
            return result;
        for (Map.Entry<AtomicConcept,AtomicConceptElement> entry : m_conceptToElement.entrySet())
            if (!entry.getKey().equals(m_topConcept) && entry.getValue().hasPossibles()) {
                Set<AtomicConcept> concepts=new HashSet<>();
                for (HierarchyNode<AtomicConcept> node : m_currentConceptHierarchy.getNodeForElement(entry.getKey()).getAncestorNodes())
                    if (!node.getRepresentative().equals(m_topConcept))
                        concepts.addAll(node.getEquivalentElements());
                for (Individual individual : entry.getValue().getPossibleInstances())
                    result.computeIfAbsent(individual,key->new HashSet<>()).addAll(concepts);
            }
        return result;
    }
    /**
     * Uses a model of the ABox that has as few of the possible types as it can: a possible type that
     * it doesn't have is refuted, and one it has without depending on a choice is known. Most choices
     * that make an individual a possible instance can be made the other way; one that can't fails,
     * and the type then holds in every model. With 100 pizzas linked to their toppings, this settled
     * 169 of 261 possible types, all those of the classes that have a definition; the others were
     * tested one by one, on the whole ABox each.
     *
     * @param nodesForIndividuals the nodes of the individuals in the model
     */
    public void useModelAvoidingPossibleTypes(Map<Individual,Node> nodesForIndividuals) {
        ExtensionManager extensionManager=m_reasoner.getTableau().getExtensionManager();
        for (Map.Entry<AtomicConcept,AtomicConceptElement> entry : new ArrayList<>(m_conceptToElement.entrySet())) {
            AtomicConcept concept=entry.getKey();
            AtomicConceptElement element=entry.getValue();
            if (!element.hasPossibles() || concept.equals(m_topConcept))
                continue;
            HierarchyNode<AtomicConcept> hierarchyNode=m_currentConceptHierarchy.getNodeForElement(concept);
            for (Individual individual : new ArrayList<>(element.getPossibleInstances())) {
                Node node=nodesForIndividuals.get(individual);
                if (node==null)
                    continue;
                if (holdsInEveryModel(extensionManager,concept,node)) {
                    element.m_possibleInstances.remove(individual);
                    addKnownConceptInstance(hierarchyNode,element,individual);
                    continue;
                }
                // a concept above it may hold in every model, e.g. a pizza with a meat topping is
                // non-vegetarian, but a meaty pizza only possibly; it stays known if the possible type
                // is refuted, and isn't tested then
                for (HierarchyNode<AtomicConcept> ancestorNode : hierarchyNode.getAncestorNodes()) {
                    AtomicConcept ancestor=ancestorNode.getRepresentative();
                    if (ancestorNode==hierarchyNode || ancestor.equals(m_topConcept))
                        continue;
                    AtomicConceptElement ancestorElement=m_conceptToElement.computeIfAbsent(ancestor,key->newElement(key,null,null));
                    if (!ancestorElement.isKnown(individual) && holdsInEveryModel(extensionManager,ancestor,node))
                        addKnownConceptInstance(ancestorNode,ancestorElement,individual);
                }
            }
        }
        refutePossibleInstances(nodesForIndividuals);
    }
    /**
     * Tests the possible instances of each concept together: if the ABox has a model in which none of
     * them is an instance, none is, and that model refutes other possible types too. Otherwise, the
     * two halves are tested, down to two individuals; single ones are left to be tested on their own.
     * If neither half has such a model either, most of the individuals are likely instances, and
     * halving further would take more tests than testing them one by one, so they are left too.
     * The possible types that the model avoiding them (useModelAvoidingPossibleTypes) has, e.g.
     * because a choice made for another individual leaves no other way, are rarely real types.
     */
    public void testPossibleInstancesTogether() {
        boolean changed=true;
        while (changed) {
            changed=false;
            for (Map.Entry<AtomicConcept,AtomicConceptElement> entry : new ArrayList<>(m_conceptToElement.entrySet())) {
                AtomicConcept concept=entry.getKey();
                AtomicConceptElement element=entry.getValue();
                if (concept.equals(m_topConcept) || element.getPossibleInstances().size()<2)
                    continue;
                List<Individual> individuals=new ArrayList<>(element.getPossibleInstances());
                individuals.sort(Comparator.comparing(Individual::getIRI));
                if (testTogether(concept,element,individuals))
                    changed=true;
            }
        }
    }
    /**
     * @return true if some of the individuals are no longer possible instances
     */
    protected boolean testTogether(AtomicConcept concept,AtomicConceptElement element,List<Individual> individuals) {
        if (testTogetherOnce(concept,element,individuals))
            return true;
        if (individuals.size()<2)
            return false;
        int half=individuals.size()/2;
        List<Individual> firstHalf=new ArrayList<>(individuals.subList(0,half));
        List<Individual> secondHalf=new ArrayList<>(individuals.subList(half,individuals.size()));
        if (testTogetherOnce(concept,element,firstHalf)) {
            testTogether(concept,element,secondHalf);
            return true;
        }
        if (testTogetherOnce(concept,element,secondHalf)) {
            testTogether(concept,element,firstHalf);
            return true;
        }
        return false;
    }
    /**
     * @return true if the ABox has a model in which none of the individuals that are still possible
     *         instances is an instance, which then refutes them
     */
    protected boolean testTogetherOnce(AtomicConcept concept,AtomicConceptElement element,List<Individual> individuals) {
        individuals.removeIf(individual->!element.isPossible(individual));
        if (individuals.size()<2)
            return false;
        Set<Atom> instanceAssertions=new HashSet<>();
        for (Individual individual : individuals)
            instanceAssertions.add(Atom.create(concept,individual));
        Map<Individual,Node> nodesForIndividuals=new HashMap<>();
        for (Individual individual : m_individuals)
            nodesForIndividuals.put(individual,null);
        if (m_reasoner.getTableau().isSatisfiable(true,false,null,null,null,instanceAssertions,nodesForIndividuals,new ReasoningTaskDescription(true,"possible instances of {0} together",concept))) {
            refutePossibleInstances(nodesForIndividuals);
            return true;
        }
        return false;
    }
    protected boolean isRoleInstance(Role role, Individual ind1, Individual ind2) {
        OWLDataFactory factory=m_reasoner.getDataFactory();
        Individual individual1=ind1; 
        Individual individual2=ind2;
        AtomicRole atomicRole;
        if (role instanceof InverseRole) {
            Individual tmp=individual1;
            individual1=individual2;
            individual2=tmp;
            atomicRole=((InverseRole)role).getInverseOf();
        }
        else
            atomicRole=(AtomicRole)role;
        OWLObjectProperty property=factory.getOWLObjectProperty(IRI.create(atomicRole.getIRI()));
        OWLNamedIndividual namedIndividual1=factory.getOWLNamedIndividual(IRI.create(individual1.getIRI()));
        OWLNamedIndividual namedIndividual2=factory.getOWLNamedIndividual(IRI.create(individual2.getIRI()));
        OWLClass pseudoNominal=factory.getOWLClass(IRI.create("internal:pseudo-nominal"));
        OWLClassExpression allNotPseudoNominal=factory.getOWLObjectAllValuesFrom(property,pseudoNominal.getObjectComplementOf());
        OWLAxiom allNotPseudoNominalAssertion=factory.getOWLClassAssertionAxiom(allNotPseudoNominal,namedIndividual1);
        OWLAxiom pseudoNominalAssertion=factory.getOWLClassAssertionAxiom(pseudoNominal,namedIndividual2);
        Tableau tableau=m_reasoner.getTableau(allNotPseudoNominalAssertion,pseudoNominalAssertion);
        boolean result=!tableau.isSatisfiable(true,true,null,null,null,null,null,new ReasoningTaskDescription(true,"is {0} connected to {1} via {2}",individual1,individual2,atomicRole));
        if (m_tableauMonitor!=null) {
            if (result)
                m_tableauMonitor.possibleInstanceIsInstance();
            else 
                m_tableauMonitor.possibleInstanceIsNotInstance();
        }
        return result;
    }
    protected static boolean isResultRelevantIndividual(Individual individual) {
        return !individual.isAnonymous() && !Prefixes.isInternalIRI(individual.getIRI());
    }
    /**
     * @return true if realisation completed
     */
    public boolean realizationCompleted() {
        return m_realizationCompleted;
    }
    /**
     * @return true if object property realisation complete
     */
    public boolean objectPropertyRealizationCompleted() {
        return m_roleRealizationCompleted;
    }
    /**
     * @return true if sameas computed
     */
    public boolean sameAsIndividualsComputed() {
        return m_individualToPossiblySameIndividuals.isEmpty();
    }
    /**
     * @return true if classes initialised
     */
    public boolean areClassesInitialised() {
        return m_classesInitialised;
    }
    /**
     * @return true if proeprties initialised
     */
    public boolean arePropertiesInitialised() {
        return m_propertiesInitialised;
    }
    /**
     * @return current inex
     */
    public int getCurrentIndividualIndex() {
        return m_currentIndividualIndex;
    }
    /**
     * @return nodes for individuals
     */
    public Map<Individual, Node> getNodesForIndividuals() {
        return m_nodesForIndividuals;
    }
}
