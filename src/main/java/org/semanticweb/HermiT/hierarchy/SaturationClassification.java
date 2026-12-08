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
package org.semanticweb.HermiT.hierarchy;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.semanticweb.HermiT.model.AnnotatedEquality;
import org.semanticweb.HermiT.model.AtLeastConcept;
import org.semanticweb.HermiT.model.Atom;
import org.semanticweb.HermiT.model.AtomicConcept;
import org.semanticweb.HermiT.model.AtomicRole;
import org.semanticweb.HermiT.model.DLClause;
import org.semanticweb.HermiT.model.DLOntology;
import org.semanticweb.HermiT.model.DLPredicate;
import org.semanticweb.HermiT.model.Equality;
import org.semanticweb.HermiT.model.InverseRole;
import org.semanticweb.HermiT.model.Role;
import org.semanticweb.HermiT.model.Term;
import org.semanticweb.HermiT.model.Variable;
import org.semanticweb.HermiT.hierarchy.DeterministicClassification.GraphNode;

/**
 * Classifies the atomic concepts of a Horn DL-ontology by saturation (consequence-based reasoning) instead of one
 * tableau test per concept. The DL-clauses must be Horn HT-clauses: a centre variable X, neighbour variables
 * connected to X by role atoms, atomic concepts, existentials with an atomic filler and at-most-one restrictions.
 * <p>
 * A context stands for all the elements of the canonical model that have the same core: the filler concepts of
 * the existential that created them, the roles of the edge from their predecessor, and those concepts of the
 * predecessor that a DL-clause can read through these roles. A context computes its label once, for all such
 * elements; edges lead from a context to the contexts of its successors, and what a successor derives about
 * its predecessor (through an at-most restriction) goes back along the edges. As the label of a context grows,
 * the cores of its successors grow too, and the edges move to the contexts of the new cores. A tableau test
 * builds a tree per test instead, with a node per element: GALEN (ore_ont_9724 of the ORE 2015 corpus) wasn't
 * classified within an hour that way.
 */
public class SaturationClassification {
    protected static final int[] NO_INTS=new int[0];
    /** if true, the reasoner classifies by tableau tests too, and throws an exception if the hierarchies differ */
    public static final boolean VERIFY=Boolean.getBoolean("org.semanticweb.HermiT.verifySaturation");
    protected static final boolean PROGRESS=Boolean.getBoolean("org.semanticweb.HermiT.saturationProgress");
    /** head kinds */
    protected static final int BOTTOM=0;
    protected static final int CONCEPT=1;
    protected static final int EXISTS=2;
    protected static final int EQUAL=3;
    protected static final int NEIGHBOUR_CONCEPT=4;

    /** how a DL-ontology that isn't Horn, or has unsupported DL-clauses, is treated */
    public enum Approximation {
        /** it isn't supported */
        NONE,
        /** the DL-clauses are weakened: the subsumptions found hold */
        LOWER,
        /** the DL-clauses are strengthened: the subsumptions not found don't hold */
        UPPER
    }

    protected final DLOntology m_dlOntology;
    protected final Approximation m_approximation;
    protected final Map<AtomicConcept,Integer> m_conceptIndexes;
    protected final List<AtomicConcept> m_concepts;
    protected final Map<AtomicRole,Integer> m_roleIndexes;
    /** for each role literal (2*role, or 2*role+1 for its inverse), the literals it implies */
    protected final List<int[]> m_roleInclusions;
    protected final Map<Integer,int[]> m_roleClosures;
    protected final List<Clause> m_clauses;
    protected final List<Clause> m_unconditionalClauses;
    protected final List<Integer> m_reflexiveLiterals;
    /** the roles from every element to itself, or null */
    protected int[] m_reflexiveRoles;
    /** true if a merge happened that the saturation doesn't support: the result is incomplete */
    protected boolean m_incomplete;
    protected Clause[][] m_clausesByXConcept;
    protected ClauseVariable[][] m_variablesByYConcept;
    protected ClauseVariable[][] m_variablesByFirstRole;
    protected ClauseVariable[][] m_variablesWithoutConceptsByFirstRole;
    protected boolean[] m_isYConcept;
    protected final Map<IntArrayKey,IntSet> m_relevantPredecessorConcepts;
    protected final Map<ContextKey,Context> m_contexts;
    protected final ArrayDeque<Context> m_queue;
    protected long m_numberOfClauseTries;

    /**
     * @param dlOntology a DL-ontology
     * @throws IllegalArgumentException if the DL-ontology isn't supported
     */
    public SaturationClassification(DLOntology dlOntology) {
        this(dlOntology,Approximation.NONE);
    }
    /**
     * @param dlOntology a DL-ontology
     * @param approximation how DL-clauses that aren't supported are treated
     * @throws IllegalArgumentException if the DL-ontology isn't supported without approximation
     */
    public SaturationClassification(DLOntology dlOntology,Approximation approximation) {
        m_dlOntology=dlOntology;
        m_approximation=approximation;
        m_conceptIndexes=new HashMap<>();
        m_concepts=new ArrayList<>();
        m_roleIndexes=new HashMap<>();
        m_roleInclusions=new ArrayList<>();
        m_roleClosures=new HashMap<>();
        m_clauses=new ArrayList<>();
        m_unconditionalClauses=new ArrayList<>();
        m_reflexiveLiterals=new ArrayList<>();
        m_relevantPredecessorConcepts=new HashMap<>();
        m_contexts=new HashMap<>();
        m_queue=new ArrayDeque<>();
        if (approximation==Approximation.NONE && (dlOntology.hasNominals() || dlOntology.hasDatatypes() || !dlOntology.getAllDescriptionGraphs().isEmpty() || !dlOntology.isHorn()))
            throw new IllegalArgumentException("The ontology has nominals, datatypes, description graphs or disjunctions.");
        conceptIndex(AtomicConcept.THING);
        conceptIndex(AtomicConcept.NOTHING);
        for (AtomicConcept atomicConcept : dlOntology.getAllAtomicConcepts())
            conceptIndex(atomicConcept);
        for (DLClause dlClause : dlOntology.getDLClauses())
            if (approximation==Approximation.NONE)
                compile(dlClause);
            else
                compileApproximation(dlClause);
        buildIndexes();
    }
    /**
     * @param dlOntology a DL-ontology
     * @return true if the DL-ontology can be classified by saturation
     */
    public static boolean isSupported(DLOntology dlOntology) {
        try {
            new SaturationClassification(dlOntology);
            return true;
        }
        catch (IllegalArgumentException e) {
            return false;
        }
    }
    protected int conceptIndex(AtomicConcept atomicConcept) {
        Integer index=m_conceptIndexes.get(atomicConcept);
        if (index==null) {
            index=Integer.valueOf(m_concepts.size());
            m_conceptIndexes.put(atomicConcept,index);
            m_concepts.add(atomicConcept);
        }
        return index.intValue();
    }
    protected int roleLiteral(Role role) {
        if (role instanceof InverseRole)
            return roleLiteral(((InverseRole)role).getInverseOf())^1;
        AtomicRole atomicRole=(AtomicRole)role;
        Integer index=m_roleIndexes.get(atomicRole);
        if (index==null) {
            index=Integer.valueOf(m_roleIndexes.size());
            m_roleIndexes.put(atomicRole,index);
            m_roleInclusions.add(NO_INTS);
            m_roleInclusions.add(NO_INTS);
        }
        return 2*index.intValue();
    }

    // compilation of the DL-clauses

    /**
     * Compiles a weaker (lower approximation) or stronger (upper approximation) Horn DL-clause instead of the
     * given one, if that isn't supported. A weaker DL-clause is no DL-clause, or at-least-one instead of
     * at-least-n; a stronger one has fewer body atoms, one of the disjuncts of the head, or an empty head.
     */
    protected void compileApproximation(DLClause dlClause) {
        try {
            compile(dlClause);
            return;
        }
        catch (@SuppressWarnings("unused") IllegalArgumentException e) {
            // approximated below
        }
        if (m_approximation==Approximation.LOWER)
            return;
        List<Atom> body=new ArrayList<>();
        for (int atomIndex=0;atomIndex<dlClause.getBodyLength();atomIndex++) {
            Atom atom=dlClause.getBodyAtom(atomIndex);
            if ((atom.getDLPredicate() instanceof AtomicConcept || atom.getDLPredicate() instanceof AtomicRole) && allVariables(atom))
                body.add(atom);
        }
        Atom[] bodyAtoms=body.toArray(new Atom[0]);
        for (int headIndex=0;headIndex<dlClause.getHeadLength();headIndex++) {
            Atom head=dlClause.getHeadAtom(headIndex);
            if (head.getDLPredicate() instanceof AnnotatedEquality)
                head=Atom.create(Equality.INSTANCE,head.getArgument(0),head.getArgument(1));
            if (!allVariables(head))
                continue;
            try {
                compile(DLClause.create(new Atom[] { head },bodyAtoms));
                return;
            }
            catch (@SuppressWarnings("unused") IllegalArgumentException e) {
                // the next disjunct
            }
        }
        try {
            compile(DLClause.create(new Atom[0],bodyAtoms));
        }
        catch (@SuppressWarnings("unused") IllegalArgumentException e) {
            // a body that isn't supported: the strongest DL-clause, "everything is unsatisfiable", isn't useful
            throw new IllegalArgumentException("No upper approximation of the DL-clause "+dlClause);
        }
    }
    protected static boolean allVariables(Atom atom) {
        for (int argumentIndex=0;argumentIndex<atom.getArity();argumentIndex++)
            if (!(atom.getArgument(argumentIndex) instanceof Variable))
                return false;
        return true;
    }
    protected static IllegalArgumentException unsupported(DLClause dlClause) {
        return new IllegalArgumentException("Unsupported DL-clause: "+dlClause);
    }
    protected void compile(DLClause dlClause) {
        if (dlClause.getHeadLength()>1)
            throw unsupported(dlClause);
        Variable x=Variable.create("X");
        // a reflexive role: every element is its own neighbour through it
        if (dlClause.getHeadLength()==1 && dlClause.getHeadAtom(0).getDLPredicate() instanceof AtomicRole && x.equals(dlClause.getHeadAtom(0).getArgument(0)) && x.equals(dlClause.getHeadAtom(0).getArgument(1))
            && (dlClause.getBodyLength()==0 || (dlClause.getBodyLength()==1 && dlClause.getBodyAtom(0).getDLPredicate().equals(AtomicConcept.THING)))) {
            int literal=roleLiteral((AtomicRole)dlClause.getHeadAtom(0).getDLPredicate());
            m_reflexiveLiterals.add(Integer.valueOf(literal));
            m_reflexiveLiterals.add(Integer.valueOf(literal^1));
            return;
        }
        // a role inclusion
        if (dlClause.getHeadLength()==1 && dlClause.getHeadAtom(0).getDLPredicate() instanceof AtomicRole) {
            Atom head=dlClause.getHeadAtom(0);
            if (dlClause.getBodyLength()!=1 || !(dlClause.getBodyAtom(0).getDLPredicate() instanceof AtomicRole))
                throw unsupported(dlClause);
            Atom body=dlClause.getBodyAtom(0);
            int bodyLiteral=roleLiteral((AtomicRole)body.getDLPredicate());
            int headLiteral=roleLiteral((AtomicRole)head.getDLPredicate());
            if (body.getArgument(0).equals(head.getArgument(1)) && body.getArgument(1).equals(head.getArgument(0)))
                headLiteral^=1;
            else if (!body.getArgument(0).equals(head.getArgument(0)) || !body.getArgument(1).equals(head.getArgument(1)))
                throw unsupported(dlClause);
            addRoleInclusion(bodyLiteral,headLiteral);
            addRoleInclusion(bodyLiteral^1,headLiteral^1);
            return;
        }
        List<Variable> yVariables=new ArrayList<>();
        List<List<Integer>> yConcepts=new ArrayList<>();
        List<List<Integer>> yRoles=new ArrayList<>();
        List<Integer> xConcepts=new ArrayList<>();
        for (int atomIndex=0;atomIndex<dlClause.getBodyLength();atomIndex++) {
            Atom atom=dlClause.getBodyAtom(atomIndex);
            DLPredicate predicate=atom.getDLPredicate();
            for (int argumentIndex=0;argumentIndex<atom.getArity();argumentIndex++)
                if (!(atom.getArgument(argumentIndex) instanceof Variable))
                    throw unsupported(dlClause);
            if (predicate instanceof AtomicConcept) {
                Variable variable=atom.getArgumentVariable(0);
                int concept=conceptIndex((AtomicConcept)predicate);
                if (variable.equals(x))
                    xConcepts.add(Integer.valueOf(concept));
                else
                    yConcepts.get(yIndex(variable,yVariables,yConcepts,yRoles)).add(Integer.valueOf(concept));
            }
            else if (predicate instanceof AtomicRole) {
                Variable first=atom.getArgumentVariable(0);
                Variable second=atom.getArgumentVariable(1);
                int literal=roleLiteral((AtomicRole)predicate);
                if (first.equals(x) && !second.equals(x))
                    yRoles.get(yIndex(second,yVariables,yConcepts,yRoles)).add(Integer.valueOf(literal));
                else if (second.equals(x) && !first.equals(x))
                    yRoles.get(yIndex(first,yVariables,yConcepts,yRoles)).add(Integer.valueOf(literal^1));
                else
                    throw unsupported(dlClause);
            }
            else
                throw unsupported(dlClause);
        }
        Clause clause=new Clause(dlClause);
        clause.m_xConcepts=toSortedArray(xConcepts);
        clause.m_yVariables=new ClauseVariable[yVariables.size()];
        for (int index=0;index<yVariables.size();index++) {
            if (yRoles.get(index).isEmpty())
                throw unsupported(dlClause);
            clause.m_yVariables[index]=new ClauseVariable(clause,index,toSortedArray(yConcepts.get(index)),toSortedArray(yRoles.get(index)));
        }
        if (dlClause.getHeadLength()==0)
            clause.m_headType=BOTTOM;
        else {
            Atom head=dlClause.getHeadAtom(0);
            DLPredicate predicate=head.getDLPredicate();
            if (predicate instanceof AtomicConcept) {
                clause.m_headConcept=conceptIndex((AtomicConcept)predicate);
                if (x.equals(head.getArgument(0)))
                    clause.m_headType=CONCEPT;
                else {
                    clause.m_headType=NEIGHBOUR_CONCEPT;
                    clause.m_equal1=yVariables.indexOf(head.getArgument(0));
                    if (clause.m_equal1<0)
                        throw unsupported(dlClause);
                }
            }
            else if (predicate instanceof AtLeastConcept) {
                AtLeastConcept atLeast=(AtLeastConcept)predicate;
                if (!x.equals(head.getArgument(0)) || !(atLeast.getToConcept() instanceof AtomicConcept) || atLeast.getNumber()<1)
                    throw unsupported(dlClause);
                // n successors with the same filler can be one, unless at-most restrictions count them; one is
                // weaker than n
                if (atLeast.getNumber()>1 && m_dlOntology.hasAtMostRestrictions() && m_approximation!=Approximation.LOWER)
                    throw unsupported(dlClause);
                clause.m_headType=EXISTS;
                clause.m_headConcept=conceptIndex((AtomicConcept)atLeast.getToConcept());
                clause.m_headRole=roleLiteral(atLeast.getOnRole());
            }
            else if (predicate instanceof AnnotatedEquality || predicate instanceof Equality) {
                if (predicate instanceof AnnotatedEquality && ((AnnotatedEquality)predicate).getCaridnality()!=1)
                    throw unsupported(dlClause);
                int first=yVariables.indexOf(head.getArgument(0));
                int second=yVariables.indexOf(head.getArgument(1));
                if (first<0 || second<0)
                    throw unsupported(dlClause);
                clause.m_headType=EQUAL;
                clause.m_equal1=first;
                clause.m_equal2=second;
            }
            else
                throw unsupported(dlClause);
        }
        m_clauses.add(clause);
    }
    protected static int yIndex(Variable variable,List<Variable> yVariables,List<List<Integer>> yConcepts,List<List<Integer>> yRoles) {
        int index=yVariables.indexOf(variable);
        if (index<0) {
            index=yVariables.size();
            yVariables.add(variable);
            yConcepts.add(new ArrayList<>());
            yRoles.add(new ArrayList<>());
        }
        return index;
    }
    protected void addRoleInclusion(int bodyLiteral,int headLiteral) {
        int[] heads=m_roleInclusions.get(bodyLiteral);
        for (int head : heads)
            if (head==headLiteral)
                return;
        int[] newHeads=Arrays.copyOf(heads,heads.length+1);
        newHeads[heads.length]=headLiteral;
        m_roleInclusions.set(bodyLiteral,newHeads);
    }
    protected static int[] toSortedArray(java.util.Collection<Integer> integers) {
        int[] result=new int[integers.size()];
        int index=0;
        for (Integer integer : integers)
            result[index++]=integer.intValue();
        Arrays.sort(result);
        return dedup(result);
    }
    protected static int[] dedup(int[] sorted) {
        int length=0;
        for (int index=0;index<sorted.length;index++)
            if (length==0 || sorted[length-1]!=sorted[index])
                sorted[length++]=sorted[index];
        return length==sorted.length ? sorted : Arrays.copyOf(sorted,length);
    }
    @SuppressWarnings("unchecked")
    protected void buildIndexes() {
        int numberOfConcepts=m_concepts.size();
        int numberOfLiterals=m_roleInclusions.size();
        m_reflexiveRoles=m_reflexiveLiterals.isEmpty() ? null : roleClosure(toSortedArray(m_reflexiveLiterals));
        List<Clause>[] byXConcept=new List[numberOfConcepts];
        List<ClauseVariable>[] byYConcept=new List[numberOfConcepts];
        List<ClauseVariable>[] byFirstRole=new List[numberOfLiterals];
        List<ClauseVariable>[] withoutConceptsByFirstRole=new List[numberOfLiterals];
        m_isYConcept=new boolean[numberOfConcepts];
        for (Clause clause : m_clauses) {
            if (clause.m_xConcepts.length==0 && clause.m_yVariables.length==0)
                m_unconditionalClauses.add(clause);
            for (int concept : clause.m_xConcepts)
                add(byXConcept,concept,clause);
            for (ClauseVariable variable : clause.m_yVariables) {
                for (int concept : variable.m_concepts) {
                    add(byYConcept,concept,variable);
                    m_isYConcept[concept]=true;
                }
                add(byFirstRole,variable.m_roles[0],variable);
                if (variable.m_concepts.length==0)
                    add(withoutConceptsByFirstRole,variable.m_roles[0],variable);
            }
        }
        m_clausesByXConcept=new Clause[numberOfConcepts][];
        m_variablesByYConcept=new ClauseVariable[numberOfConcepts][];
        m_variablesByFirstRole=new ClauseVariable[numberOfLiterals][];
        m_variablesWithoutConceptsByFirstRole=new ClauseVariable[numberOfLiterals][];
        for (int index=0;index<numberOfConcepts;index++) {
            m_clausesByXConcept[index]=byXConcept[index]==null ? new Clause[0] : byXConcept[index].toArray(new Clause[0]);
            m_variablesByYConcept[index]=byYConcept[index]==null ? new ClauseVariable[0] : byYConcept[index].toArray(new ClauseVariable[0]);
        }
        for (int index=0;index<numberOfLiterals;index++)
        {
            m_variablesByFirstRole[index]=byFirstRole[index]==null ? new ClauseVariable[0] : byFirstRole[index].toArray(new ClauseVariable[0]);
            m_variablesWithoutConceptsByFirstRole[index]=withoutConceptsByFirstRole[index]==null ? new ClauseVariable[0] : withoutConceptsByFirstRole[index].toArray(new ClauseVariable[0]);
        }
    }
    protected static <T> void add(List<T>[] lists,int index,T element) {
        if (lists[index]==null)
            lists[index]=new ArrayList<>();
        lists[index].add(element);
    }
    /** @return the role literals and those they imply, sorted */
    protected int[] roleClosure(int[] literals) {
        IntSet closure=new IntSet();
        ArrayDeque<Integer> toVisit=new ArrayDeque<>();
        for (int literal : literals)
            if (closure.add(literal))
                toVisit.add(Integer.valueOf(literal));
        while (!toVisit.isEmpty()) {
            int literal=toVisit.poll().intValue();
            for (int implied : m_roleInclusions.get(literal))
                if (closure.add(implied))
                    toVisit.add(Integer.valueOf(implied));
        }
        int[] result=closure.toArray();
        Arrays.sort(result);
        return result;
    }
    protected int[] roleClosure(int literal) {
        int[] closure=m_roleClosures.get(Integer.valueOf(literal));
        if (closure==null) {
            closure=roleClosure(new int[] { literal });
            m_roleClosures.put(Integer.valueOf(literal),closure);
        }
        return closure;
    }
    /**
     * @param predecessorRoles the roles from an element to its predecessor, sorted
     * @return the concepts of the predecessor that a DL-clause can read through these roles
     */
    protected IntSet relevantPredecessorConcepts(int[] predecessorRoles) {
        IntArrayKey key=new IntArrayKey(predecessorRoles);
        IntSet relevant=m_relevantPredecessorConcepts.get(key);
        if (relevant==null) {
            relevant=new IntSet();
            for (int literal : predecessorRoles)
                for (ClauseVariable variable : m_variablesByFirstRole[literal])
                    if (containsAll(predecessorRoles,variable.m_roles))
                        for (int concept : variable.m_concepts)
                            relevant.add(concept);
            m_relevantPredecessorConcepts.put(key,relevant);
        }
        return relevant;
    }
    protected static boolean containsAll(int[] sorted,int[] sortedSubset) {
        int index=0;
        for (int element : sortedSubset) {
            while (index<sorted.length && sorted[index]<element)
                index++;
            if (index==sorted.length || sorted[index]!=element)
                return false;
        }
        return true;
    }
    protected static int[] union(int[] first,int[] second) {
        int[] result=Arrays.copyOf(first,first.length+second.length);
        System.arraycopy(second,0,result,first.length,second.length);
        Arrays.sort(result);
        return dedup(result);
    }
    protected static int[] inverse(int[] literals) {
        int[] result=new int[literals.length];
        for (int index=0;index<literals.length;index++)
            result[index]=literals[index]^1;
        Arrays.sort(result);
        return result;
    }

    // saturation

    /**
     * Saturates the contexts of the given concepts.
     *
     * @param concepts the concepts
     */
    public void saturate(Set<AtomicConcept> concepts) {
        for (AtomicConcept concept : concepts)
            getContext(new int[] { conceptIndex(concept) },null,NO_INTS);
        run();
    }
    /**
     * @param concept an atomic concept
     * @return the atomic concepts that subsume it, or null if it is unsatisfiable
     */
    public Set<AtomicConcept> getSubsumers(AtomicConcept concept) {
        Context context=getContext(new int[] { conceptIndex(concept) },null,NO_INTS);
        run();
        if (context.m_unsatisfiable)
            return null;
        Set<AtomicConcept> subsumers=new HashSet<>();
        for (int index : context.m_label.toArray())
            subsumers.add(m_concepts.get(index));
        return subsumers;
    }
    /**
     * Classifies the given concepts.
     *
     * @param topElement owl:Thing
     * @param bottomElement owl:Nothing
     * @param elements the concepts to classify, with owl:Thing and owl:Nothing
     * @param progressMonitor progress monitor
     * @return the hierarchy, or null if the saturation met a merge that it doesn't support
     */
    public Hierarchy<AtomicConcept> classify(AtomicConcept topElement,AtomicConcept bottomElement,Set<AtomicConcept> elements,ClassificationProgressMonitor progressMonitor) {
        Set<AtomicConcept> concepts=new HashSet<>(elements);
        concepts.remove(bottomElement);
        saturate(concepts);
        if (m_incomplete)
            return null;
        if (getSubsumers(topElement)==null)
            return Hierarchy.emptyHierarchy(elements,topElement,bottomElement);
        Map<AtomicConcept,GraphNode<AtomicConcept>> allSubsumers=new HashMap<>();
        for (AtomicConcept element : elements) {
            Set<AtomicConcept> subsumers=element.equals(bottomElement) ? null : getSubsumers(element);
            if (subsumers==null)
                subsumers=elements;
            else {
                subsumers.retainAll(elements);
                subsumers.add(topElement);
            }
            allSubsumers.put(element,new GraphNode<>(element,subsumers));
            if (progressMonitor!=null)
                progressMonitor.elementClassified(element);
        }
        return DeterministicClassification.buildHierarchy(topElement,bottomElement,allSubsumers);
    }
    /**
     * @param expected a hierarchy
     * @param actual a hierarchy
     * @return null if the hierarchies are the same, or a description of the first difference
     */
    public static String difference(Hierarchy<AtomicConcept> expected,Hierarchy<AtomicConcept> actual) {
        if (!expected.getAllElements().equals(actual.getAllElements()))
            return "the elements differ";
        for (AtomicConcept element : expected.getAllElements()) {
            HierarchyNode<AtomicConcept> expectedNode=expected.getNodeForElement(element);
            HierarchyNode<AtomicConcept> actualNode=actual.getNodeForElement(element);
            if (!expectedNode.getEquivalentElements().equals(actualNode.getEquivalentElements()))
                return "the equivalents of "+element+" are "+actualNode.getEquivalentElements()+" instead of "+expectedNode.getEquivalentElements();
            Set<Set<AtomicConcept>> expectedParents=new HashSet<>();
            for (HierarchyNode<AtomicConcept> parent : expectedNode.getParentNodes())
                expectedParents.add(parent.getEquivalentElements());
            Set<Set<AtomicConcept>> actualParents=new HashSet<>();
            for (HierarchyNode<AtomicConcept> parent : actualNode.getParentNodes())
                actualParents.add(parent.getEquivalentElements());
            if (!expectedParents.equals(actualParents))
                return "the parents of "+element+" are "+actualParents+" instead of "+expectedParents;
        }
        return null;
    }
    /** @return statistics of the saturation */
    public String getStatistics() {
        long labels=0;
        long edges=0;
        for (Context context : m_contexts.values()) {
            labels+=context.m_label.size();
            edges+=context.m_edges.size();
        }
        int orphans=0;
        for (Context context : m_contexts.values())
            if (context.m_predecessor!=null && context.m_incoming.isEmpty())
                orphans++;
        return "contexts "+m_contexts.size()+" (without incoming edges "+orphans+"), concepts in labels "+labels+", edges "+edges+", clause tries "+m_numberOfClauseTries;
    }
    protected Context getContext(int[] core,int[] predecessorRoles,int[] predecessorConcepts) {
        ContextKey key=new ContextKey(core,predecessorRoles,predecessorConcepts);
        Context context=m_contexts.get(key);
        if (context==null) {
            context=new Context(core,predecessorRoles,predecessorConcepts);
            if (m_reflexiveRoles!=null)
                context.m_self=new Self(m_reflexiveRoles,context);
            m_contexts.put(key,context);
            addConcept(context,0);
            for (int concept : core)
                addConcept(context,concept);
            for (Clause clause : m_unconditionalClauses)
                tryClause(context,clause,-1,null);
            if (context.m_predecessor!=null)
                context.m_newNeighbours.add(context.m_predecessor);
            if (context.m_self!=null)
                context.m_newNeighbours.add(context.m_self);
            schedule(context);
        }
        return context;
    }
    protected void schedule(Context context) {
        if (!context.m_scheduled) {
            context.m_scheduled=true;
            m_queue.add(context);
        }
    }
    protected void run() {
        long lastReport=System.currentTimeMillis();
        long processed=0;
        while (!m_queue.isEmpty()) {
            Context context=m_queue.poll();
            context.m_scheduled=false;
            process(context);
            if (PROGRESS && (++processed&1023)==0 && System.currentTimeMillis()-lastReport>20000) {
                lastReport=System.currentTimeMillis();
                System.out.println("  saturation: queue "+m_queue.size()+", processed "+processed+", "+getStatistics());
            }
        }
    }
    protected void process(Context context) {
        // a context that no edge leads to any more waits until one does: as labels grow, the edges move to the
        // contexts of larger cores, and the contexts that they leave are often never needed again
        if (context.m_predecessor!=null && context.m_incoming.isEmpty()) {
            context.m_suspended=true;
            return;
        }
        while (!context.m_unsatisfiable) {
            if (!context.m_newConcepts.isEmpty()) {
                int concept=context.m_newConcepts.removeLast();
                if (concept>=m_isYConcept.length)
                    continue;
                for (Clause clause : m_clausesByXConcept[concept])
                    tryClause(context,clause,-1,null);
                if (m_isYConcept[concept]) {
                    // the successors that can read the concept take a new core
                    for (Edge edge : context.m_edges)
                        if (edge.m_target!=null && !edge.m_pending && edge.m_mergedInto==null && edge.m_relevant.contains(concept)) {
                            edge.m_pending=true;
                            context.m_pendingEdges.add(edge);
                        }
                    if (context.m_self!=null)
                        context.m_neighbourConcepts.add(new NeighbourConcept(context.m_self,null,concept));
                    // the predecessors may match DL-clauses with it
                    for (Edge edge : context.m_incoming)
                        if (edge.m_target==context) {
                            edge.m_source.m_neighbourConcepts.add(new NeighbourConcept(edge,context,concept));
                            schedule(edge.m_source);
                        }
                }
            }
            else if (!context.m_neighbourConcepts.isEmpty()) {
                NeighbourConcept neighbourConcept=context.m_neighbourConcepts.remove(context.m_neighbourConcepts.size()-1);
                Neighbour neighbour=neighbourConcept.m_neighbour;
                if (!(neighbour instanceof Edge) || (((Edge)neighbour).m_target==neighbourConcept.m_target && ((Edge)neighbour).m_mergedInto==null))
                    for (ClauseVariable variable : m_variablesByYConcept[neighbourConcept.m_concept])
                        tryClause(context,variable.m_clause,variable.m_index,neighbour);
            }
            else if (!context.m_newNeighbours.isEmpty()) {
                Neighbour neighbour=context.m_newNeighbours.remove(context.m_newNeighbours.size()-1);
                // the DL-clauses with a neighbour variable that the neighbour matches, found through its roles or,
                // if that is fewer, through its concepts
                int byRoles=0;
                for (int literal : neighbour.m_roles)
                    byRoles+=m_variablesByFirstRole[literal].length;
                int[] concepts=neighbour.concepts();
                if (concepts.length<byRoles) {
                    for (int concept : concepts)
                        if (concept<m_variablesByYConcept.length)
                            for (ClauseVariable variable : m_variablesByYConcept[concept])
                                if (variable.m_concepts[0]==concept)
                                    tryClause(context,variable.m_clause,variable.m_index,neighbour);
                    for (int literal : neighbour.m_roles)
                        for (ClauseVariable variable : m_variablesWithoutConceptsByFirstRole[literal])
                            tryClause(context,variable.m_clause,variable.m_index,neighbour);
                }
                else
                    for (int literal : neighbour.m_roles)
                        for (ClauseVariable variable : m_variablesByFirstRole[literal])
                            tryClause(context,variable.m_clause,variable.m_index,neighbour);
            }
            else if (!context.m_pendingEdges.isEmpty()) {
                // the edges get their targets once the label of the context is complete for now, so that the
                // successors don't go through a context for every concept that the label gets
                List<Edge> pendingEdges=new ArrayList<>(context.m_pendingEdges);
                context.m_pendingEdges.clear();
                for (Edge edge : pendingEdges) {
                    edge.m_pending=false;
                    if (edge.m_mergedInto!=null)
                        continue;
                    setTarget(context,edge);
                    if (context.m_unsatisfiable)
                        return;
                }
            }
            else
                return;
        }
    }
    protected void setTarget(Context context,Edge edge) {
        int[] predecessorRoles=inverse(edge.m_roles);
        IntSet relevant=edge.m_relevant;
        List<Integer> predecessorConcepts=new ArrayList<>();
        if (relevant.size()<context.m_label.size()) {
            for (int concept : relevant.toArray())
                if (context.m_label.contains(concept))
                    predecessorConcepts.add(Integer.valueOf(concept));
        }
        else
            for (int concept : context.m_label.toArray())
                if (relevant.contains(concept))
                    predecessorConcepts.add(Integer.valueOf(concept));
        Context target=getContext(edge.m_core,predecessorRoles,toSortedArray(predecessorConcepts));
        if (target==edge.m_target)
            return;
        if (edge.m_target!=null)
            edge.m_target.m_incoming.remove(edge);
        edge.m_target=target;
        target.m_incoming.add(edge);
        if (target.m_suspended) {
            target.m_suspended=false;
            schedule(target);
        }
        if (target.m_unsatisfiable) {
            setUnsatisfiable(context);
            return;
        }
        context.m_newNeighbours.add(edge);
        for (int concept : target.m_predecessorConceptsDerived.toArray())
            addConcept(context,concept);
        if (target.m_predecessorRolesDerived.size()>0)
            addEdge(context,edge.m_core,roleClosure(union(edge.m_roles,inverse(sorted(target.m_predecessorRolesDerived.toArray())))));
        schedule(context);
    }
    protected static int[] sorted(int[] array) {
        Arrays.sort(array);
        return array;
    }
    protected void addConcept(Context context,int concept) {
        if (!context.m_unsatisfiable && context.m_label.add(concept)) {
            context.m_newConcepts.add(concept);
            schedule(context);
        }
    }
    protected Edge addEdge(Context context,int[] core,int[] roles) {
        if (context.m_unsatisfiable)
            return null;
        IntArrayKey key=new IntArrayKey(core,roles);
        Edge existing=context.m_edgesByKey.get(key);
        if (existing!=null) {
            while (existing.m_mergedInto!=null)
                existing=existing.m_mergedInto;
            return existing;
        }
        Edge edge=new Edge(context,core,roles,relevantPredecessorConcepts(inverse(roles)));
        context.m_edgesByKey.put(key,edge);
        context.m_edges.add(edge);
        for (int literal : roles)
            context.m_neighboursByRole.computeIfAbsent(Integer.valueOf(literal),k -> new ArrayList<>()).add(edge);
        edge.m_pending=true;
        context.m_pendingEdges.add(edge);
        schedule(context);
        return edge;
    }
    protected void setUnsatisfiable(Context context) {
        if (context.m_unsatisfiable)
            return;
        List<Context> toVisit=new ArrayList<>();
        context.m_unsatisfiable=true;
        toVisit.add(context);
        while (!toVisit.isEmpty()) {
            Context unsatisfiable=toVisit.remove(toVisit.size()-1);
            unsatisfiable.m_newConcepts.clear();
            unsatisfiable.m_neighbourConcepts.clear();
            unsatisfiable.m_newNeighbours.clear();
            unsatisfiable.m_pendingEdges.clear();
            for (Edge edge : unsatisfiable.m_incoming)
                if (edge.m_target==unsatisfiable && !edge.m_source.m_unsatisfiable) {
                    edge.m_source.m_unsatisfiable=true;
                    toVisit.add(edge.m_source);
                }
        }
    }
    protected void addPredecessorConcept(Context context,int concept) {
        if (context.m_predecessorConceptsDerived.add(concept))
            for (Edge edge : new ArrayList<>(context.m_incoming))
                if (edge.m_target==context)
                    addConcept(edge.m_source,concept);
    }
    protected void addPredecessorRoles(Context context,int[] roles) {
        boolean changed=false;
        for (int role : roles)
            changed|=context.m_predecessorRolesDerived.add(role);
        if (changed) {
            int[] derived=inverse(sorted(context.m_predecessorRolesDerived.toArray()));
            for (Edge edge : new ArrayList<>(context.m_incoming))
                if (edge.m_target==context)
                    addEdge(edge.m_source,edge.m_core,roleClosure(union(edge.m_roles,derived)));
        }
    }
    /**
     * Applies the DL-clause in the context, with the given neighbour variable bound to the given neighbour.
     */
    protected void tryClause(Context context,Clause clause,int fixedVariable,Neighbour fixedNeighbour) {
        m_numberOfClauseTries++;
        for (int concept : clause.m_xConcepts)
            if (!context.m_label.contains(concept))
                return;
        Neighbour[] assignment=clause.m_yVariables.length==0 ? null : new Neighbour[clause.m_yVariables.length];
        if (fixedVariable>=0) {
            if ((fixedNeighbour instanceof Edge && ((Edge)fixedNeighbour).m_mergedInto!=null) || !matches(clause.m_yVariables[fixedVariable],fixedNeighbour))
                return;
            assignment[fixedVariable]=fixedNeighbour;
        }
        match(context,clause,assignment,0);
    }
    /** @return true if the search is to stop */
    protected boolean match(Context context,Clause clause,Neighbour[] assignment,int variableIndex) {
        if (context.m_unsatisfiable)
            return true;
        if (assignment==null || variableIndex==assignment.length)
            return fire(context,clause,assignment);
        if (assignment[variableIndex]!=null)
            return match(context,clause,assignment,variableIndex+1);
        ClauseVariable variable=clause.m_yVariables[variableIndex];
        int firstRole=variable.m_roles[0];
        if (context.m_predecessor!=null && matches(variable,context.m_predecessor)) {
            assignment[variableIndex]=context.m_predecessor;
            boolean stop=match(context,clause,assignment,variableIndex+1);
            assignment[variableIndex]=null;
            if (stop)
                return true;
        }
        if (context.m_self!=null && matches(variable,context.m_self)) {
            assignment[variableIndex]=context.m_self;
            boolean stop=match(context,clause,assignment,variableIndex+1);
            assignment[variableIndex]=null;
            if (stop)
                return true;
        }
        List<Edge> candidates=context.m_neighboursByRole.get(Integer.valueOf(firstRole));
        if (candidates!=null)
            for (int index=0;index<candidates.size();index++) {
                Edge edge=candidates.get(index);
                if (edge.m_target!=null && edge.m_mergedInto==null && matches(variable,edge)) {
                    assignment[variableIndex]=edge;
                    boolean stop=match(context,clause,assignment,variableIndex+1);
                    assignment[variableIndex]=null;
                    if (stop)
                        return true;
                }
            }
        return false;
    }
    protected static boolean matches(ClauseVariable variable,Neighbour neighbour) {
        if (!containsAll(neighbour.m_roles,variable.m_roles))
            return false;
        for (int concept : variable.m_concepts)
            if (!neighbour.hasConcept(concept))
                return false;
        return true;
    }
    /** @return true if the search for matches is to stop */
    protected boolean fire(Context context,Clause clause,Neighbour[] assignment) {
        switch (clause.m_headType) {
        case BOTTOM:
            setUnsatisfiable(context);
            return true;
        case CONCEPT:
            addConcept(context,clause.m_headConcept);
            return true;
        case EXISTS:
            addEdge(context,new int[] { clause.m_headConcept },roleClosure(clause.m_headRole));
            return true;
        case EQUAL:
            merge(context,assignment[clause.m_equal1],assignment[clause.m_equal2]);
            return false;
        case NEIGHBOUR_CONCEPT:
            addNeighbourConcept(context,assignment[clause.m_equal1],clause.m_headConcept);
            return false;
        default:
            throw new IllegalStateException();
        }
    }
    /**
     * A neighbour gets a concept: the predecessor gets it as a concept derived for it; a successor is replaced by
     * one whose core has the concept too.
     */
    protected void addNeighbourConcept(Context context,Neighbour neighbour,int concept) {
        if (neighbour.hasConcept(concept))
            return;
        if (neighbour instanceof Predecessor)
            addPredecessorConcept(context,concept);
        else if (neighbour instanceof Self)
            addConcept(context,concept);
        else {
            Edge edge=(Edge)neighbour;
            if (edge.m_mergedInto!=null)
                return;
            Edge extended=addEdge(context,union(edge.m_core,new int[] { concept }),edge.m_roles);
            if (extended!=null && extended!=edge)
                edge.m_mergedInto=extended;
        }
    }
    protected void merge(Context context,Neighbour first,Neighbour second) {
        if (first==second)
            return;
        if (first instanceof Self || second instanceof Self) {
            Neighbour other=first instanceof Self ? second : first;
            // a successor that is the element itself: the element gets its core; roles to itself other than the
            // reflexive ones, or an element that is its own predecessor, aren't supported
            if (other instanceof Edge) {
                Edge edge=(Edge)other;
                for (int concept : edge.m_core)
                    addConcept(context,concept);
                if (!containsAll(m_reflexiveRoles,edge.m_roles))
                    m_incomplete=true;
            }
            else
                m_incomplete=true;
            return;
        }
        if (first instanceof Edge && second instanceof Edge) {
            // the merged successor replaces both: its label contains theirs, as its core and its roles contain
            // theirs; without that, n successors through a functional role made 2^n merged ones
            Edge firstEdge=(Edge)first;
            Edge secondEdge=(Edge)second;
            if (firstEdge.m_mergedInto!=null || secondEdge.m_mergedInto!=null)
                return;
            Edge merged=addEdge(context,union(firstEdge.m_core,secondEdge.m_core),roleClosure(union(firstEdge.m_roles,secondEdge.m_roles)));
            if (merged==null)
                return;
            if (merged!=firstEdge)
                firstEdge.m_mergedInto=merged;
            if (merged!=secondEdge)
                secondEdge.m_mergedInto=merged;
        }
        else {
            // a successor is the predecessor: the predecessor gets its core, and the edge to it its roles
            Edge edge=(Edge)(first instanceof Edge ? first : second);
            for (int concept : edge.m_core)
                addPredecessorConcept(context,concept);
            addPredecessorRoles(context,edge.m_roles);
        }
    }

    // data structures

    protected static final class Clause {
        protected final DLClause m_dlClause;
        protected int[] m_xConcepts;
        protected ClauseVariable[] m_yVariables;
        protected int m_headType;
        protected int m_headConcept;
        protected int m_headRole;
        protected int m_equal1;
        protected int m_equal2;

        protected Clause(DLClause dlClause) {
            m_dlClause=dlClause;
        }
        @Override
        public String toString() {
            return m_dlClause.toString();
        }
    }
    protected static final class ClauseVariable {
        protected final Clause m_clause;
        protected final int m_index;
        protected final int[] m_concepts;
        /** the role literals from X to the variable */
        protected final int[] m_roles;

        protected ClauseVariable(Clause clause,int index,int[] concepts,int[] roles) {
            m_clause=clause;
            m_index=index;
            m_concepts=concepts;
            m_roles=roles;
        }
    }
    protected abstract static class Neighbour {
        /** the role literals from the context's element to the neighbour, sorted */
        protected final int[] m_roles;

        protected Neighbour(int[] roles) {
            m_roles=roles;
        }
        protected abstract boolean hasConcept(int concept);
        /** @return the concepts of the neighbour */
        protected abstract int[] concepts();
    }
    protected static final class Self extends Neighbour {
        protected final Context m_context;

        protected Self(int[] roles,Context context) {
            super(roles);
            m_context=context;
        }
        @Override
        protected boolean hasConcept(int concept) {
            return m_context.m_label.contains(concept);
        }
        @Override
        protected int[] concepts() {
            return m_context.m_label.toArray();
        }
    }
    protected static final class Predecessor extends Neighbour {
        protected final int[] m_concepts;

        protected Predecessor(int[] roles,int[] concepts) {
            super(roles);
            m_concepts=concepts;
        }
        @Override
        protected boolean hasConcept(int concept) {
            return concept==0 || Arrays.binarySearch(m_concepts,concept)>=0;
        }
        @Override
        protected int[] concepts() {
            int[] concepts=Arrays.copyOf(m_concepts,m_concepts.length+1);
            concepts[m_concepts.length]=0;
            return concepts;
        }
    }
    protected static final class Edge extends Neighbour {
        protected final Context m_source;
        protected final int[] m_core;
        /** the concepts of the source that the target can read */
        protected final IntSet m_relevant;
        protected Context m_target;
        protected boolean m_pending;
        /** the edge of a merged successor that replaces this one */
        protected Edge m_mergedInto;

        protected Edge(Context source,int[] core,int[] roles,IntSet relevant) {
            super(roles);
            m_source=source;
            m_core=core;
            m_relevant=relevant;
        }
        @Override
        protected boolean hasConcept(int concept) {
            return m_target.m_unsatisfiable || m_target.m_label.contains(concept);
        }
        @Override
        protected int[] concepts() {
            return m_target.m_label.toArray();
        }
    }
    protected static final class NeighbourConcept {
        protected final Neighbour m_neighbour;
        protected final Context m_target;
        protected final int m_concept;

        protected NeighbourConcept(Neighbour neighbour,Context target,int concept) {
            m_neighbour=neighbour;
            m_target=target;
            m_concept=concept;
        }
    }
    protected static final class Context {
        protected final int[] m_core;
        protected final Predecessor m_predecessor;
        protected Self m_self;
        protected final IntSet m_label;
        protected boolean m_unsatisfiable;
        protected final List<Edge> m_edges;
        protected final Map<IntArrayKey,Edge> m_edgesByKey;
        protected final Map<Integer,List<Edge>> m_neighboursByRole;
        protected final Set<Edge> m_incoming;
        protected final IntSet m_predecessorConceptsDerived;
        protected final IntSet m_predecessorRolesDerived;
        protected final IntList m_newConcepts;
        protected final ArrayList<NeighbourConcept> m_neighbourConcepts;
        protected final ArrayList<Neighbour> m_newNeighbours;
        protected final List<Edge> m_pendingEdges;
        protected boolean m_scheduled;
        protected boolean m_suspended;

        protected Context(int[] core,int[] predecessorRoles,int[] predecessorConcepts) {
            m_core=core;
            m_predecessor=predecessorRoles==null ? null : new Predecessor(predecessorRoles,predecessorConcepts);
            m_label=new IntSet();
            m_edges=new ArrayList<>();
            m_edgesByKey=new HashMap<>();
            m_neighboursByRole=new HashMap<>();
            m_incoming=new HashSet<>();
            m_predecessorConceptsDerived=new IntSet();
            m_predecessorRolesDerived=new IntSet();
            m_newConcepts=new IntList();
            m_neighbourConcepts=new ArrayList<>();
            m_newNeighbours=new ArrayList<>();
            m_pendingEdges=new ArrayList<>();
        }
    }
    protected static final class ContextKey {
        protected final int[] m_core;
        protected final int[] m_predecessorRoles;
        protected final int[] m_predecessorConcepts;
        protected final int m_hashCode;

        protected ContextKey(int[] core,int[] predecessorRoles,int[] predecessorConcepts) {
            m_core=core;
            m_predecessorRoles=predecessorRoles;
            m_predecessorConcepts=predecessorConcepts;
            m_hashCode=Arrays.hashCode(core)*31*31+(predecessorRoles==null ? 7 : Arrays.hashCode(predecessorRoles))*31+Arrays.hashCode(predecessorConcepts);
        }
        @Override
        public int hashCode() {
            return m_hashCode;
        }
        @Override
        public boolean equals(Object object) {
            if (!(object instanceof ContextKey))
                return false;
            ContextKey other=(ContextKey)object;
            return m_hashCode==other.m_hashCode && Arrays.equals(m_core,other.m_core) && Arrays.equals(m_predecessorRoles,other.m_predecessorRoles) && Arrays.equals(m_predecessorConcepts,other.m_predecessorConcepts);
        }
    }
    protected static final class IntArrayKey {
        protected final int[] m_first;
        protected final int[] m_second;
        protected final int m_hashCode;

        protected IntArrayKey(int[] first) {
            this(first,NO_INTS);
        }
        protected IntArrayKey(int[] first,int[] second) {
            m_first=first;
            m_second=second;
            m_hashCode=Arrays.hashCode(first)*31+Arrays.hashCode(second);
        }
        @Override
        public int hashCode() {
            return m_hashCode;
        }
        @Override
        public boolean equals(Object object) {
            if (!(object instanceof IntArrayKey))
                return false;
            IntArrayKey other=(IntArrayKey)object;
            return m_hashCode==other.m_hashCode && Arrays.equals(m_first,other.m_first) && Arrays.equals(m_second,other.m_second);
        }
    }
    /** a set of non-negative integers with open addressing */
    protected static final class IntSet {
        protected int[] m_table;
        protected int m_size;

        protected IntSet() {
            m_table=new int[8];
            Arrays.fill(m_table,-1);
        }
        protected int size() {
            return m_size;
        }
        protected boolean contains(int value) {
            int mask=m_table.length-1;
            int index=hash(value)&mask;
            while (true) {
                int entry=m_table[index];
                if (entry==value)
                    return true;
                if (entry<0)
                    return false;
                index=(index+1)&mask;
            }
        }
        protected boolean add(int value) {
            int mask=m_table.length-1;
            int index=hash(value)&mask;
            while (true) {
                int entry=m_table[index];
                if (entry==value)
                    return false;
                if (entry<0)
                    break;
                index=(index+1)&mask;
            }
            m_table[index]=value;
            m_size++;
            if (m_size*4>m_table.length*3)
                grow();
            return true;
        }
        protected void grow() {
            int[] oldTable=m_table;
            m_table=new int[oldTable.length*2];
            Arrays.fill(m_table,-1);
            int mask=m_table.length-1;
            for (int entry : oldTable)
                if (entry>=0) {
                    int index=hash(entry)&mask;
                    while (m_table[index]>=0)
                        index=(index+1)&mask;
                    m_table[index]=entry;
                }
        }
        protected static int hash(int value) {
            int hash=value*0x9E3779B9;
            return hash^(hash>>>16);
        }
        protected int[] toArray() {
            int[] result=new int[m_size];
            int index=0;
            for (int entry : m_table)
                if (entry>=0)
                    result[index++]=entry;
            return result;
        }
    }
    protected static final class IntList {
        protected int[] m_elements=new int[4];
        protected int m_size;

        protected void add(int element) {
            if (m_size==m_elements.length)
                m_elements=Arrays.copyOf(m_elements,m_size*2);
            m_elements[m_size++]=element;
        }
        protected int removeLast() {
            return m_elements[--m_size];
        }
        protected boolean isEmpty() {
            return m_size==0;
        }
        protected void clear() {
            m_size=0;
        }
    }
}
