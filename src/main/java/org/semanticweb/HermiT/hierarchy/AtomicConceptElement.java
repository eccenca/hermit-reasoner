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

import java.util.Collection;
import java.util.HashSet;
import java.util.Set;
import java.util.function.BiConsumer;

import org.semanticweb.HermiT.model.AtomicConcept;
import org.semanticweb.HermiT.model.Individual;
/**AtomicConceptElement.*/
public class AtomicConceptElement {

    protected final Set<Individual> m_knownInstances;
    protected final Set<Individual> m_possibleInstances;
    /** the concept the element is created for, or null */
    protected final AtomicConcept m_concept;
    /** gets every individual added to the known or possible instances, or null */
    protected final BiConsumer<Individual,AtomicConceptElement> m_onAdd;

    /**
     * @param known known
     * @param possible possible
     */
    public AtomicConceptElement(Set<Individual> known, Set<Individual> possible) {
        m_concept=null;
        m_onAdd=null;
        if (known==null)
            m_knownInstances=new HashSet<>();
        else
            m_knownInstances=known;
        if (possible==null)
            m_possibleInstances=new HashSet<>();
        else
            m_possibleInstances=possible;
    }
    /**
     * @param concept the concept the element is for
     * @param known known: a {@link ReportingSet} that no element has, which the element takes
     *        over, another set, which it copies, or null
     * @param possible possible, as known
     * @param onAdd gets every individual added to the known or possible instances from now on,
     *        including the given ones, also those added through {@link #getKnownInstances()} or
     *        {@link #getPossibleInstances()}
     */
    public AtomicConceptElement(AtomicConcept concept,Set<Individual> known,Set<Individual> possible,BiConsumer<Individual,AtomicConceptElement> onAdd) {
        m_concept=concept;
        m_onAdd=onAdd;
        m_knownInstances=takeOver(known);
        m_possibleInstances=takeOver(possible);
    }
    /**
     * Taking over a set given by the caller, rather than copying it, keeps the order in which it
     * goes through its individuals, which depends on its capacity and decides e.g. which possible
     * instances are tested together.
     */
    private ReportingSet takeOver(Set<Individual> individuals) {
        ReportingSet result;
        if (individuals instanceof ReportingSet && ((ReportingSet)individuals).m_owner==null)
            result=(ReportingSet)individuals;
        else if (individuals==null)
            result=new ReportingSet();
        else
            result=new ReportingSet(individuals);
        result.m_owner=this;
        for (Individual individual : result)
            m_onAdd.accept(individual,this);
        return result;
    }
    /**
     * @return the concept the element is created for, or null
     */
    public AtomicConcept getConcept() {
        return m_concept;
    }
    /** The concept's hash code, which, unlike an identity hash code, doesn't depend on the JVM. */
    @Override
    public int hashCode() {
        return m_concept==null ? 0 : m_concept.hashCode();
    }

    /**
     * A set of instances that, once an element has it, passes the individuals added to it on to
     * the element's {@link #m_onAdd}.
     */
    public static class ReportingSet extends HashSet<Individual> {
        private static final long serialVersionUID=1L;

        /** the element that has the set, or null */
        protected AtomicConceptElement m_owner;

        /** an empty set */
        public ReportingSet() {
        }
        /**
         * @param individuals the individuals of the set, which is sized as {@link HashSet}'s copy
         *        constructor sizes it
         */
        public ReportingSet(Collection<? extends Individual> individuals) {
            super(individuals);
        }
        @Override
        public boolean add(Individual individual) {
            boolean added=super.add(individual);
            if (added && m_owner!=null)
                m_owner.m_onAdd.accept(individual,m_owner);
            return added;
        }
    }
    /**
     * @param individual individual
     * @return true if known
     */
    public boolean isKnown(Individual individual) {
        return m_knownInstances.contains(individual);
    }
    /**
     * @param individual individual
     * @return true if possible
     */
    public boolean isPossible(Individual individual) {
        return m_possibleInstances.contains(individual);
    }
    /**
     * @return known instances
     */
    public Set<Individual> getKnownInstances() {
        return m_knownInstances;
    }
    /**
     * @return possible instances
     */
    public Set<Individual> getPossibleInstances() {
        return m_possibleInstances;
    }
    /**
     * @return true if has possibles
     */
    public boolean hasPossibles() {
        return !m_possibleInstances.isEmpty();
    }
    /**
     * @param individual individual
     */
    public void setToKnown(Individual individual) {
        m_possibleInstances.remove(individual);
        m_knownInstances.add(individual);
    }
    /**
     * @param individual individual
     * @return true if added
     */
    public boolean addPossible(Individual individual) {
        return m_possibleInstances.add(individual);
    }
    /**
     * @param individuals individuals
     * @return true if added
     */
    public boolean addPossibles(Set<Individual> individuals) {
        return m_possibleInstances.addAll(individuals);
    }
    @Override
    public String toString() {
        StringBuilder buffer=new StringBuilder(" (known instances: ");
        boolean notfirst=false;
        for (Individual individual : m_knownInstances) {
            if (notfirst) 
                buffer.append(", ");
            notfirst=true;
            buffer.append(individual);
        }
        buffer.append(" | possible instances: ");
        notfirst=false;
        for (Individual individual : m_possibleInstances) {
            if (notfirst) 
                buffer.append(", ");
            notfirst=true;
            buffer.append(individual);
        }
        buffer.append(") ");
        return buffer.toString();
    }
}

