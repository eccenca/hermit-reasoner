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
package org.semanticweb.HermiT.structural;

import java.util.*;

import org.semanticweb.HermiT.graph.Graph;
import org.semanticweb.HermiT.structural.OWLAxioms.ComplexObjectPropertyInclusion;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLClassExpression;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLIndividual;
import org.semanticweb.owlapi.model.OWLIndividualAxiom;
import org.semanticweb.owlapi.model.OWLNegativeObjectPropertyAssertionAxiom;
import org.semanticweb.owlapi.model.OWLObjectAllValuesFrom;
import org.semanticweb.owlapi.model.OWLObjectCardinalityRestriction;
import org.semanticweb.owlapi.model.OWLObjectComplementOf;
import org.semanticweb.owlapi.model.OWLObjectHasSelf;
import org.semanticweb.owlapi.model.OWLObjectInverseOf;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.model.OWLObjectPropertyExpression;

import rationals.Automaton;
import rationals.State;
import rationals.Transition;
/**ObjectPropertyInclusionManager.*/
public class ObjectPropertyInclusionManager {
    private static final String COULD_NOT_CREATE_AUTOMATON = "Could not create automaton";
    protected final Map<OWLObjectPropertyExpression,Automaton> m_automataByProperty;
    /** the properties whose automaton is being built from the inverse's, so that the inverse's doesn't wait for theirs */
    protected final Set<OWLObjectPropertyExpression> m_propertiesBuiltFromTheInverse=new HashSet<>();

    /**
     * @param axioms axioms
     */
    public ObjectPropertyInclusionManager(OWLAxioms axioms) {
        m_automataByProperty=new HashMap<>();
        createAutomata(m_automataByProperty,axioms.m_complexObjectPropertyExpressions,axioms.m_simpleObjectPropertyInclusions,axioms.m_complexObjectPropertyInclusions, axioms.m_explicitInverses);
    }
    /**
     * @param factory factory
     * @param axioms axioms
     * @param index replacementIndex
     * @return replacement index
     */
    public int rewriteNegativeObjectPropertyAssertions(OWLDataFactory factory,OWLAxioms axioms,int index) {
        int replacementIndex=index;
        // now object property inclusion manager added all non-simple properties to axioms.m_complexObjectPropertyExpressions
        // now that we know which roles are non-simple, we can decide which negative object property assertions have to be
        // expressed as concept assertions so that transitivity rewriting applies properly. All new concepts for the concept
        // assertions must be normalised, because we are done with the normal normalisation phase.
        Set<OWLIndividualAxiom> redundantFacts=new HashSet<>();
        Set<OWLIndividualAxiom> additionalFacts=new HashSet<>();
        for (OWLIndividualAxiom axiom : axioms.m_facts) {
            if (axiom instanceof OWLNegativeObjectPropertyAssertionAxiom) {
                OWLNegativeObjectPropertyAssertionAxiom negAssertion=(OWLNegativeObjectPropertyAssertionAxiom)axiom;
                OWLObjectPropertyExpression prop=negAssertion.getProperty();
                if (axioms.m_complexObjectPropertyExpressions.contains(prop)) {
                    // turn not op(a b) into
                    // C(a) and not C or forall op not{b}
                    OWLIndividual individual=negAssertion.getObject();
                    // neg. op assertions cannot contain anonymous individuals
                    IRI iri = individual.asOWLNamedIndividual().getIRI();
                    OWLClass individualConcept=factory.getOWLClass(IRI.create("internal:nom#"+iri.getNamespace(), iri.getFragment()));
                    OWLClassExpression notIndividualConcept=factory.getOWLObjectComplementOf(individualConcept);
                    OWLClassExpression allNotIndividualConcept=factory.getOWLObjectAllValuesFrom(prop,notIndividualConcept);
                    OWLClassExpression definition=factory.getOWLClass(IRI.create("internal:def#","a"+(replacementIndex++)));
                    axioms.m_conceptInclusions.add(Arrays.asList(factory.getOWLObjectComplementOf(definition), allNotIndividualConcept));
                    additionalFacts.add(factory.getOWLClassAssertionAxiom(definition,negAssertion.getSubject()));
                    additionalFacts.add(factory.getOWLClassAssertionAxiom(individualConcept,individual));
                    redundantFacts.add(negAssertion);
                }
            }
        }
        axioms.m_facts.addAll(additionalFacts);
        axioms.m_facts.removeAll(redundantFacts);
        return replacementIndex;
    }
    /**
     * @param dataFactory dataFactory
     * @param axioms axioms
     * @param firstReplacement firstReplacementIndex
     */
    public void rewriteAxioms(OWLDataFactory dataFactory,OWLAxioms axioms,int firstReplacement) {
        int firstReplacementIndex=firstReplacement;
        // Check the asymmetric object properties for simplicity
        for (OWLObjectPropertyExpression objectPropertyExpression : axioms.m_asymmetricObjectProperties)
            if (axioms.m_complexObjectPropertyExpressions.contains(objectPropertyExpression))
                throw new IllegalArgumentException("Non-simple property '"+objectPropertyExpression+"' or its inverse appears in asymmetric object property axiom.");
        // Check the irreflexive object properties for simplicity
        for (OWLObjectPropertyExpression objectPropertyExpression : axioms.m_irreflexiveObjectProperties)
            if (axioms.m_complexObjectPropertyExpressions.contains(objectPropertyExpression))
                throw new IllegalArgumentException("Non-simple property '"+objectPropertyExpression+"' or its inverse appears in irreflexive object property axiom.");
        // Check the disjoint object properties for simplicity
        axioms.m_disjointObjectProperties.forEach(c->c.forEach(p->{
                if (axioms.m_complexObjectPropertyExpressions.contains(p))
                    throw new IllegalArgumentException("Non-simple property '"+p+"' or its inverse appears in disjoint properties axiom.");}));
        // Check simple properties in the number restrictions and replace universals
        Map<OWLObjectAllValuesFrom,OWLClassExpression> replacedDescriptions=new HashMap<>();
        for (List<OWLClassExpression> inclusion : axioms.m_conceptInclusions) {
            for (int index=0;index<inclusion.size();index++) {
                OWLClassExpression classExpression=inclusion.get(index);
                if (classExpression instanceof OWLObjectCardinalityRestriction) {
                    OWLObjectCardinalityRestriction objectCardinalityRestriction=(OWLObjectCardinalityRestriction)classExpression;
                    OWLObjectPropertyExpression objectPropertyExpression=objectCardinalityRestriction.getProperty();
                    if (axioms.m_complexObjectPropertyExpressions.contains(objectPropertyExpression))
                        throw new IllegalArgumentException("Non-simple property '"+objectPropertyExpression+"' or its inverse appears in the cardinality restriction '"+objectCardinalityRestriction+"'.");
                }
                else if (classExpression instanceof OWLObjectHasSelf) {
                    OWLObjectHasSelf objectSelfRestriction=(OWLObjectHasSelf)classExpression;
                    if (axioms.m_complexObjectPropertyExpressions.contains(objectSelfRestriction.getProperty()))
                        throw new IllegalArgumentException("Non-simple property '"+objectSelfRestriction.getProperty()+"' or its inverse appears in the Self restriction '"+objectSelfRestriction+"'.");
                }
                if (classExpression instanceof OWLObjectAllValuesFrom) {
                    OWLObjectAllValuesFrom objectAll=(OWLObjectAllValuesFrom)classExpression;
                    if (!objectAll.getFiller().equals(dataFactory.getOWLThing())) {
                        OWLObjectPropertyExpression objectProperty=objectAll.getProperty();
                        if (m_automataByProperty.containsKey(objectProperty)) {
                            OWLClassExpression replacement=replacedDescriptions.get(objectAll);
                            if (replacement==null) {
                                replacement=dataFactory.getOWLClass(IRI.create("internal:all#","a"+(firstReplacementIndex++)));
                                if (objectAll.getFiller() instanceof OWLObjectComplementOf || objectAll.getFiller().equals(dataFactory.getOWLNothing()))
                                    replacement=replacement.getComplementNNF();
                                replacedDescriptions.put(objectAll,replacement);
                            }
                            inclusion.set(index, replacement);
                        }
                    }
                }
            }
        }
        // Generate the automaton for each replacement
        for (Map.Entry<OWLObjectAllValuesFrom,OWLClassExpression> replacement : replacedDescriptions.entrySet()) {
            Automaton automaton=m_automataByProperty.get(replacement.getKey().getProperty());
            boolean isOfNegativePolarity=(replacement.getValue() instanceof OWLObjectComplementOf);
            // Generate states of the automaton
            Map<State,OWLClassExpression> statesToConcepts=new HashMap<>();
            for (State state : automaton.states()) {
                if (state.isInitial())
                    statesToConcepts.put(state,replacement.getValue());
                else {
                    OWLClassExpression stateConcept=dataFactory.getOWLClass(IRI.create("internal:all#","a"+(firstReplacementIndex++)));
                    if (isOfNegativePolarity)
                        stateConcept=stateConcept.getComplementNNF();
                    statesToConcepts.put(state,stateConcept);
                }
            }
            // Generate the transitions
            for (Transition transition : automaton.delta()) {
                OWLClassExpression fromStateConcept=statesToConcepts.get(transition.start()).getComplementNNF();
                OWLClassExpression toStateConcept=statesToConcepts.get(transition.end());
                if (transition.label()==null)
                    axioms.m_conceptInclusions.add(Arrays.asList(fromStateConcept,toStateConcept));
                else {
                    OWLObjectAllValuesFrom consequentAll=dataFactory.getOWLObjectAllValuesFrom((OWLObjectPropertyExpression)transition.label(),toStateConcept);
                    axioms.m_conceptInclusions.add(Arrays.asList(fromStateConcept,consequentAll));
                }
            }
            // Generate the final states
            OWLClassExpression filler=replacement.getKey().getFiller();
            for (Object finalStateObject : automaton.terminals()) {
                OWLClassExpression finalStateConceptComplement=statesToConcepts.get(finalStateObject).getComplementNNF();
                if (filler.isOWLNothing())
                    axioms.m_conceptInclusions.add(Arrays.asList(finalStateConceptComplement));
                else
                    axioms.m_conceptInclusions.add(Arrays.asList(finalStateConceptComplement,filler));
            }
        }
    }
    protected void createAutomata(Map<OWLObjectPropertyExpression,Automaton> automataByProperty,Set<OWLObjectPropertyExpression> complexObjectPropertyExpressions,Collection<List<OWLObjectPropertyExpression>> simpleObjectPropertyInclusions,Collection<ComplexObjectPropertyInclusion> complexObjectPropertyInclusions,
        Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> explicitInverses) {
        Collection<List<OWLObjectPropertyExpression>> givenSimpleObjectPropertyInclusions=simpleObjectPropertyInclusions;
        Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> givenEquivalentPropertiesMap=findEquivalentProperties(simpleObjectPropertyInclusions);
        // regularity as given by the axioms
        checkForRegularity(buildPropertyOrdering(simpleObjectPropertyInclusions,complexObjectPropertyInclusions,givenEquivalentPropertiesMap),givenEquivalentPropertiesMap);
        // a property declared the inverse of R is equivalent to the inverse of R: with a transitive
        // sub-property Q of R, P the inverse of R didn't have the inverse paths of Q
        Collection<List<OWLObjectPropertyExpression>> inclusionsWithInverses=new ArrayList<>(simpleObjectPropertyInclusions);
        explicitInverses.forEach((property,inverses)->{
            for (OWLObjectPropertyExpression inverse : inverses)
                if (!property.equals(inverse.getInverseProperty().getSimplified())) {
                    inclusionsWithInverses.add(Arrays.asList(property,inverse.getInverseProperty().getSimplified()));
                    inclusionsWithInverses.add(Arrays.asList(inverse.getInverseProperty().getSimplified(),property));
                }
        });
        Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> originalEquivalentPropertiesMap=findEquivalentProperties(inclusionsWithInverses);
        // The automata are built for one representative of each set of equivalent properties, from
        // the inclusions with every property replaced by its representative, so that it gets the
        // automata of all of them; the others get a copy of it at the end. The dependency graph has
        // no edges between equivalent properties, so a property equivalent to a transitive one
        // (or one with a role chain) got its automaton only if it had none of its own, and only
        // after the others were built: e.g. with P equivalent to a transitive Q, a role chain with
        // P used it as a single step, and with R equivalent to a transitive P and a transitive
        // sub-property of R, R wasn't transitive. If the inclusions with the representatives
        // aren't regular, the automata are built from the given ones as before.
        Set<OWLObjectPropertyExpression> symmetricRepresentatives=new HashSet<>();
        Map<OWLObjectPropertyExpression,OWLObjectPropertyExpression> representatives=findRepresentatives(originalEquivalentPropertiesMap,findSymmetricProperties(simpleObjectPropertyInclusions),symmetricRepresentatives);
        if (!representatives.isEmpty()) {
            Collection<List<OWLObjectPropertyExpression>> simpleWithRepresentatives=new ArrayList<>();
            for (List<OWLObjectPropertyExpression> inclusion : simpleObjectPropertyInclusions) {
                OWLObjectPropertyExpression sub=representative(representatives,inclusion.get(0));
                OWLObjectPropertyExpression sup=representative(representatives,inclusion.get(1));
                if (sup.isAnonymous() && !inclusion.get(1).isAnonymous()) {
                    // S [= inv(R) as inv(S) [= R, as the given inclusion had a named super-property
                    sub=sub.getInverseProperty().getSimplified();
                    sup=sup.getInverseProperty().getSimplified();
                }
                if (!sub.equals(sup))
                    simpleWithRepresentatives.add(Arrays.asList(sub,sup));
            }
            for (OWLObjectPropertyExpression symmetric : symmetricRepresentatives)
                simpleWithRepresentatives.add(Arrays.asList(symmetric,symmetric.getInverseProperty().getSimplified()));
            Collection<ComplexObjectPropertyInclusion> complexWithRepresentatives=new ArrayList<>();
            for (ComplexObjectPropertyInclusion inclusion : complexObjectPropertyInclusions) {
                OWLObjectPropertyExpression[] subs=new OWLObjectPropertyExpression[inclusion.m_subObjectProperties.length];
                for (int i=0;i<subs.length;i++)
                    subs[i]=representative(representatives,inclusion.m_subObjectProperties[i]);
                OWLObjectPropertyExpression sup=representative(representatives,inclusion.m_superObjectProperty);
                if (sup.isAnonymous()) {
                    // S1 o ... o Sn [= inv(R) as inv(Sn) o ... o inv(S1) [= R, the form of the given ones
                    OWLObjectPropertyExpression[] inverted=new OWLObjectPropertyExpression[subs.length];
                    for (int i=0;i<subs.length;i++)
                        inverted[i]=subs[subs.length-1-i].getInverseProperty().getSimplified();
                    subs=inverted;
                    sup=sup.getInverseProperty().getSimplified();
                }
                complexWithRepresentatives.add(new ComplexObjectPropertyInclusion(subs,sup));
                if (symmetricRepresentatives.contains(sup)) {
                    // R is its own inverse: S1 o ... o Sn [= R also gives inv(Sn) o ... o inv(S1) [= R;
                    // the automaton of R built from both covers inv(S) ... R ... S, which the union of
                    // the automaton and its mirrored copy for symmetric properties doesn't
                    OWLObjectPropertyExpression[] mirrored=new OWLObjectPropertyExpression[subs.length];
                    for (int i=0;i<subs.length;i++)
                        mirrored[i]=representative(representatives,subs[subs.length-1-i].getInverseProperty().getSimplified());
                    if (!Arrays.equals(mirrored,subs))
                        complexWithRepresentatives.add(new ComplexObjectPropertyInclusion(mirrored,sup));
                }
            }
            Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> inversesWithRepresentatives=new HashMap<>();
            // a property declared the inverse of an equivalent one would be its own inverse: then
            // the automata are built from the given inclusions; a declaration that only repeats the
            // equivalence (P the inverse of R, with P equivalent to the inverse of R) is left out
            boolean selfInverse=false;
            for (Map.Entry<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> entry : explicitInverses.entrySet())
                for (OWLObjectPropertyExpression inverse : entry.getValue()) {
                    OWLObjectPropertyExpression property=representative(representatives,entry.getKey());
                    OWLObjectPropertyExpression inverseRepresentative=representative(representatives,inverse);
                    if (property.equals(inverseRepresentative)) {
                        // fine in a set with a property and its inverse, whose representative is
                        // its own inverse
                        if (!symmetricRepresentatives.contains(property))
                            selfInverse=true;
                    }
                    else if (!property.equals(inverseRepresentative.getInverseProperty().getSimplified()))
                        inversesWithRepresentatives.computeIfAbsent(property,k->new HashSet<>()).add(inverseRepresentative);
                }
            Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> equivalentsWithRepresentatives=findEquivalentProperties(simpleWithRepresentatives);
            boolean regular=!selfInverse;
            if (regular)
            try {
                checkForRegularity(buildPropertyOrdering(simpleWithRepresentatives,complexWithRepresentatives,equivalentsWithRepresentatives),equivalentsWithRepresentatives);
                regular=true;
            }
            catch (IllegalArgumentException e) {
                regular=false;
            }
            if (regular) {
                simpleObjectPropertyInclusions=simpleWithRepresentatives;
                complexObjectPropertyInclusions=complexWithRepresentatives;
                explicitInverses=inversesWithRepresentatives;
            }
        }
        Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> equivalentPropertiesMap=findEquivalentProperties(simpleObjectPropertyInclusions);
        Set<OWLObjectPropertyExpression> symmetricObjectProperties=findSymmetricProperties(simpleObjectPropertyInclusions);
        Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> inversePropertiesMap=buildInversePropertiesMap(simpleObjectPropertyInclusions, explicitInverses);
        Graph<OWLObjectPropertyExpression> propertyDependencyGraph=buildPropertyOrdering(simpleObjectPropertyInclusions,complexObjectPropertyInclusions,equivalentPropertiesMap);

        Graph<OWLObjectPropertyExpression> complexPropertiesDependencyGraph=propertyDependencyGraph.clone();
        Set<OWLObjectPropertyExpression> transitiveProperties=new HashSet<>();
        Map<OWLObjectPropertyExpression,Automaton> individualAutomata=buildIndividualAutomata(complexPropertiesDependencyGraph,complexObjectPropertyInclusions,equivalentPropertiesMap,transitiveProperties);
        Set<OWLObjectPropertyExpression> simpleProperties=findSimpleProperties(complexPropertiesDependencyGraph,individualAutomata);

        propertyDependencyGraph.removeElements(simpleProperties);

        complexPropertiesDependencyGraph.removeElements(simpleProperties);
        complexObjectPropertyExpressions.addAll(complexPropertiesDependencyGraph.getElements());
           for (List<OWLObjectPropertyExpression> inclusion : simpleObjectPropertyInclusions) {
               if (complexObjectPropertyExpressions.contains(inclusion.get(0)) && individualAutomata.containsKey(inclusion.get(1))) {
                   Automaton auto = individualAutomata.get(inclusion.get(1));
                       Transition transition = new Transition(auto.initials().iterator().next(),inclusion.get(0),auto.terminals().iterator().next());
                       auto.addTransition(transition, "Could not create automaton for property at the bottom of hierarchy (simple property).");
               }
           }
        Set<OWLObjectPropertyExpression> inverseOfComplexProperties = new HashSet<>();
        for (OWLObjectPropertyExpression complexProp : complexObjectPropertyExpressions)
            inverseOfComplexProperties.add(complexProp.getInverseProperty());
        complexObjectPropertyExpressions.addAll(inverseOfComplexProperties);

        connectAllAutomata(automataByProperty,propertyDependencyGraph,inversePropertiesMap,individualAutomata,symmetricObjectProperties,transitiveProperties);
        // the properties replaced by a representative get a copy of its automaton
        if (simpleObjectPropertyInclusions!=givenSimpleObjectPropertyInclusions)
            representatives.forEach((property,representative)->{
                Automaton automaton=automataByProperty.get(representative);
                if (automaton!=null && !automataByProperty.containsKey(property)) {
                    automataByProperty.put(property,(Automaton)automaton.clone());
                    complexObjectPropertyExpressions.add(property);
                }
            });
        Map<OWLObjectPropertyExpression,Automaton> individualAutomataForEquivRoles=new HashMap<>();
        automataByProperty.forEach((propExprWithAutomaton, autoOfPropExpr)->{
            for (OWLObjectPropertyExpression equivProp : originalEquivalentPropertiesMap.getOrDefault(propExprWithAutomaton, Collections.emptySet())) {
                if (!equivProp.equals(propExprWithAutomaton) && !automataByProperty.containsKey(equivProp)) {
                    Automaton automatonOfEquivalent=(Automaton)autoOfPropExpr.clone();
                    individualAutomataForEquivRoles.put(equivProp, automatonOfEquivalent);
                    simpleProperties.remove(equivProp);
                    complexObjectPropertyExpressions.add(equivProp);
                }
                OWLObjectPropertyExpression inverseEquivProp = equivProp.getInverseProperty();
                if (!inverseEquivProp.equals(propExprWithAutomaton) && !automataByProperty.containsKey(inverseEquivProp)) {
                    Automaton automatonOfEquivalent=(Automaton)autoOfPropExpr.clone();
                    individualAutomataForEquivRoles.put(inverseEquivProp, getMirroredCopy(automatonOfEquivalent));
                    simpleProperties.remove(inverseEquivProp);
                    complexObjectPropertyExpressions.add(inverseEquivProp);
                }
            }
        });
        automataByProperty.putAll(individualAutomataForEquivRoles);
        // A declared inverse of a property that isn't simple isn't simple either, but it got an
        // automaton only if it had a complex sub-property of its own: e.g. with Q transitive,
        // Q [= R and P the inverse of R, P(c,a) for Q(a,b), Q(b,c) was missed. It gets the mirrored
        // automaton of its inverse (and its inverse the automaton itself).
        Map<OWLObjectPropertyExpression,Automaton> automataOfDeclaredInverses=new HashMap<>();
        boolean added=true;
        while (added) {
            added=false;
            for (Map.Entry<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> entry : inversePropertiesMap.entrySet()) {
                Automaton automaton=automataByProperty.get(entry.getKey());
                if (automaton==null)
                    automaton=automataOfDeclaredInverses.get(entry.getKey());
                if (automaton==null)
                    continue;
                for (OWLObjectPropertyExpression inverse : entry.getValue())
                    if (!automataByProperty.containsKey(inverse) && !automataOfDeclaredInverses.containsKey(inverse)) {
                        automataOfDeclaredInverses.put(inverse,getMirroredCopy(automaton));
                        complexObjectPropertyExpressions.add(inverse);
                        if (!automataByProperty.containsKey(inverse.getInverseProperty()) && !automataOfDeclaredInverses.containsKey(inverse.getInverseProperty())) {
                            automataOfDeclaredInverses.put(inverse.getInverseProperty(),(Automaton)automaton.clone());
                            complexObjectPropertyExpressions.add(inverse.getInverseProperty());
                        }
                        added=true;
                    }
            }
        }
        automataByProperty.putAll(automataOfDeclaredInverses);
    }
    /**
     * @param equivalentPropertiesMap the equivalent properties of each property
     * @return the representative of each property that has equivalent ones (the least in the order of
     *         OWL API), and the inverse of the representative for the inverses of their members
     */
    protected static Map<OWLObjectPropertyExpression,OWLObjectPropertyExpression> findRepresentatives(Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> equivalentPropertiesMap,Set<OWLObjectPropertyExpression> symmetricProperties,Set<OWLObjectPropertyExpression> symmetricRepresentatives) {
        Map<OWLObjectPropertyExpression,OWLObjectPropertyExpression> representatives=new HashMap<>();
        List<OWLObjectPropertyExpression> properties=new ArrayList<>(equivalentPropertiesMap.keySet());
        Collections.sort(properties);
        // the sets with a property and its inverse (symmetric) first: their representative is its own
        // inverse, so it stands for the inverses of the members too, and for the properties
        // equivalent to those
        for (boolean symmetricPass : new boolean[] { true, false })
        for (OWLObjectPropertyExpression property : properties) {
            if (representatives.containsKey(property) || symmetricRepresentatives.contains(property))
                continue;
            Set<OWLObjectPropertyExpression> members=new TreeSet<>(equivalentPropertiesMap.get(property));
            members.add(property);
            boolean symmetric=false;
            for (OWLObjectPropertyExpression member : members)
                if (members.contains(member.getInverseProperty().getSimplified()) || symmetricProperties.contains(member))
                    symmetric=true;
            if (symmetric!=symmetricPass)
                continue;
            if (symmetric) {
                boolean added=true;
                while (added) {
                    added=false;
                    for (OWLObjectPropertyExpression member : new ArrayList<>(members)) {
                        added|=members.add(member.getInverseProperty().getSimplified());
                        added|=members.addAll(equivalentPropertiesMap.getOrDefault(member,Collections.emptySet()));
                    }
                }
            }
            // the representative of a member that has one already (e.g. as the inverse of a member
            // of another set), so that equivalent properties have the same one
            Set<OWLObjectPropertyExpression> existing=new HashSet<>();
            for (OWLObjectPropertyExpression member : members)
                if (representatives.containsKey(member))
                    existing.add(representatives.get(member));
                else if (symmetricRepresentatives.contains(member))
                    existing.add(member);
            if (existing.size()>1 || symmetric && !existing.isEmpty())
                continue;
            OWLObjectPropertyExpression representative=existing.isEmpty() ? ((TreeSet<OWLObjectPropertyExpression>)members).first() : existing.iterator().next();
            if (symmetric) {
                // a named member, if there is one
                for (OWLObjectPropertyExpression member : members)
                    if (!member.isAnonymous()) {
                        representative=member;
                        break;
                    }
                symmetricRepresentatives.add(representative);
            }
            for (OWLObjectPropertyExpression member : members) {
                if (!member.equals(representative))
                    representatives.put(member,representative);
                OWLObjectPropertyExpression inverse=member.getInverseProperty().getSimplified();
                if (!representatives.containsKey(inverse) && !inverse.equals(representative))
                    representatives.put(inverse,symmetric ? representative : representative.getInverseProperty().getSimplified());
            }
        }
        // the representatives themselves map to themselves only implicitly
        representatives.entrySet().removeIf(entry->entry.getKey().equals(entry.getValue()));
        return representatives;
    }
    protected static OWLObjectPropertyExpression representative(Map<OWLObjectPropertyExpression,OWLObjectPropertyExpression> representatives,OWLObjectPropertyExpression property) {
        return representatives.getOrDefault(property,property);
    }
    private static Set<OWLObjectPropertyExpression> findSymmetricProperties(Collection<List<OWLObjectPropertyExpression>> simpleObjectPropertyInclusions) {
        Set<OWLObjectPropertyExpression> symmetricProperties = new HashSet<>();
        for (List<OWLObjectPropertyExpression> inclusion : simpleObjectPropertyInclusions)
            if (inclusion.get(1).getInverseProperty().equals(inclusion.get(0)) || inclusion.get(1).equals(inclusion.get(0).getInverseProperty())){
                symmetricProperties.add(inclusion.get(0));
                symmetricProperties.add(inclusion.get(0).getInverseProperty());
            }
        return symmetricProperties;
    }
    protected Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> buildInversePropertiesMap(Collection<List<OWLObjectPropertyExpression>> simpleObjectPropertyInclusions, Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> explicitInverses) {
        Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> inversePropertiesMap=new HashMap<>(explicitInverses);
        // Both inclusions must be found for an inverse relation to be built:
        // a subproperty of inverse(b)
        // b subproperty of inverse(a)
        // implies
        // a inverseOf b

        // inverse(b) subproperty of a 
        // inverse(a) subproperty of b
        // implies
        // a inverseOf b (commutative, the order is unimportant)
        List<List<OWLObjectPropertyExpression>> inclusionCandidates=new ArrayList<>();
        for (List<OWLObjectPropertyExpression> inclusion : simpleObjectPropertyInclusions) {
            if(isInverseOf( inclusion.get(0)) ^ isInverseOf(inclusion.get(1))) {
                inclusionCandidates.add(inclusion);
            }
        }
        for (List<OWLObjectPropertyExpression> inclusion : inclusionCandidates) {
            OWLObjectPropertyExpression inverse0 = inclusion.get(0).getInverseProperty();
            OWLObjectPropertyExpression inverse1 = inclusion.get(1).getInverseProperty();
            if (inclusion.get(1) instanceof OWLObjectInverseOf) {
                if(contains(inclusionCandidates, inverse1, inverse0)) {
                    inversePropertiesMap.computeIfAbsent(inclusion.get(0), x->new HashSet<>()).add(inverse1);
                    inversePropertiesMap.computeIfAbsent(inverse1, x->new HashSet<>()).add(inclusion.get(0));
                }
            }
            else if (inclusion.get(0) instanceof OWLObjectInverseOf) {
                if(contains(inclusionCandidates, inverse0, inverse1)) {
                    inversePropertiesMap.computeIfAbsent(inclusion.get(1), x->new HashSet<>()).add(inverse0);
                    inversePropertiesMap.computeIfAbsent(inverse0, x->new HashSet<>()).add(inclusion.get(1));
                }
            }
        }
        return inversePropertiesMap;
    }
    private static boolean isInverseOf(OWLObjectPropertyExpression e) {
        return e instanceof OWLObjectInverseOf;
    }
    private static boolean contains(List<List<OWLObjectPropertyExpression>> list, OWLObjectPropertyExpression o1, OWLObjectPropertyExpression o2 ) {
        for (List<OWLObjectPropertyExpression> l : list) {
            if(l.get(0).equals(o1) && l.get(1).equals(o2)) {
                return true;
            }
        }
        return false;
    }
    protected Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> findEquivalentProperties(Collection<List<OWLObjectPropertyExpression>> simpleObjectPropertyInclusions) {
        Graph<OWLObjectPropertyExpression> propertyDependencyGraph=new Graph<>();
        Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> equivalentObjectPropertiesMapping=new HashMap<>();
        for (List<OWLObjectPropertyExpression> inclusion : simpleObjectPropertyInclusions)
            if (!inclusion.get(0).equals(inclusion.get(1)) && !inclusion.get(0).equals(inclusion.get(1).getInverseProperty()))
                propertyDependencyGraph.addEdge(inclusion.get(0),inclusion.get(1));
        propertyDependencyGraph.transitivelyClose();
        for (OWLObjectPropertyExpression objExpr : propertyDependencyGraph.getElements()) {
            if (propertyDependencyGraph.getSuccessors(objExpr).contains(objExpr) || propertyDependencyGraph.getSuccessors(objExpr).contains(objExpr.getInverseProperty())) {
                Set<OWLObjectPropertyExpression> equivPropertiesSet=new HashSet<>();
                for (OWLObjectPropertyExpression succ : propertyDependencyGraph.getSuccessors(objExpr)) {
                    if (!succ.equals(objExpr) && (propertyDependencyGraph.getSuccessors(succ).contains(objExpr) || propertyDependencyGraph.getSuccessors(succ).contains(objExpr.getInverseProperty())))
                        equivPropertiesSet.add(succ);
                }
                equivalentObjectPropertiesMapping.put(objExpr,equivPropertiesSet);
            }
        }
        return equivalentObjectPropertiesMapping;
    }
    protected Set<OWLObjectPropertyExpression> findSimpleProperties(Graph<OWLObjectPropertyExpression> complexPropertiesDependencyGraph,Map<OWLObjectPropertyExpression,Automaton> individualAutomata) {
        Set<OWLObjectPropertyExpression> simpleProperties=new HashSet<>();

        Graph<OWLObjectPropertyExpression> complexPropertiesDependencyGraphWithInverses=complexPropertiesDependencyGraph.clone();

        for (OWLObjectPropertyExpression complexProperty1 : complexPropertiesDependencyGraph.getElements())
            for (OWLObjectPropertyExpression complexProperty2 : complexPropertiesDependencyGraph.getSuccessors(complexProperty1))
                complexPropertiesDependencyGraphWithInverses.addEdge(complexProperty1.getInverseProperty(),complexProperty2.getInverseProperty());

        Graph<OWLObjectPropertyExpression> invertedGraph=complexPropertiesDependencyGraphWithInverses.getInverse();
        invertedGraph.transitivelyClose();

        for (OWLObjectPropertyExpression properties : invertedGraph.getElements()) {
            boolean hasComplexSubproperty=false;
            for (OWLObjectPropertyExpression subDependingProperties : invertedGraph.getSuccessors(properties)) {
                if (individualAutomata.containsKey(subDependingProperties) || individualAutomata.containsKey(subDependingProperties.getInverseProperty())) {
                    hasComplexSubproperty=true;
                    break;
                }
            }
            if (!hasComplexSubproperty && !individualAutomata.containsKey(properties) && !individualAutomata.containsKey(properties.getInverseProperty()))
                simpleProperties.add(properties);
        }
        return simpleProperties;
    }
    protected void connectAllAutomata(Map<OWLObjectPropertyExpression,Automaton> completeAutomata,Graph<OWLObjectPropertyExpression> propertyDependencyGraph,Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> inversePropertiesMap,Map<OWLObjectPropertyExpression,Automaton> individualAutomata,Set<OWLObjectPropertyExpression> symmetricObjectProperties, Set<OWLObjectPropertyExpression> transitiveProperties) {
        Graph<OWLObjectPropertyExpression> transClosedGraph=propertyDependencyGraph.clone();
        transClosedGraph.transitivelyClose();

        Set<OWLObjectPropertyExpression> propertiesToStartRecursion=new HashSet<>();
        for (OWLObjectPropertyExpression owlProp : transClosedGraph.getElements())
            if (transClosedGraph.getSuccessors(owlProp).isEmpty())
                propertiesToStartRecursion.add(owlProp);

        Graph<OWLObjectPropertyExpression> inversePropertyDependencyGraph=propertyDependencyGraph.getInverse();

        for (OWLObjectPropertyExpression superproperty : propertiesToStartRecursion)
            buildCompleteAutomataForProperties(superproperty,inversePropertiesMap,individualAutomata,completeAutomata,inversePropertyDependencyGraph,symmetricObjectProperties,transitiveProperties);

        individualAutomata.forEach((property,propertyAutomaton)->{
            if (!completeAutomata.containsKey(property)) {
                if ((completeAutomata.containsKey(property.getInverseProperty()) && inversePropertyDependencyGraph.getElements().contains(property.getInverseProperty())) || individualAutomata.containsKey(property.getInverseProperty())) {
                    Automaton inversePropertyAutomaton=completeAutomata.getOrDefault(property.getInverseProperty(), individualAutomata.get(property.getInverseProperty()));
                    increaseAutomatonWithInversePropertyAutomaton(propertyAutomaton,inversePropertyAutomaton);
                }
                completeAutomata.put(property,propertyAutomaton);
            }
        });

        Map<OWLObjectPropertyExpression,Automaton> extraCompleteAutomataForInverseProperties=new HashMap<>();
        completeAutomata.forEach((property,automaton)->{
            if (!completeAutomata.containsKey(property.getInverseProperty())) 
                extraCompleteAutomataForInverseProperties.put(property.getInverseProperty(),getMirroredCopy(automaton));
        });

        completeAutomata.putAll(extraCompleteAutomataForInverseProperties);
        extraCompleteAutomataForInverseProperties.clear();

        completeAutomata.forEach((property,automaton)->{
            if (!completeAutomata.containsKey(property.getInverseProperty())) {
                extraCompleteAutomataForInverseProperties.put(property.getInverseProperty(),getMirroredCopy(automaton));
            }
        });

        completeAutomata.putAll(extraCompleteAutomataForInverseProperties);
        extraCompleteAutomataForInverseProperties.clear();
        
        completeAutomata.forEach((propExprWithAutomaton, autoOfPropExpr)->{
            for (OWLObjectPropertyExpression inverseProp : inversePropertiesMap.getOrDefault(propExprWithAutomaton, Collections.emptySet())) {
                Automaton automatonOfInverse=completeAutomata.get(inverseProp);
                if (automatonOfInverse!=null) {
                    increaseAutomatonWithInversePropertyAutomaton(autoOfPropExpr,automatonOfInverse);
                    extraCompleteAutomataForInverseProperties.put(propExprWithAutomaton,autoOfPropExpr);
                }
                else {
                    automatonOfInverse=getMirroredCopy(autoOfPropExpr);
                    extraCompleteAutomataForInverseProperties.put(inverseProp,automatonOfInverse);
                }
            }
        });
        completeAutomata.putAll(extraCompleteAutomataForInverseProperties);
        
    }
    protected void increaseAutomatonWithInversePropertyAutomaton(Automaton propertyAutomaton,Automaton inversePropertyAutomaton) {
        State initialState=propertyAutomaton.initials().iterator().next();
        State finalState=propertyAutomaton.terminals().iterator().next();
        Transition transition=propertyAutomaton.deltaFrom(initialState,finalState).iterator().next();
        automataConnector(propertyAutomaton,getMirroredCopy(inversePropertyAutomaton),transition);
    }
    protected Automaton buildCompleteAutomataForProperties(OWLObjectPropertyExpression propertyToBuildAutomatonFor,Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> inversePropertiesMap,Map<OWLObjectPropertyExpression,Automaton> individualAutomata,Map<OWLObjectPropertyExpression,Automaton> completeAutomata,Graph<OWLObjectPropertyExpression> inversedPropertyDependencyGraph, Set<OWLObjectPropertyExpression> symmetricObjectProperties, Set<OWLObjectPropertyExpression> transitiveProperties) {
        if (completeAutomata.containsKey(propertyToBuildAutomatonFor))
            return completeAutomata.get(propertyToBuildAutomatonFor);
        else if (completeAutomata.containsKey(propertyToBuildAutomatonFor.getInverseProperty()) && !individualAutomata.containsKey(propertyToBuildAutomatonFor)) {
            Automaton mirroredCopy=getMirroredCopy(completeAutomata.get(propertyToBuildAutomatonFor.getInverseProperty()));
            completeAutomata.put(propertyToBuildAutomatonFor,mirroredCopy);
            return mirroredCopy;
        }
        //if the role has no (inv) sub-role which is complex and we need to completely construct its automaton
        if (inversedPropertyDependencyGraph.getSuccessors(propertyToBuildAutomatonFor).isEmpty() && inversedPropertyDependencyGraph.getSuccessors(propertyToBuildAutomatonFor.getInverseProperty()).isEmpty()) {
            Automaton automatonForLeafProperty=individualAutomata.get(propertyToBuildAutomatonFor);
            //if the individual automaton for the role is empty
            if (automatonForLeafProperty==null) {
                Set<OWLObjectPropertyExpression> inverses=inversePropertiesMap.get(propertyToBuildAutomatonFor);
                boolean noInversePropertyWithAutomaton=true;
                //if it has declared inverse roles
                if (inverses!=null) {
                    for (OWLObjectPropertyExpression inverse : inverses)
                        if (individualAutomata.containsKey(inverse) && !inverse.equals(propertyToBuildAutomatonFor)) {
                            automatonForLeafProperty=getMirroredCopy(buildCompleteAutomataForProperties(inverse,inversePropertiesMap,individualAutomata,completeAutomata,inversedPropertyDependencyGraph, symmetricObjectProperties,transitiveProperties));
                            automatonForLeafProperty=minimizeAndNormalizeAutomaton(automatonForLeafProperty);
                            completeAutomata.put(propertyToBuildAutomatonFor,automatonForLeafProperty);
                            noInversePropertyWithAutomaton=false;
                            break;
                        }
                }
                //else if Inv(R) has an automaton
                else if (individualAutomata.containsKey(propertyToBuildAutomatonFor.getInverseProperty())) {
                    automatonForLeafProperty=getMirroredCopy(buildCompleteAutomataForProperties(propertyToBuildAutomatonFor.getInverseProperty(),inversePropertiesMap,individualAutomata,completeAutomata,inversedPropertyDependencyGraph,symmetricObjectProperties,transitiveProperties));
                    if (!completeAutomata.containsKey(propertyToBuildAutomatonFor)) {
                        automatonForLeafProperty=minimizeAndNormalizeAutomaton(automatonForLeafProperty);
                        completeAutomata.put(propertyToBuildAutomatonFor,automatonForLeafProperty);
                    }
                    else
                        automatonForLeafProperty=completeAutomata.get(propertyToBuildAutomatonFor);
                    noInversePropertyWithAutomaton=false;
                }
                //if no inverse (either declared or Inv(R)) has an automaton
                if (noInversePropertyWithAutomaton) {
                    automatonForLeafProperty=new Automaton();
                    State initial=automatonForLeafProperty.addState(true,false);
                    State accepting=automatonForLeafProperty.addState(false,true);
                        Transition transition = new Transition(initial,propertyToBuildAutomatonFor,accepting);
                        automatonForLeafProperty.addTransition(transition, "Could not create automaton for property at the bottom of hierarchy (simple property).");
                    finalizeConstruction(completeAutomata,propertyToBuildAutomatonFor,automatonForLeafProperty,symmetricObjectProperties,transitiveProperties);
                }
            }
            else {
                if (propertyToBuildAutomatonFor.getInverseProperty().isAnonymous() && individualAutomata.containsKey(propertyToBuildAutomatonFor.getInverseProperty())) {
                    Automaton inversePropertyAutomaton=buildCompleteAutomataForProperties(propertyToBuildAutomatonFor.getInverseProperty(),inversePropertiesMap,individualAutomata,completeAutomata,inversedPropertyDependencyGraph,symmetricObjectProperties,transitiveProperties);
                    increaseAutomatonWithInversePropertyAutomaton(automatonForLeafProperty,getMirroredCopy(inversePropertyAutomaton));
                    if (!completeAutomata.containsKey(propertyToBuildAutomatonFor))
                        finalizeConstruction(completeAutomata,propertyToBuildAutomatonFor,automatonForLeafProperty,symmetricObjectProperties,transitiveProperties);
                    else
                        automatonForLeafProperty=completeAutomata.get(propertyToBuildAutomatonFor);
                }
                else {
                    increaseWithDefinedInverseIfNecessary(propertyToBuildAutomatonFor,automatonForLeafProperty,inversePropertiesMap,individualAutomata);
                    finalizeConstruction(completeAutomata,propertyToBuildAutomatonFor,automatonForLeafProperty,symmetricObjectProperties,transitiveProperties);
                }
            }
            return automatonForLeafProperty;
        }
        else {
            Automaton biggerPropertyAutomaton=individualAutomata.get(propertyToBuildAutomatonFor);
            if (biggerPropertyAutomaton==null && inversedPropertyDependencyGraph.getSuccessors(propertyToBuildAutomatonFor).isEmpty() && m_propertiesBuiltFromTheInverse.add(propertyToBuildAutomatonFor)) {
                // only the inverse has sub-properties: the automaton is the mirrored copy of the inverse's, with those
                Automaton inversePropertyAutomaton=buildCompleteAutomataForProperties(propertyToBuildAutomatonFor.getInverseProperty(),inversePropertiesMap,individualAutomata,completeAutomata,inversedPropertyDependencyGraph,symmetricObjectProperties,transitiveProperties);
                m_propertiesBuiltFromTheInverse.remove(propertyToBuildAutomatonFor);
                if (!completeAutomata.containsKey(propertyToBuildAutomatonFor))
                    completeAutomata.put(propertyToBuildAutomatonFor,getMirroredCopy(inversePropertyAutomaton));
                return completeAutomata.get(propertyToBuildAutomatonFor);
            }
            if (biggerPropertyAutomaton==null) {
                biggerPropertyAutomaton=new Automaton();
                State initialState=biggerPropertyAutomaton.addState(true,false);
                State finalState=biggerPropertyAutomaton.addState(false,true);
                Transition transition=new Transition(initialState,propertyToBuildAutomatonFor,finalState);
                biggerPropertyAutomaton.addTransition(transition, COULD_NOT_CREATE_AUTOMATON);
                for (OWLObjectPropertyExpression smallerProperty : inversedPropertyDependencyGraph.getSuccessors(propertyToBuildAutomatonFor)) {
                    Automaton smallerPropertyAutomaton=buildCompleteAutomataForProperties(smallerProperty,inversePropertiesMap,individualAutomata,completeAutomata,inversedPropertyDependencyGraph,symmetricObjectProperties,transitiveProperties);
                    automataConnector(biggerPropertyAutomaton,smallerPropertyAutomaton,transition);
                        Transition t = new Transition(initialState,smallerProperty,finalState);
                        biggerPropertyAutomaton.addTransition(t, COULD_NOT_CREATE_AUTOMATON);
                }
                if (propertyToBuildAutomatonFor.getInverseProperty().isAnonymous() && individualAutomata.containsKey(propertyToBuildAutomatonFor.getInverseProperty())) {
                    Automaton inversePropertyAutomaton=buildCompleteAutomataForProperties(propertyToBuildAutomatonFor.getInverseProperty(),inversePropertiesMap,individualAutomata,completeAutomata,inversedPropertyDependencyGraph,symmetricObjectProperties,transitiveProperties);
                    increaseAutomatonWithInversePropertyAutomaton(biggerPropertyAutomaton,getMirroredCopy(inversePropertyAutomaton));
                    if (!completeAutomata.containsKey(propertyToBuildAutomatonFor))
                        finalizeConstruction(completeAutomata,propertyToBuildAutomatonFor,biggerPropertyAutomaton,symmetricObjectProperties,transitiveProperties);
                    else
                        biggerPropertyAutomaton=completeAutomata.get(propertyToBuildAutomatonFor);
                }
                else {
                    increaseWithDefinedInverseIfNecessary(propertyToBuildAutomatonFor,biggerPropertyAutomaton,inversePropertiesMap,individualAutomata);
                    if (!completeAutomata.containsKey(propertyToBuildAutomatonFor))
                        finalizeConstruction(completeAutomata,propertyToBuildAutomatonFor,biggerPropertyAutomaton,symmetricObjectProperties,transitiveProperties);
                    else
                        biggerPropertyAutomaton=completeAutomata.get(propertyToBuildAutomatonFor);
                }
            }
            else {
                for (OWLObjectPropertyExpression smallerProperty : inversedPropertyDependencyGraph.getSuccessors(propertyToBuildAutomatonFor)) {
                    boolean someInternalTransitionMatched=false;
                    for (Transition transition : biggerPropertyAutomaton.delta()) {
                        if (transition.label()!=null && transition.label().equals(smallerProperty)) {
                            Automaton smallerPropertyAutomaton=buildCompleteAutomataForProperties(smallerProperty,inversePropertiesMap,individualAutomata,completeAutomata,inversedPropertyDependencyGraph,symmetricObjectProperties,transitiveProperties);
                            if (smallerPropertyAutomaton.delta().size()!=1)
                                automataConnector(biggerPropertyAutomaton,smallerPropertyAutomaton,transition);
                            someInternalTransitionMatched=true;
                        }
                    }
                    if (!someInternalTransitionMatched) {
                        Automaton smallerPropertyAutomaton=buildCompleteAutomataForProperties(smallerProperty,inversePropertiesMap,individualAutomata,completeAutomata,inversedPropertyDependencyGraph,symmetricObjectProperties,transitiveProperties);
                        Transition initial2TerminalTransition=biggerPropertyAutomaton.deltaFrom(biggerPropertyAutomaton.initials().iterator().next(),biggerPropertyAutomaton.terminals().iterator().next()).iterator().next();
                        automataConnector(biggerPropertyAutomaton,smallerPropertyAutomaton,initial2TerminalTransition);
                    }
                }
            }
            if (propertyToBuildAutomatonFor.getInverseProperty().isAnonymous() && individualAutomata.containsKey(propertyToBuildAutomatonFor.getInverseProperty())) {
                Automaton inversePropertyAutomaton=buildCompleteAutomataForProperties(propertyToBuildAutomatonFor.getInverseProperty(),inversePropertiesMap,individualAutomata,completeAutomata,inversedPropertyDependencyGraph,symmetricObjectProperties,transitiveProperties);
                increaseAutomatonWithInversePropertyAutomaton(biggerPropertyAutomaton,getMirroredCopy(inversePropertyAutomaton));
                if (!completeAutomata.containsKey(propertyToBuildAutomatonFor))
                    finalizeConstruction(completeAutomata,propertyToBuildAutomatonFor,biggerPropertyAutomaton,symmetricObjectProperties,transitiveProperties);
                else
                    biggerPropertyAutomaton=completeAutomata.get(propertyToBuildAutomatonFor);
            }
            else {
                increaseWithDefinedInverseIfNecessary(propertyToBuildAutomatonFor,biggerPropertyAutomaton,inversePropertiesMap,individualAutomata);
                if (!completeAutomata.containsKey(propertyToBuildAutomatonFor))
                    finalizeConstruction(completeAutomata,propertyToBuildAutomatonFor,biggerPropertyAutomaton,symmetricObjectProperties,transitiveProperties);
                else
                    biggerPropertyAutomaton=completeAutomata.get(propertyToBuildAutomatonFor);
            }
            return biggerPropertyAutomaton;
        }
    }
    private void finalizeConstruction(Map<OWLObjectPropertyExpression,Automaton> completeAutomata,OWLObjectPropertyExpression propertyToBuildAutomatonFor,Automaton biggerPropertyAutomaton,Set<OWLObjectPropertyExpression> symmetricObjectProperties,Set<OWLObjectPropertyExpression> transitiveProperties) {
            if (transitiveProperties.contains(propertyToBuildAutomatonFor.getInverseProperty())) {
                Transition transition = new Transition(biggerPropertyAutomaton.terminals().iterator().next(),null,biggerPropertyAutomaton.initials().iterator().next());
                biggerPropertyAutomaton.addTransition(transition, "Could not create automaton for symmetric property: "+propertyToBuildAutomatonFor);
            }

        if (symmetricObjectProperties.contains (propertyToBuildAutomatonFor)) {
            Transition basicTransition=new Transition(biggerPropertyAutomaton.initials().iterator().next(),propertyToBuildAutomatonFor.getInverseProperty(),biggerPropertyAutomaton.terminals().iterator().next());
            automataConnector(biggerPropertyAutomaton,getMirroredCopy(biggerPropertyAutomaton),basicTransition);
        }
        Automaton bga=minimizeAndNormalizeAutomaton(biggerPropertyAutomaton);
        completeAutomata.put(propertyToBuildAutomatonFor,bga);
        completeAutomata.put(propertyToBuildAutomatonFor.getInverseProperty(),getMirroredCopy(bga));
    }
    protected void increaseWithDefinedInverseIfNecessary(OWLObjectPropertyExpression propertyToBuildAutomatonFor,Automaton leafPropertyAutomaton,Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> inversePropertiesMap,Map<OWLObjectPropertyExpression,Automaton> individualAutomata) {
        Set<OWLObjectPropertyExpression> inverses=inversePropertiesMap.get(propertyToBuildAutomatonFor);
        if (inverses!=null) {
            Automaton inversePropertyAutomaton=null;
            for (OWLObjectPropertyExpression inverse : inverses) {
                if (individualAutomata.containsKey(inverse) && !inverse.equals(propertyToBuildAutomatonFor)) {
                    inversePropertyAutomaton=individualAutomata.get(inverse);
                    increaseAutomatonWithInversePropertyAutomaton(leafPropertyAutomaton,inversePropertyAutomaton);
                }
            }
        }
        else if (individualAutomata.containsKey(propertyToBuildAutomatonFor.getInverseProperty())) {
            Automaton autoOfInvRole = individualAutomata.get(propertyToBuildAutomatonFor.getInverseProperty());
            increaseAutomatonWithInversePropertyAutomaton(leafPropertyAutomaton,autoOfInvRole);
        }
    }
    protected Automaton minimizeAndNormalizeAutomaton(Automaton automaton) {
        //This part of the code seemed to have a bug in an ontology given by Birte. The ontology created very large automata and was
        //extremely difficult to see where the bug was exactly. Either the ToDFA class has a bug or due to state renaming that ToDFA does
        //state names got mixed up later (a similar thing has happened before) however I could not detect something like that happening now.
        //Without this code the automata are about double in size than with the code which can cause performance issues in ontologies with
        //large and complex RIAs, which fortunately does not happen.
//        Reducer minimizerDeterminizer=new Reducer();
//        //if the automaton has more than 350-400 transitions it seems that the determiniser is very slow. In general this code does help to reduce the number of clauses produced.
//        if( automaton.delta().size() > 300 )
//            return automaton;
//        Normalizer normalizer=new Normalizer();
//        Automaton tempMinimizedAuto=minimizerDeterminizer.transform(automaton);
//        if (tempMinimizedAuto.delta().size()>=automaton.delta().size())
//            return automaton;
//        if (tempMinimizedAuto.initials().size()!=1 || tempMinimizedAuto.terminals().size()!=1)
//            tempMinimizedAuto=normalizer.transform(tempMinimizedAuto);
//        if (tempMinimizedAuto.delta().size()>automaton.delta().size())
            return automaton;
//        return tempMinimizedAuto;
    }
    protected void useStandardAutomataConnector(Automaton biggerPropertyAutomaton,Automaton smallerPropertyAutomaton,Transition transition) {
        Map<State,State> stateMapper=getDisjointUnion(biggerPropertyAutomaton,smallerPropertyAutomaton);

        State initialState=transition.start();
        State finalState=transition.end();

        State oldStartOfSmaller=stateMapper.get(smallerPropertyAutomaton.initials().iterator().next());
        State oldFinalOfSmaller=stateMapper.get(smallerPropertyAutomaton.terminals().iterator().next());

            Transition t1 = new Transition(initialState,null,oldStartOfSmaller);
            Transition t2 = new Transition(oldFinalOfSmaller,null,finalState);
            biggerPropertyAutomaton.addTransition(t1, "Could not build the Complete Automata of non-Simple Properties");
            biggerPropertyAutomaton.addTransition(t2, "Could not build the Complete Automata of non-Simple Properties");
    }
    protected void automataConnector(Automaton biggerPropertyAutomaton,Automaton smallerPropertyAutomaton,Transition transition) {
        useStandardAutomataConnector(biggerPropertyAutomaton,smallerPropertyAutomaton,transition);
    }
    protected Set<Transition> deltaToState(Automaton smallerPropertyAutomaton,State state) {
        Set<Transition> incommingTrans=new HashSet<>();
        for (Transition transition : smallerPropertyAutomaton.delta()) {
            if (transition.end().equals(state))
                incommingTrans.add(transition);
        }
        return incommingTrans;
    }
    protected Graph<OWLObjectPropertyExpression> buildPropertyOrdering(Collection<List<OWLObjectPropertyExpression>> simpleObjectPropertyInclusions,Collection<ComplexObjectPropertyInclusion> complexObjectPropertyInclusions,Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> equivalentPropertiesMap) {
        Graph<OWLObjectPropertyExpression> propertyDependencyGraph=new Graph<>();
        for (List<OWLObjectPropertyExpression> inclusion : simpleObjectPropertyInclusions)
            if (!inclusion.get(0).equals(inclusion.get(1)) && !inclusion.get(0).equals(inclusion.get(1).getInverseProperty()) && (equivalentPropertiesMap.get(inclusion.get(0))==null || !equivalentPropertiesMap.get(inclusion.get(0)).contains(inclusion.get(1))))
                propertyDependencyGraph.addEdge(inclusion.get(0),inclusion.get(1));
        for (OWLAxioms.ComplexObjectPropertyInclusion inclusion : complexObjectPropertyInclusions) {
            OWLObjectPropertyExpression owlSuperProperty=inclusion.m_superObjectProperty;
            OWLObjectPropertyExpression owlSubPropertyInChain=null;
            OWLObjectPropertyExpression[] owlSubProperties=inclusion.m_subObjectProperties;
            if (owlSubProperties.length!=2 && owlSuperProperty.equals(owlSubProperties[0]) && owlSuperProperty.equals(owlSubProperties[owlSubProperties.length-1]))
                throw new IllegalArgumentException("The given property hierarchy is not regular.");

            for (int i=0;i<owlSubProperties.length;i++) {
                owlSubPropertyInChain=owlSubProperties[i];

                if (owlSubProperties.length!=2 && i>0 && i<owlSubProperties.length-1 && (owlSubPropertyInChain.equals(owlSuperProperty) || (equivalentPropertiesMap.containsKey(owlSuperProperty) && equivalentPropertiesMap.get(owlSuperProperty).contains(owlSubPropertyInChain))))
                    throw new IllegalArgumentException("The given property hierarchy is not regular.");
                else if (owlSubPropertyInChain.getInverseProperty().equals(owlSuperProperty))
                    throw new IllegalArgumentException("The given property hierarchy is not regular.");
                else if (!owlSubPropertyInChain.equals(owlSuperProperty))
                    propertyDependencyGraph.addEdge(owlSubPropertyInChain,owlSuperProperty);
            }
        }
        return propertyDependencyGraph;
    }
    protected void checkForRegularity(Graph<OWLObjectPropertyExpression> propertyDependencyGraph,Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> equivalentPropertiesMap) {
        Graph<OWLObjectPropertyExpression> regularityCheckGraph=propertyDependencyGraph.clone();
        Graph<OWLObjectPropertyExpression> regularityCheckGraphTemp;

        boolean trimmed=false;
        do {
            trimmed=false;
            regularityCheckGraphTemp=regularityCheckGraph.clone();
            for (OWLObjectPropertyExpression prop : regularityCheckGraphTemp.getElements()) {
                for (OWLObjectPropertyExpression succProp : regularityCheckGraphTemp.getSuccessors(prop)) {
                    if (equivalentPropertiesMap.containsKey(prop) && equivalentPropertiesMap.get(prop).contains(succProp)) {
                        for (OWLObjectPropertyExpression succPropSucc : regularityCheckGraphTemp.getSuccessors(succProp)) {
                            if (!prop.equals(succPropSucc))
                                regularityCheckGraph.addEdge(prop,succPropSucc);
                        }
                        trimmed=true;
                        regularityCheckGraph.getSuccessors(prop).remove(succProp);
                    }
                }
            }
        } while (trimmed);

        regularityCheckGraph.transitivelyClose();

        for (OWLObjectPropertyExpression prop : regularityCheckGraph.getElements()) {
            Set<OWLObjectPropertyExpression> successors=regularityCheckGraph.getSuccessors(prop);
            if (successors.contains(prop) || successors.contains(prop.getInverseProperty()))
                throw new IllegalArgumentException("The given property hierarchy is not regular.\nThere is a cyclic dependency involving property "+prop);
        }
    }
    protected Map<OWLObjectPropertyExpression,Automaton> buildIndividualAutomata(Graph<OWLObjectPropertyExpression> complexPropertiesDependencyGraph,Collection<ComplexObjectPropertyInclusion> complexObjectPropertyInclusions,Map<OWLObjectPropertyExpression,Set<OWLObjectPropertyExpression>> equivalentPropertiesMap,Set<OWLObjectPropertyExpression> transitiveProperties) {
        Map<OWLObjectPropertyExpression,Automaton> automataMap=new HashMap<>();
        for (OWLAxioms.ComplexObjectPropertyInclusion inclusion : complexObjectPropertyInclusions) {
            OWLObjectPropertyExpression[] subObjectProperties=inclusion.m_subObjectProperties;
            OWLObjectPropertyExpression superObjectProperty=inclusion.m_superObjectProperty;
            Automaton automaton=null;
            State initialState=null;
            State finalState=null;
            if (!automataMap.containsKey(superObjectProperty)) {
                automaton=new Automaton();
                initialState=automaton.addState(true,false);
                finalState=automaton.addState(false,true);
                automaton.addTransition(new Transition(initialState,superObjectProperty,finalState), COULD_NOT_CREATE_AUTOMATON);
            }
            else {
                automaton=automataMap.get(superObjectProperty);
                initialState=automaton.initials().iterator().next();
                finalState=automaton.terminals().iterator().next();
            }
            // RR->R
            if (subObjectProperties.length==2 && subObjectProperties[0].equals(superObjectProperty) && subObjectProperties[1].equals(superObjectProperty)) {
                    automaton.addTransition(new Transition(finalState,null,initialState), COULD_NOT_CREATE_AUTOMATON);
                    transitiveProperties.add(superObjectProperty);
            }
            // R S2...Sn->R
            else if (subObjectProperties[0].equals(superObjectProperty)) {
                State fromState=finalState;
                OWLObjectPropertyExpression transitionLabel;
                for (int i=1;i<subObjectProperties.length-1;i++) {
                    transitionLabel=subObjectProperties[i];
                    if (equivalentPropertiesMap.containsKey(superObjectProperty) && equivalentPropertiesMap.get(superObjectProperty).contains(transitionLabel))
                        transitionLabel=superObjectProperty;
                        fromState=addNewTransition(automaton,fromState,transitionLabel);
                }
                    transitionLabel=subObjectProperties[subObjectProperties.length-1];
                    if (equivalentPropertiesMap.containsKey(superObjectProperty) && equivalentPropertiesMap.get(superObjectProperty).contains(transitionLabel))
                        transitionLabel=superObjectProperty;
                    automaton.addTransition(new Transition(fromState,transitionLabel,finalState), COULD_NOT_CREATE_AUTOMATON);
            }
            // S1...Sn-1 R->R
            else if (subObjectProperties[subObjectProperties.length-1].equals(superObjectProperty)) {
                State fromState=initialState;
                OWLObjectPropertyExpression transitionLabel;
                for (int i=0;i<subObjectProperties.length-2;i++) {
                    transitionLabel=subObjectProperties[i];
                    if (equivalentPropertiesMap.containsKey(superObjectProperty) && equivalentPropertiesMap.get(superObjectProperty).contains(transitionLabel))
                        transitionLabel=superObjectProperty;
                        fromState=addNewTransition(automaton,fromState,transitionLabel);
                }
                    transitionLabel=subObjectProperties[subObjectProperties.length-2];
                    if (equivalentPropertiesMap.containsKey(superObjectProperty) && equivalentPropertiesMap.get(superObjectProperty).contains(transitionLabel))
                        transitionLabel=superObjectProperty;
                    automaton.addTransition(new Transition(fromState,transitionLabel,initialState), COULD_NOT_CREATE_AUTOMATON);
            }
            // S1...Sn->R
            else {
                State fromState=initialState;
                OWLObjectPropertyExpression transitionLabel;
                for (int i=0;i<subObjectProperties.length-1;i++) {
                    transitionLabel=subObjectProperties[i];
                    if (equivalentPropertiesMap.containsKey(superObjectProperty) && equivalentPropertiesMap.get(superObjectProperty).contains(transitionLabel))
                        transitionLabel=superObjectProperty;
                        fromState=addNewTransition(automaton,fromState,transitionLabel);
                }
                    transitionLabel=subObjectProperties[subObjectProperties.length-1];
                    if (equivalentPropertiesMap.containsKey(superObjectProperty) && equivalentPropertiesMap.get(superObjectProperty).contains(transitionLabel))
                        transitionLabel=superObjectProperty;
                    automaton.addTransition(new Transition(fromState,transitionLabel,finalState), COULD_NOT_CREATE_AUTOMATON);
            }
            automataMap.put(superObjectProperty,automaton);
        }
        // For those transitive properties that other properties do not depend on other properties the automaton is complete.
        // So we also need to build the auto for the inverse of R unless Inv(R) has its own.
        for (ComplexObjectPropertyInclusion inclusion : complexObjectPropertyInclusions) {
            OWLObjectPropertyExpression superpropertyExpression=inclusion.m_superObjectProperty;
            OWLObjectPropertyExpression[] subpropertyExpression=inclusion.m_subObjectProperties;
            if (subpropertyExpression.length==2 && subpropertyExpression[0].equals(superpropertyExpression) && subpropertyExpression[1].equals(superpropertyExpression))
                if (!complexPropertiesDependencyGraph.getElements().contains(superpropertyExpression) && !automataMap.containsKey(superpropertyExpression.getInverseProperty())) {
                    complexPropertiesDependencyGraph.addEdge(superpropertyExpression,superpropertyExpression);
                    Automaton propertyAutomaton=automataMap.get(superpropertyExpression);
                    automataMap.put(superpropertyExpression.getInverseProperty(),getMirroredCopy(propertyAutomaton));
                }
        }
        // we always want to construct an automaton for the top object property since it might occur in queries
        // the axiomatisation at query time fails if we don't have the automaton        
        OWLDataFactory df=OWLManager.createOWLOntologyManager().getOWLDataFactory();
        OWLObjectProperty topOP=df.getOWLTopObjectProperty();
        if (!automataMap.containsKey(topOP)) {
                Automaton automaton=new Automaton();
                State initialState=automaton.addState(true,false);
                State finalState=automaton.addState(false,true);
                automaton.addTransition(new Transition(initialState,topOP,finalState), COULD_NOT_CREATE_AUTOMATON);
                automaton.addTransition(new Transition(finalState,null,initialState), COULD_NOT_CREATE_AUTOMATON);
                automataMap.put(topOP, automaton);
        }        
        return automataMap;
    }
    protected Map<State,State> getDisjointUnion(Automaton automaton1,Automaton automaton2) {
        Map<State,State> stateMapperUnionInverse=new HashMap<>();
        for (State stateObject : automaton2.states())
            stateMapperUnionInverse.put(stateObject,automaton1.addState(false,false));

        for (Transition transition : automaton2.delta()) {
            automaton1.addTransition(new Transition(stateMapperUnionInverse.get(transition.start()),transition.label(),stateMapperUnionInverse.get(transition.end())), "Could not create disjoint union of automata");
        }
        return stateMapperUnionInverse;
    }
    protected Automaton getMirroredCopy(Automaton automaton) {
        Automaton mirroredCopy=new Automaton();
        Map<State,State> map=new HashMap<>();
        for (State state : automaton.states()) {
            map.put(state,mirroredCopy.addState(state.isTerminal(),state.isInitial()));
        }
        for (Transition transition : automaton.delta()) {
                Object label = transition.label();
                if (label instanceof OWLObjectPropertyExpression) {
                    label = ((OWLObjectPropertyExpression)label).getInverseProperty();
                }
                mirroredCopy.addTransition(new Transition(map.get(transition.end()),label,map.get(transition.start())), null);
        }
        return mirroredCopy;
    }
    protected State addNewTransition(Automaton automaton,State fromState,OWLObjectPropertyExpression objectPropertyExpression) {
        OWLObjectPropertyExpression propertyOfChain=objectPropertyExpression;
        State toState=automaton.addState(false,false);
        automaton.addTransition(new Transition(fromState,propertyOfChain,toState), COULD_NOT_CREATE_AUTOMATON);
        return toState;
    }
}
