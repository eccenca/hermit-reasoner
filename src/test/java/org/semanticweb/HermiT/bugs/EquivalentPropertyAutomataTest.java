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
package org.semanticweb.HermiT.bugs;

import static org.junit.Assert.assertEquals;

import org.junit.Test;
import org.semanticweb.HermiT.ReasonerFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyCreationException;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

/**
 * The automata of equivalent properties are built for one representative: a property equivalent
 * to a transitive one got its automaton only if it had none of its own, and only after the others
 * were built, so a role chain with it used it as a single step, and with a transitive sub-property
 * of its own it wasn't transitive. A property declared the inverse of R counts as equivalent to the
 * inverse of R: it didn't get the inverse paths of a transitive sub-property of R.
 */
public class EquivalentPropertyAutomataTest {

    private static OWLReasoner reasoner(String... axioms) throws OWLOntologyCreationException {
        OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new StringDocumentSource(String.join("\n",
            "Prefix(:=<urn:test#>)", "Ontology(<urn:test>", String.join("\n", axioms), ")")));
        return new ReasonerFactory().createReasoner(o);
    }

    private static boolean transitive(OWLReasoner reasoner, String property) {
        OWLDataFactory df = OWLManager.getOWLDataFactory();
        return reasoner.isEntailed(df.getOWLTransitiveObjectPropertyAxiom(df.getOWLObjectProperty(IRI.create("urn:test#" + property))));
    }

    @Test
    public void shouldUseTheTransitivityOfAnEquivalentPropertyInAChain() throws OWLOntologyCreationException {
        // p(a,b), p(b,c) give p(a,c), with r(c,d) t(a,d), so a is a D
        assertEquals(false, reasoner("TransitiveObjectProperty(:q)", "EquivalentObjectProperties(:p :q)",
            "SubObjectPropertyOf(ObjectPropertyChain(:p :r) :t)", "ObjectPropertyDomain(:t :D)", "ObjectPropertyAssertion(:p :a :b)",
            "ObjectPropertyAssertion(:p :b :c)", "ObjectPropertyAssertion(:r :c :d)", "ClassAssertion(ObjectComplementOf(:D) :a)").isConsistent());
        // without the transitivity a path of two p is no p
        assertEquals(true, reasoner("EquivalentObjectProperties(:p :q)", "SubObjectPropertyOf(ObjectPropertyChain(:p :r) :t)",
            "ObjectPropertyDomain(:t :D)", "ObjectPropertyAssertion(:p :a :b)", "ObjectPropertyAssertion(:p :b :c)",
            "ObjectPropertyAssertion(:r :c :d)", "ClassAssertion(ObjectComplementOf(:D) :a)").isConsistent());
    }

    @Test
    public void shouldMakeAPropertyEquivalentToATransitiveOneTransitive() throws OWLOntologyCreationException {
        // r has a transitive sub-property of its own
        OWLReasoner reasoner = reasoner("TransitiveObjectProperty(:p)", "TransitiveObjectProperty(:q)", "SubObjectPropertyOf(:q :r)",
            "EquivalentObjectProperties(:r :p)");
        assertEquals(true, transitive(reasoner, "r"));
        assertEquals(true, transitive(reasoner, "p"));
        // equivalent through a chain into one of them
        reasoner = reasoner("SubObjectPropertyOf(:q :p)", "SubObjectPropertyOf(:p :q)", "InverseObjectProperties(:q :p)",
            "EquivalentObjectProperties(:r :q)", "SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r)");
        assertEquals(true, transitive(reasoner, "p"));
        assertEquals(true, transitive(reasoner, "q"));
        assertEquals(true, transitive(reasoner, "r"));
    }

    @Test
    public void shouldGiveADeclaredInverseTheInversePathsOfATransitiveSubProperty() throws OWLOntologyCreationException {
        // q(a,b), q(b,c) give q(a,c), so r(a,c) and p(c,a) for p the inverse of r
        assertEquals(false, reasoner("TransitiveObjectProperty(:q)", "SubObjectPropertyOf(:q :r)", "InverseObjectProperties(:p :r)",
            "ObjectPropertyAssertion(:q :a :b)", "ObjectPropertyAssertion(:q :b :c)",
            "ClassAssertion(ObjectAllValuesFrom(:p ObjectComplementOf(ObjectOneOf(:a))) :c)").isConsistent());
        // and the inverse of an equivalent of a transitive property is transitive
        assertEquals(true, transitive(reasoner("TransitiveObjectProperty(:p)", "EquivalentObjectProperties(:r :p)",
            "InverseObjectProperties(:r :s)"), "s"));
    }

    @Test
    public void shouldKeepAPropertyEquivalentToItsDeclaredInverse() throws OWLOntologyCreationException {
        // r [= p [= s with s the inverse of r: all three are equivalent and symmetric
        assertEquals(false, reasoner("TransitiveObjectProperty(:p)", "SubObjectPropertyOf(:p :s)", "SubObjectPropertyOf(:r :p)",
            "InverseObjectProperties(:r :s)", "ObjectPropertyDomain(:p :C)", "ObjectPropertyAssertion(:r :i :j)",
            "ClassAssertion(ObjectComplementOf(:C) :j)").isConsistent());
    }
}
