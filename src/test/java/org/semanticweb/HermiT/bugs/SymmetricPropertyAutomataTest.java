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

import static org.junit.Assert.assertTrue;

import org.junit.Test;
import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLNamedIndividual;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyCreationException;

/**
 * A set of equivalent properties with a property and its inverse (here r = s, s symmetric and q the
 * inverse of r, so all of them equal their inverses) got the automaton of a symmetric property: the
 * union of the automaton and its mirrored copy, which covers S ... and ... inv(S) but not
 * inv(S) ... S. With the chain q o p [= s, s(i5, i5) and p(i5, i4), s(i4, i4) was missed. The set
 * now has a representative too, which stands for the inverses of the members, and the chains with
 * it as the super-property are mirrored.
 */
public class SymmetricPropertyAutomataTest {

    @Test
    public void shouldFindTheValuesThroughTheChainInBothDirections() throws OWLOntologyCreationException {
        OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new StringDocumentSource(String.join("\n",
            "Prefix(:=<urn:f#>)", "Ontology(<urn:test>",
            "SubObjectPropertyOf(:s :r)", "SubObjectPropertyOf(:r :s)", "InverseObjectProperties(:r :q)",
            "SubObjectPropertyOf(ObjectPropertyChain(:q :p) :s)", "SymmetricObjectProperty(:s)",
            "ObjectPropertyAssertion(:s :i5 :i5)", "ObjectPropertyAssertion(:p :i5 :i4)", ")")));
        OWLDataFactory df = o.getOWLOntologyManager().getOWLDataFactory();
        Reasoner reasoner = new Reasoner(new Configuration(), o);
        OWLNamedIndividual i4 = df.getOWLNamedIndividual(IRI.create("urn:f#i4"));
        OWLNamedIndividual i5 = df.getOWLNamedIndividual(IRI.create("urn:f#i5"));
        for (String name : new String[] { "q", "r", "s" }) {
            OWLObjectProperty property = df.getOWLObjectProperty(IRI.create("urn:f#" + name));
            assertTrue(name, reasoner.isEntailed(df.getOWLObjectPropertyAssertionAxiom(property, i4, i4)));
            assertTrue(name, reasoner.isEntailed(df.getOWLObjectPropertyAssertionAxiom(property, i4, i5)));
            assertTrue(name, reasoner.getObjectPropertyValues(i4, property).containsEntity(i4));
        }
        reasoner.dispose();
    }
}
