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
import static org.junit.Assert.assertTrue;

import java.util.stream.Collectors;

import org.junit.Test;
import org.semanticweb.HermiT.ReasonerFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLNamedIndividual;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyCreationException;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

/**
 * The queries for property values went down the property hierarchy from the property to its
 * sub-properties; a possible value that turned out not to be one of a sub-property became a
 * possible value of the super-properties, which had been processed already: the query missed it,
 * and only the next one found it. E.g. with r [= q, r(i3, i4), q(i3, i7) and i6 one of i4 and i7,
 * i6 is a q-value of i3, but the first query didn't give it, and the entailment of q(i3, i6) was
 * false.
 */
public class PropertyValuesOrderTest {

    private static final String NS = "urn:test#";

    private static OWLReasoner reasoner() throws OWLOntologyCreationException {
        OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new StringDocumentSource(String.join("\n",
            "Prefix(:=<" + NS + ">)", "Ontology(<urn:test>", "SubObjectPropertyOf(:r :q)", "ObjectPropertyAssertion(:r :i3 :i4)",
            "ObjectPropertyAssertion(:q :i3 :i7)", "ClassAssertion(ObjectOneOf(:i4 :i7) :i6)", "SameIndividual(:i1 :i3)", ")")));
        return new ReasonerFactory().createReasoner(o);
    }

    private static OWLNamedIndividual i(String name) {
        return OWLManager.getOWLDataFactory().getOWLNamedIndividual(IRI.create(NS + name));
    }

    @Test
    public void shouldFindAllValuesInTheFirstQuery() throws OWLOntologyCreationException {
        OWLObjectProperty q = OWLManager.getOWLDataFactory().getOWLObjectProperty(IRI.create(NS + "q"));
        OWLReasoner reasoner = reasoner();
        assertEquals("i4 i6 i7", reasoner.getObjectPropertyValues(i("i1"), q).entities().map(x -> x.getIRI().getShortForm()).sorted().collect(Collectors.joining(" ")));
        reasoner = reasoner();
        OWLDataFactory df = OWLManager.getOWLDataFactory();
        assertTrue(reasoner.getObjectPropertyValues(i("i6"), df.getOWLObjectInverseOf(q)).containsEntity(i("i3")));
        reasoner = reasoner();
        assertTrue(reasoner.isEntailed(df.getOWLObjectPropertyAssertionAxiom(q, i("i3"), i("i6"))));
    }
}
