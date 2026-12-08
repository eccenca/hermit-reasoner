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
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyCreationException;

/**
 * When the automaton of the inverse of a property was built before the property's own, and only the
 * property had sub-properties, the inverse got the automaton of a property without sub-properties,
 * and its mirrored copy became the automaton of the property, which lost its sub-properties. Here
 * the chain with the inverse of RO_0002202 does that (the order depends on the hash codes, so the
 * axioms are those of ore_ont_9663 of the ORE 2015 corpus that are needed for it): RO_0002202 lost
 * RO_0002225 with its chain, and UBERON_0001616 was no longer below UBERON_0010314. The automaton of
 * such an inverse is now the mirrored copy of the property's. The second test has a declared inverse
 * in the chain, which gives the same once declared inverses are replaced by the inverse.
 */
public class InversePropertyAutomataTest {

    @Test
    public void shouldKeepTheSubPropertiesOfAPropertyWhoseInverseIsBuiltFirst() throws OWLOntologyCreationException {
        check("SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(:RO_0002202) :BFO_0000050) :RO_0002255)");
    }

    @Test
    public void shouldKeepTheSubPropertiesOfAPropertyWhoseDeclaredInverseIsBuiltFirst() throws OWLOntologyCreationException {
        check("InverseObjectProperties(:RO_0002203 :RO_0002202)", "SubObjectPropertyOf(ObjectPropertyChain(:RO_0002203 :BFO_0000050) :RO_0002255)");
    }

    private static void check(String... chainWithTheInverse) throws OWLOntologyCreationException {
        OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new StringDocumentSource(String.join("\n",
            "Prefix(:=<http://purl.obolibrary.org/obo/>)", "Ontology(<urn:test>",
            "SubObjectPropertyOf(:RO_0002202 :RO_0002254)", "SubObjectPropertyOf(:RO_0002225 :RO_0002202)",
            "TransitiveObjectProperty(:RO_0002254)",
            "SubObjectPropertyOf(ObjectPropertyChain(:RO_0002207 :BFO_0000050) :RO_0002225)",
            String.join("\n", chainWithTheInverse),
            "SubClassOf(:UBERON_0000119 :UBERON_0000479)", "SubClassOf(:UBERON_0000479 :UBERON_0000061)",
            "EquivalentClasses(:UBERON_0000483 ObjectIntersectionOf(:UBERON_0000119 ObjectSomeValuesFrom(:BFO_0000051 :CL_0000066)))",
            "EquivalentClasses(:UBERON_0001616 ObjectIntersectionOf(:UBERON_0001637 ObjectSomeValuesFrom(:RO_0002207 :UBERON_0003118)))",
            "SubClassOf(:UBERON_0001637 :UBERON_0001981)", "SubClassOf(:UBERON_0001981 :UBERON_0007500)",
            "SubClassOf(:UBERON_0002539 ObjectSomeValuesFrom(:RO_0002254 :UBERON_0002342))",
            "EquivalentClasses(:UBERON_0003118 ObjectIntersectionOf(:UBERON_0004363 ObjectSomeValuesFrom(:BFO_0000050 :UBERON_0004362)))",
            "EquivalentClasses(:UBERON_0003914 ObjectIntersectionOf(:UBERON_0000483 ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/uberon/composite-metazoan#has_quality> :PATO_0001873)))",
            "SubClassOf(:UBERON_0004363 ObjectSomeValuesFrom(:BFO_0000050 :UBERON_0002539))",
            "SubClassOf(:UBERON_0007500 :UBERON_0003914)",
            "EquivalentClasses(:UBERON_0010314 ObjectIntersectionOf(:UBERON_0000061 ObjectSomeValuesFrom(:RO_0002254 :UBERON_0002342)))",
            ")")));
        OWLDataFactory df = o.getOWLOntologyManager().getOWLDataFactory();
        Reasoner reasoner = new Reasoner(new Configuration(), o);
        assertTrue(reasoner.isEntailed(df.getOWLSubClassOfAxiom(df.getOWLClass(IRI.create("http://purl.obolibrary.org/obo/UBERON_0001616")),
            df.getOWLClass(IRI.create("http://purl.obolibrary.org/obo/UBERON_0010314")))));
        reasoner.dispose();
    }
}
