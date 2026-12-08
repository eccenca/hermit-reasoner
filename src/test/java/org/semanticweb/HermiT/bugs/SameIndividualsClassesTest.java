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

import java.util.Arrays;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import org.junit.Test;
import org.semanticweb.HermiT.ReasonerFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.InferenceType;
import org.semanticweb.owlapi.reasoner.OWLReasoner;

/**
 * Merging two equivalence classes of individuals extended the class only for one member, so the
 * others kept an incomplete one: i17 is i2 (r is functional), and i16 is i2 (i2 has at most one
 * p-successor), but i16 was only found the same as i17.
 */
public class SameIndividualsClassesTest {

    private static final String NS = "urn:test#";

    @Test
    public void shouldGiveEveryMemberTheWholeClass() throws OWLOntologyCreationException {
        for (boolean precompute : new boolean[] { true, false }) {
            for (int run = 0; run < 10; run++) {
                OWLOntologyManager man = OWLManager.createOWLOntologyManager();
                OWLDataFactory df = man.getOWLDataFactory();
                OWLOntology ont = man.createOntology(IRI.create("urn:test"));
                OWLObjectProperty p = prop(df, "p"), q = prop(df, "q"), r = prop(df, "r"), s = prop(df, "s");
                OWLClass c0 = df.getOWLClass(IRI.create(NS + "C0")), c2 = df.getOWLClass(IRI.create(NS + "C2"));
                OWLNamedIndividual i2 = ind(df, "i2"), i16 = ind(df, "i16"), i17 = ind(df, "i17"), i18 = ind(df, "i18");
                ont.add(df.getOWLInverseObjectPropertiesAxiom(p, q));
                ont.add(df.getOWLFunctionalObjectPropertyAxiom(r));
                ont.add(df.getOWLEquivalentClassesAxiom(c2, df.getOWLObjectUnionOf(
                    df.getOWLObjectSomeValuesFrom(s, c0), df.getOWLObjectHasValue(q, i17))));
                ont.add(df.getOWLSubClassOfAxiom(c2, df.getOWLObjectMaxCardinality(1, p)));
                ont.add(df.getOWLObjectPropertyAssertionAxiom(q, i16, i2));
                ont.add(df.getOWLClassAssertionAxiom(df.getOWLObjectHasValue(q, i2), i17));
                ont.add(df.getOWLObjectPropertyAssertionAxiom(r, i18, i17));
                ont.add(df.getOWLObjectPropertyAssertionAxiom(r, i18, i2));
                OWLReasoner reasoner = new ReasonerFactory().createReasoner(ont);
                if (precompute)
                    reasoner.precomputeInferences(InferenceType.CLASS_ASSERTIONS, InferenceType.SAME_INDIVIDUAL);
                Set<String> all = new TreeSet<>(Arrays.asList("i16", "i17", "i2"));
                for (OWLNamedIndividual i : new OWLNamedIndividual[] { i2, i16, i17 })
                    assertEquals(all, reasoner.getSameIndividuals(i).entities().map(e -> e.getIRI().getShortForm())
                        .collect(Collectors.toCollection(TreeSet::new)));
            }
        }
    }

    private static OWLObjectProperty prop(OWLDataFactory df, String name) {
        return df.getOWLObjectProperty(IRI.create(NS + name));
    }

    private static OWLNamedIndividual ind(OWLDataFactory df, String name) {
        return df.getOWLNamedIndividual(IRI.create(NS + name));
    }
}
