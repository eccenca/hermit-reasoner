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
import static org.junit.Assert.fail;

import org.junit.Test;
import org.semanticweb.HermiT.datatypes.xmlliteral.XMLLiteral;

/**
 * XML literals were canonicalized with Axiom, which dropped an attribute that came after another
 * in the opposite of the canonical order and replaced characters outside the BMP with question
 * marks. The JDK's canonicalization keeps both.
 */
public class XMLLiteralCanonicalizationTest {

    @Test
    public void shouldKeepAndSortAllAttributes() throws Exception {
        assertEquals("<a a=\"2\" b=\"1\"></a>", XMLLiteral.parse("<a b=\"1\"   a=\"2\" />").getXML());
    }

    @Test
    public void shouldKeepCharactersOutsideTheBMP() throws Exception {
        assertEquals("x😀y", XMLLiteral.parse("x😀y").getXML());
    }

    @Test
    public void shouldCanonicalizeAsBefore() throws Exception {
        assertEquals("<b>bold</b> a &lt; b <!-- c --><ex:a xmlns:ex=\"urn:x\"><ex:b></ex:b></ex:a>x &lt; y",
            XMLLiteral.parse("<b>bold</b> a &lt; b <!-- c --><ex:a xmlns:ex=\"urn:x\" xmlns:unused=\"urn:u\"><ex:b/></ex:a><![CDATA[x < y]]>").getXML());
    }

    @Test
    public void shouldRejectXMLThatIsNotWellFormed() {
        try {
            XMLLiteral.parse("<unclosed>");
            fail();
        }
        catch (Exception expected) {
            // expected
        }
    }
}
