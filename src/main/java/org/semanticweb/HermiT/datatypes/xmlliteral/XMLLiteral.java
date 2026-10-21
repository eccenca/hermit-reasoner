package org.semanticweb.HermiT.datatypes.xmlliteral;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;

import javax.xml.crypto.OctetStreamData;
import javax.xml.crypto.dsig.CanonicalizationMethod;
import javax.xml.crypto.dsig.TransformService;


/**
 * XML literal.
 */
public class XMLLiteral {
    private static final String ARBITRARY_TAG_CLOSE = "</arbitraryTag>";
    private static final String ARBITRARY_TAG = "<arbitraryTag>";
    protected final String m_xml;

    /**
     * @param xml xml
     */
    public XMLLiteral(String xml) {
        m_xml=xml;
    }
    /**
     * @return xml
     */
    public String getXML() {
        return m_xml;
    }
    @Override
    public boolean equals(Object that) {
        if (this==that)
            return true;
        if (!(that instanceof XMLLiteral))
            return false;
        return ((XMLLiteral)that).m_xml.equals(m_xml);
    }
    @Override
    public int hashCode() {
        return m_xml.hashCode();
    }
    @Override
    public String toString() {
        return m_xml;
    }
    /**
     * @param lexicalForm string to parse
     * @return parsed literal
     * @throws Exception if a canonicalization exception happens
     */
    public static XMLLiteral parse(String lexicalForm) throws Exception {
        String enclosedXML=ARBITRARY_TAG+lexicalForm+ARBITRARY_TAG_CLOSE;
        // exclusive canonicalization with comments, by the JDK: Axiom, which did it before, dropped an
        // attribute that came after another in the opposite of the canonical order (e.g. a="2" in
        // <a b="1" a="2"/>) and replaced characters outside the BMP with question marks
        checkWellFormed(enclosedXML);
        TransformService canonicalizer=TransformService.getInstance(CanonicalizationMethod.EXCLUSIVE_WITH_COMMENTS,"DOM");
        canonicalizer.init(null);
        OctetStreamData canonical=(OctetStreamData)canonicalizer.transform(new OctetStreamData(new ByteArrayInputStream(enclosedXML.getBytes(StandardCharsets.UTF_8))),null);
        byte[] result=readAll(canonical.getOctetStream());
        String canonicalXML=new String(result,StandardCharsets.UTF_8);
        assert canonicalXML.startsWith(ARBITRARY_TAG);
        assert canonicalXML.endsWith(ARBITRARY_TAG_CLOSE);
        canonicalXML=canonicalXML.substring(ARBITRARY_TAG.length(),canonicalXML.length()-ARBITRARY_TAG_CLOSE.length());
        return new XMLLiteral(canonicalXML);
    }

    /**
     * Throws an exception if the XML isn't well-formed. The parser of the canonicalization would
     * throw one too, but would also print the error to the standard error stream.
     */
    private static void checkWellFormed(String xml) throws Exception {
        javax.xml.parsers.DocumentBuilderFactory factory=javax.xml.parsers.DocumentBuilderFactory.newInstance();
        factory.setNamespaceAware(true);
        factory.setFeature(javax.xml.XMLConstants.FEATURE_SECURE_PROCESSING,true);
        factory.setFeature("http://apache.org/xml/features/disallow-doctype-decl",true);
        javax.xml.parsers.DocumentBuilder builder=factory.newDocumentBuilder();
        builder.setErrorHandler(new org.xml.sax.helpers.DefaultHandler() {
            @Override
            public void fatalError(org.xml.sax.SAXParseException exception) throws org.xml.sax.SAXException {
                throw exception;
            }
            @Override
            public void error(org.xml.sax.SAXParseException exception) throws org.xml.sax.SAXException {
                throw exception;
            }
        });
        builder.parse(new ByteArrayInputStream(xml.getBytes(StandardCharsets.UTF_8)));
    }
    /** InputStream.readAllBytes() is Java 9; this builds for Java 8 */
    private static byte[] readAll(InputStream input) throws java.io.IOException {
        ByteArrayOutputStream output=new ByteArrayOutputStream();
        byte[] buffer=new byte[4096];
        for (int read=input.read(buffer);read>=0;read=input.read(buffer))
            output.write(buffer,0,read);
        return output.toByteArray();
    }
}
