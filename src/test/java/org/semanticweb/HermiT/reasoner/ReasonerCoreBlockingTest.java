package org.semanticweb.HermiT.reasoner;

import java.util.Random;
import java.util.stream.Collectors;

import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Configuration.BlockingSignatureCacheType;
import org.semanticweb.HermiT.Configuration.BlockingStrategyType;
import org.semanticweb.HermiT.Configuration.DirectBlockingType;
@SuppressWarnings("javadoc")
public class ReasonerCoreBlockingTest extends ReasonerTest {

    public ReasonerCoreBlockingTest(String name) {
        super(name);
    }

    @Override
    protected Configuration getConfiguration() {
        Configuration c = super.getConfiguration();
        c.blockingStrategyType = BlockingStrategyType.SIMPLE_CORE;
        c.directBlockingType = DirectBlockingType.SINGLE;
        c.blockingSignatureCacheType = BlockingSignatureCacheType.NOT_CACHED;
        // c.tableauMonitorType=TableauMonitorType.DEBUGGER_HISTORY_ON;
        return c;
    }

    /**
     * Many nodes with the same core label (transitive part-of with an inverse, part-of in definitions, and a dense,
     * cyclic graph of existentials) make core blocking go through many validations, most of them leaving
     * unchanged blocks out.
     */
    public void testManyValidations1() throws Exception {
        assertHierarchyOfDefaultBlocking(partOfGraph(8,2,1));
    }

    public void testManyValidations2() throws Exception {
        assertHierarchyOfDefaultBlocking(partOfGraph(12,2,1));
    }

    /**
     * A parent with an at-least concept on a negated concept: whether a blocked child satisfies it depends on more
     * than the atomic concepts of the child's blocker. From the random test corpus (r11_0721), where the types of
     * the individuals didn't come out at all.
     */
    public void testNegatedAtLeastConcept() throws Exception {
        String axioms="SubClassOf(:C0 ObjectMinCardinality(3 :q)) "
                + "SubClassOf(:C2 :C5) "
                + "SubClassOf(:C1 :C2) "
                + "EquivalentClasses(:C3 ObjectUnionOf(ObjectOneOf(:i7 :i1 :i6) ObjectSomeValuesFrom(:r ObjectAllValuesFrom(:r :C1)))) "
                + "EquivalentClasses(:C0 ObjectIntersectionOf(ObjectAllValuesFrom(:q :C4) :C3 ObjectSomeValuesFrom(:r ObjectMaxCardinality(1 :s)))) "
                + "SubClassOf(:C2 ObjectMinCardinality(1 :r)) "
                + "EquivalentClasses(:C6 ObjectSomeValuesFrom(:r :C3)) "
                + "EquivalentClasses(:C2 ObjectAllValuesFrom(:p ObjectUnionOf(ObjectAllValuesFrom(:q :C4) :C3))) "
                + "SubClassOf(:C0 ObjectComplementOf(:C1)) "
                + "InverseObjectProperties(:p :q) "
                + "ClassAssertion(ObjectUnionOf(ObjectOneOf(:i9 :i0 :i2) :C2 :C6) :i8) "
                + "ClassAssertion(ObjectUnionOf(:C0 ObjectHasValue(:r :i3)) :i9) "
                + "ClassAssertion(ObjectComplementOf(:C3) :i9) "
                + "ObjectPropertyAssertion(:r :i6 :i3) "
                + "ClassAssertion(ObjectOneOf(:i8 :i3) :i2)";
        loadOntologyWithAxioms(axioms);
        createReasoner(new Configuration(),null);
        String expected=getTypesAsText();
        for (BlockingStrategyType blockingStrategyType : new BlockingStrategyType[] { BlockingStrategyType.SIMPLE_CORE,BlockingStrategyType.COMPLEX_CORE }) {
            Configuration c=getConfiguration();
            c.blockingStrategyType=blockingStrategyType;
            createReasoner(c,null);
            assertEquals(blockingStrategyType.toString(),expected,getTypesAsText());
        }
    }

    protected String getTypesAsText() {
        return m_ontology.individualsInSignature().sorted()
            .map(i -> i+" "+m_reasoner.getTypes(i,false).entities().sorted().map(Object::toString).collect(Collectors.joining(" ")))
            .collect(Collectors.joining("\n"));
    }

    /**
     * @param axioms axioms
     * @throws Exception if the ontology can't be loaded
     */
    protected void assertHierarchyOfDefaultBlocking(String axioms) throws Exception {
        loadOntologyWithAxioms(axioms);
        createReasoner(new Configuration(),null);
        String expected=getHierarchiesAsText();
        for (BlockingStrategyType blockingStrategyType : new BlockingStrategyType[] { BlockingStrategyType.SIMPLE_CORE,BlockingStrategyType.COMPLEX_CORE }) {
            Configuration c=getConfiguration();
            c.blockingStrategyType=blockingStrategyType;
            createReasoner(c,null);
            assertEquals(blockingStrategyType.toString(),expected,getHierarchiesAsText());
        }
    }

    /**
     * @return classes C0 to Cn-1, each with three synapse and one part-of successor and a superclass, chosen at
     *         random, and definitions D0 to Dd-1 of the form Ci and some part-of Cj
     */
    protected static String partOfGraph(int classes,int definitions,long seed) {
        Random random=new Random(seed);
        StringBuilder axioms=new StringBuilder();
        axioms.append("TransitiveObjectProperty(:partOf) InverseObjectProperties(:partOf :hasPart) ");
        axioms.append("SubObjectPropertyOf(:partOf :overlaps) SubObjectPropertyOf(:synapse :overlaps) ");
        for (int i=0;i<classes;i++) {
            for (int k=0;k<3;k++)
                axioms.append("SubClassOf(:C"+i+" ObjectSomeValuesFrom(:synapse :C"+random.nextInt(classes)+")) ");
            axioms.append("SubClassOf(:C"+i+" ObjectSomeValuesFrom(:partOf :C"+random.nextInt(classes)+")) ");
            if (i>0)
                axioms.append("SubClassOf(:C"+i+" :C"+random.nextInt(i)+") ");
        }
        for (int k=0;k<definitions;k++)
            axioms.append("EquivalentClasses(:D"+k+" ObjectIntersectionOf(:C"+random.nextInt(classes)+" ObjectSomeValuesFrom(:partOf :C"+random.nextInt(classes)+"))) ");
        return axioms.toString();
    }

    public void testExpansion() throws Exception {
        String axioms = "SubClassOf(:B ObjectSomeValuesFrom(:r :D)) "
                + "SubClassOf(owl:Thing ObjectMaxCardinality(1 :r :C))" + "SubClassOf(:D :C)"
                + "SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:r) :B))" + "ClassAssertion(:C :a)"
                + "ClassAssertion(:A :a)";
        loadReasonerWithAxioms(axioms);
        assertABoxSatisfiable(true);
    }

    @Override
    public void testWidmann2() throws Exception {
        // <r>q;
        // <r->[r-][r][r][r]p
        String axioms = "SubClassOf(owl:Thing ObjectSomeValuesFrom(:r :q)) " + "InverseObjectProperties(:r :r-)"
                + "SubClassOf(owl:Thing ObjectSomeValuesFrom(:r- ObjectAllValuesFrom(:r- ObjectAllValuesFrom(:r ObjectAllValuesFrom(:r ObjectAllValuesFrom(:r :p)))))) "
                + "ClassAssertion(ObjectSomeValuesFrom(:r- ObjectComplementOf(:p)) :a)";
        loadReasonerWithAxioms(axioms);
        //
        // OWLDataFactory df =
        // OWLManager.createOWLOntologyManager().getOWLDataFactory();
        // OWLClassExpression p =
        // df.getOWLClass(IRI.create("file:/c/test.owl#p"));
        // OWLObjectProperty invr =
        // df.getOWLObjectProperty(IRI.create("file:/c/test.owl#r-"));
        //
        // OWLClassExpression desc = df.getOWLObjectSomeValuesFrom(invr,
        // df.getOWLObjectComplementOf(p));
        // assertSatisfiable(desc,false);
        assertABoxSatisfiable(false);
    }

    @Override
    public void testDependencyDisjunctionMergingBug() {
        // not yet compatible with core blocking
    }

    @Override
    public void testIanT6() throws Exception {
        StringBuilder buffer = new StringBuilder();
        buffer.append("InverseObjectProperties(:r :r-)");
        buffer.append("InverseObjectProperties(:f :f-)");
        buffer.append("TransitiveObjectProperty(:r)");
        buffer.append("SubObjectPropertyOf(:f :r)");
        buffer.append("FunctionalObjectProperty(:f)");
        buffer.append("EquivalentClasses(:d ObjectIntersectionOf(:c ObjectSomeValuesFrom(:f ObjectComplementOf(:c))))");
        buffer.append(
                "ClassAssertion(ObjectIntersectionOf(ObjectComplementOf(:c) ObjectSomeValuesFrom(:f- :d) ObjectAllValuesFrom(:r- ObjectSomeValuesFrom(:f- :d))) :a)");
        loadReasonerWithAxioms(buffer.toString());

        // OWLClassExpression c =
        // m_dataFactory.getOWLClass(IRI.create("file:/c/test.owl#c"));
        // OWLClassExpression d =
        // m_dataFactory.getOWLClass(IRI.create("file:/c/test.owl#d"));
        // OWLObjectProperty invr =
        // m_dataFactory.getOWLObjectProperty(IRI.create("file:/c/test.owl#r-"));
        // OWLObjectProperty invf =
        // m_dataFactory.getOWLObjectProperty(IRI.create("file:/c/test.owl#f-"));
        //
        // OWLClassExpression desc = m_dataFactory.getOWLObjectIntersectionOf(
        // m_dataFactory.getOWLObjectComplementOf(c),
        // m_dataFactory.getOWLObjectSomeValuesFrom(invf, d),
        // m_dataFactory.getOWLObjectAllValuesFrom(invr,
        // m_dataFactory.getOWLObjectSomeValuesFrom(invf, d))
        // );
        // assertSatisfiable(desc,false);
        assertABoxSatisfiable(false);
    }

    @Override
    public void testIanT9() throws Exception {
        StringBuilder buffer = new StringBuilder();
        buffer.append("InverseObjectProperties(:successor :successor-)");
        buffer.append("TransitiveObjectProperty(:descendant)");
        buffer.append("SubObjectPropertyOf(:successor :descendant)");
        buffer.append("InverseFunctionalObjectProperty(:successor)");
        buffer.append("SubClassOf(:root ObjectComplementOf(ObjectSomeValuesFrom(:successor- owl:Thing)))");
        buffer.append(
                "SubClassOf(:Infinite-Tree-Node ObjectIntersectionOf(:node ObjectSomeValuesFrom(:successor :Infinite-Tree-Node)))");
        buffer.append("SubClassOf(:Infinite-Tree-Root ObjectIntersectionOf(:Infinite-Tree-Node :root))");
        buffer.append(
                "ClassAssertion(ObjectIntersectionOf(:Infinite-Tree-Root ObjectAllValuesFrom(:descendant ObjectSomeValuesFrom(:successor- :root))) :a)");
        loadReasonerWithAxioms(buffer.toString());
        // assertSatisfiable("file:/c/test.owl#Infinite-Tree-Root",true);
        //
        // OWLClassExpression itr =
        // m_dataFactory.getOWLClass(IRI.create("file:/c/test.owl#Infinite-Tree-Root"));
        // OWLClassExpression root =
        // m_dataFactory.getOWLClass(IRI.create("file:/c/test.owl#root"));
        // OWLObjectProperty descendant =
        // m_dataFactory.getOWLObjectProperty(IRI.create("file:/c/test.owl#descendant"));
        // OWLObjectProperty invsuccessor =
        // m_dataFactory.getOWLObjectProperty(IRI.create("file:/c/test.owl#successor-"));
        //
        // // [and Infinite-Tree-Root [all descendant [some successor- root]]]
        // OWLClassExpression desc =
        // m_dataFactory.getOWLObjectIntersectionOf(
        // itr,
        // m_dataFactory.getOWLObjectAllValuesFrom(descendant,
        // m_dataFactory.getOWLObjectSomeValuesFrom(invsuccessor, root)
        // )
        // );
        // assertSatisfiable(desc,false);
        assertABoxSatisfiable(false);
    }
}
