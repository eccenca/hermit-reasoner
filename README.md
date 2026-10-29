# HermiT, with fixes

This is a fork of [HermiT](https://github.com/owlcs/hermit-reasoner), the OWL 2 DL reasoner, for OWLAPI 5, by eccenca GmbH. It fixes bugs that make HermiT 1.4.5.519 give wrong or incomplete results and makes it faster with many individuals, for use in eccenca-reasoner, the reasoner of the Corporate Memory plugin [cmem-plugin-reason](https://github.com/eccenca/cmem-plugin-reason). The changes are listed in [CHANGELOG.md](CHANGELOG.md).

It is based on the `master` branch of owlcs/hermit-reasoner at df7e00b9, which is HermiT 1.4.5.519 plus an unreleased fix of class expression simplification for OWLAPI 5. Each change is meant to be proposed upstream; once all of them are merged and released, this fork is no longer needed.

## Branches

- `master`: upstream, unchanged.
- `run-wg-tests`: `master` with the test setup fixed, so that all tests run, including the W3C OWL 2 test cases on JDK 24 and later. Each change was made on a branch of its own from here, with a regression test where possible, and merged into `develop`; two of them build on another change to the same code, which their commit messages name.
- `develop`: `run-wg-tests` with all changes merged, plus this README and the changelog. Releases of the fork are built from here.

## Versions

Releases of the fork are versioned as `<upstream version>-eccenca.<n>`, e.g. `1.4.6.519-eccenca.1`, so that they can't be mistaken for upstream releases. `Reasoner.getReasonerVersion()` gives the numbers before the suffix.

## Building

```
mvn package
```

The test suite passes. Test 11 of `OWLLinkTest.testBobTests` is left out: its test file `11.owl` has an empty `owl:unionOf` and `owl:intersectionOf`, which OWLAPI 5.5.1 can't load ([owlcs/owlapi#951](https://github.com/owlcs/owlapi/issues/951)). To build without running the tests, use `mvn package -DskipTests`.

Three system properties check the faster ways of this fork against slower ones, which makes HermiT slow; the test suite passes with all of them:

- `org.semanticweb.HermiT.verifyBlocking=true`: every update of the blocking status is checked against a computation from scratch.
- `org.semanticweb.HermiT.verifyExistentials=true`: every search for existentials to expand is checked against all nodes.
- `org.semanticweb.HermiT.verifyABoxModel=true`: every test that starts from the model of the ABox is done from scratch too, and the results are compared.
- `org.semanticweb.HermiT.verifyTypesIndex=true`: every lookup of the concepts an individual is a known or possible instance of is checked against a search of the whole hierarchy.

## Known issues

- With a set of equivalent properties that contains a property and its inverse (a symmetric
  property, e.g. `p` equivalent to `inverse(p)` through other equivalences), property values can be
  missed: in 3 of 2,000 random test ontologies with many property axioms, HermiT gives fewer values
  than JFact. The automata of such sets are built as in HermiT 1.4.5.519.
- With many individuals linked by properties and individuals referred to in class expressions
  (nominals), some queries are slow: the characteristics of properties that aren't simple (e.g.
  transitive ones) are tested over the whole ABox from scratch, and the first query for property
  values sets up the relations of the properties in time that grows faster than linearly. With
  all axiom generators of eccenca-reasoner, 20,000 pizzas linked to their toppings take 337
  seconds, where this fork of JFact takes 32.
- On one random test ontology, a test of two individuals being the same takes more than two
  minutes; it is only reached when the object property hierarchy is computed.

## License

HermiT is licensed under the [GNU Lesser General Public License 3.0](http://www.gnu.org/licenses/lgpl-3.0.html) or later, and so are the changes in this fork.
