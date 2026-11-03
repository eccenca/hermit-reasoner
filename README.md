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

- With many individuals linked by properties and individuals referred to in class expressions
  (nominals), HermiT is slower than this fork of JFact: with all axiom generators of
  eccenca-reasoner, 20,000 pizzas linked to their toppings take 36 seconds, where JFact takes 30.
  Most of the time goes to the consistency check (7.5 seconds) and to the types (11 seconds), for
  which a model of the whole ABox that avoids the possible types is built and the possible
  instances of a class are tested together from scratch.
- With nominals and number restrictions, some tests search for a very long time: of 3,000 random
  test ontologies, three don't finish in 20 seconds. Two of them don't in HermiT 1.4.5.519 either
  (one took 7 seconds before 1.4.6.519-eccenca.12, with another order of the ground disjunctions);
  the third takes 7 seconds there and 24 here. This fork of JFact finishes all of them within 20
  seconds (since 5.0.4-eccenca.12).

## License

HermiT is licensed under the [GNU Lesser General Public License 3.0](http://www.gnu.org/licenses/lgpl-3.0.html) or later, and so are the changes in this fork.
