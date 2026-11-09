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

## Blocking strategies

HermiT's default blocking stops expanding a node when an earlier node has the same label. In some large ontologies with definitions like `A EquivalentTo B and (part_of some C)` over a transitive `part_of`, nearly every node gets a label of its own. One example is the Drosophila anatomy ontology behind `ore_ont_9944` and `ore_ont_11311` of the ORE 2015 corpus. The default blocking then hardly ever applies, and the model of a single test grows until memory runs out.

Core blocking (`Configuration.blockingStrategyType` `SIMPLE_CORE` or `COMPLEX_CORE`) compares fewer concepts and validates each block afterwards. With the validation changes listed under Unreleased in the changelog, it classifies both ontologies (`ore_ont_9944`: about 15 minutes) with the same hierarchy as Konclude.

On the 14 ontologies of the ORE 2015 classification corpus that HermiT didn't classify within the corpus time limit, or that no reasoner classified, with 1 hour and 16 GB each:

| ontology | default blocking | core, 1.4.6.519-eccenca.13 | core, with the validation changes |
|---|---|---|---|
| `ore_ont_9944` | out of memory | timeout | done, 895 s |
| `ore_ont_11311` | out of memory | timeout | done, 627 s |
| `ore_ont_11460` | done, 391 s | done, 629 s | done, 618 s |
| `ore_ont_15846` | done, 554 s | done, 1,530 s | done, 1,222 s |
| `ore_ont_7581` | done, 237 s | timeout | timeout (39,801 of 72,991 classes) |
| `ore_ont_7246` | timeout, 70% done | timeout | timeout, under 1% done |
| `ore_ont_3215` | timeout (495 of 54,975 classes) | timeout (571) | timeout (1,284) |
| `ore_ont_7914` | timeout (225 of 17,682 classes) | timeout (188) | timeout (188) |
| `ore_ont_9724` | out of memory | timeout, no class classified | timeout, no class classified |
| `ore_ont_9663` | out of memory | timeout (2 of 58,194 classes) | timeout, no class classified |
| `ore_ont_14817` | timeout, no class classified | timeout (9 of 58,366 classes) | timeout, no class classified |
| `ore_ont_4669` | out of memory | out of memory | out of memory |
| `ore_ont_10621` | timeout (14,970 of 41,649 classes, about 2.8 hours in all) | done, 1,081 s | done, 1,047 s |
| `ore_ont_1194` | out of memory | out of memory | out of memory |

Every hierarchy that was finished is the same as Konclude's. For `ore_ont_10621`, the test tool first ran out of memory writing the hierarchy, as it wrote an axiom for every pair of its 33,434 unsatisfiable classes; its times are from a run with that fixed.

Core blocking doesn't replace the default. On the other 301 ontologies of the ORE 2015 classification corpus, it gives the same results but takes about three times as long in all. 35 ontologies take more than twice as long, and 8 that the default blocking classifies in 5 to 256 seconds don't finish within 600. So the default stays. The recommendation:

1. Make the blocking strategy a setting of eccenca-reasoner and of cmem-plugin-reason, to be chosen for ontologies on which the default blocking runs out of memory.
2. Only if such ontologies are common in practice: fall back automatically. A test would start with the default blocking and be redone with core blocking once its model grows past a limit. On a 225-axiom extract of `ore_ont_9944`, one test needs 313,584 nodes with the default blocking and 380 with core blocking. Setting the limit needs measurements of how large models normally get.

## Known issues

- With the default blocking, HermiT runs out of memory on some large ontologies that core blocking classifies (see above).

On the random test ontologies (3,000 with nominals, and 2,000 with many property axioms), HermiT gives the same results as this fork of JFact, and finishes on all of them within 20 seconds (since 1.4.6.519-eccenca.13), apart from those whose property axioms aren't regular, which it rejects.

## License

HermiT is licensed under the [GNU Lesser General Public License 3.0](http://www.gnu.org/licenses/lgpl-3.0.html) or later, and so are the changes in this fork.
