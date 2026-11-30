# HermiT, with fixes

This is a fork of [HermiT](https://github.com/owlcs/hermit-reasoner), the OWL 2 DL reasoner, for OWLAPI 5, by eccenca GmbH. It fixes bugs that make HermiT 1.4.5.519 give wrong or incomplete results and makes it faster with many individuals and with large ontologies, for use in eccenca-reasoner, the reasoner of the Corporate Memory plugin [cmem-plugin-reason](https://github.com/eccenca/cmem-plugin-reason). The changes are listed in [CHANGELOG.md](CHANGELOG.md).

It is based on the `master` branch of owlcs/hermit-reasoner at df7e00b9, which is HermiT 1.4.5.519 plus an unreleased fix of class expression simplification for OWLAPI 5. Each change is meant to be proposed upstream; once all of them are merged and released, this fork is no longer needed.

## Branches

- `master`: upstream, unchanged.
- `run-wg-tests`: `master` with the test setup fixed, so that all tests run, including the W3C OWL 2 test cases on JDK 24 and later. Each change was made on a branch of its own from here, with a regression test where possible, and merged into `develop`; some of them build on other changes to the same code, which their commit messages name. `perf-label-lemmas`, `perf-blocking-by-prototype`, `perf-waiting-nodes` and `perf-horn-saturation` start from `develop`, as they build on several of them.
- `develop`: `run-wg-tests` with all changes merged, plus this README and the changelog. Releases of the fork are built from here.

## Versions

Releases of the fork are versioned as `<upstream version>-eccenca.<n>`, e.g. `1.4.6.519-eccenca.1`, so that they can't be mistaken for upstream releases. `Reasoner.getReasonerVersion()` gives the numbers before the suffix.

## Building

```
mvn package
```

The test suite passes. Test 11 of `OWLLinkTest.testBobTests` is left out: its test file `11.owl` has an empty `owl:unionOf` and `owl:intersectionOf`, which OWLAPI 5.5.1 can't load ([owlcs/owlapi#951](https://github.com/owlcs/owlapi/issues/951)). To build without running the tests, use `mvn package -DskipTests`.

Six system properties check the faster ways of this fork against slower ones, which makes HermiT slow; the test suite passes with all of them:

- `org.semanticweb.HermiT.verifyBlocking=true`: every update of the blocking status is checked against a computation from scratch.
- `org.semanticweb.HermiT.verifyExistentials=true`: every search for existentials to expand is checked against all nodes.
- `org.semanticweb.HermiT.verifyABoxModel=true`: every test that starts from the model of the ABox is done from scratch too, and the results are compared.
- `org.semanticweb.HermiT.verifyTypesIndex=true`: every lookup of the concepts an individual is a known or possible instance of is checked against a search of the whole hierarchy.
- `org.semanticweb.HermiT.verifyLemmas=true`: at every branching point, every node that waits for label lemmas is checked to have the lemmas of its prototype, and every model is checked to have no waiting node with existentials to expand.
- `org.semanticweb.HermiT.verifySaturation=true`: every classification by saturation is done by tableau tests too, and the hierarchies are compared.

## Large models

With HermiT's default existential strategy, a node can be expanded before its label is complete: the concepts that its children add (through inverse properties, domains and transitive properties) complete it, and only then is the node blocked by an earlier node with the same label. Its subtree stays in the model. In some large ontologies with definitions like `A EquivalentTo B and (part_of some C)` over a transitive `part_of` with many inverse properties, this happens level after level. One example is the Drosophila anatomy ontology behind `ore_ont_9944` and `ore_ont_11311` of the ORE 2015 corpus: in one test of a 225-axiom extract, 311,050 of the 313,583 tree nodes were in such subtrees, and with the whole ontology the model grew until 16 GB were used up.

HermiT now switches by itself: once 100,000 tree nodes of a test are indirectly blocked, or a test runs out of memory, the consistency check, classification or realisation is repeated with individual reuse, which builds no such subtrees. If that fails the same way, it is repeated with the default strategy without the check. In the ORE 2015 classification corpus, the test ontologies and the benchmarks, the tests that end have at most 13,366 indirectly blocked tree nodes, so the switch doesn't change them. `Configuration.switchExistentialStrategyForLargeModels` turns it off, and the warning monitor reports each switch. Individual reuse alone is no replacement for the default: it is slower on many other ontologies, and on large ones it runs out of memory where the default strategy doesn't.

Core blocking (`Configuration.blockingStrategyType` `SIMPLE_CORE` or `COMPLEX_CORE`) is another way out: it compares fewer concepts and validates each block afterwards. With the validation changes listed under Unreleased in the changelog it classifies the same ontologies, but more slowly, and on the other ontologies of the corpus it takes about three times as long as the default blocking (8 that the default classifies in 5 to 256 seconds don't finish within 600), so it isn't used by itself.

On the 14 ontologies of the ORE 2015 classification corpus that HermiT didn't classify within the corpus time limit, or that no reasoner classified, with 1 hour and 16 GB each:

| ontology | 1.4.6.519-eccenca.13 | with the switch | core blocking, with the validation changes | with label lemmas | with blocking by prototype too | 1.4.6.519-eccenca.14, with saturation of Horn ontologies (whole run) |
|---|---|---|---|---|---|---|
| `ore_ont_9944` | out of memory | done, 22 s | done, 895 s | done, 6 s | done, 5 s | done, 3 s |
| `ore_ont_11311` | out of memory | done, 13 s | done, 627 s | done, 5 s | done, 4 s | done, 3 s |
| `ore_ont_10621` | timeout (14,970 of 41,649 classes, about 2.8 hours in all) | done, 1,881 s | done, 1,047 s | done, 1,613 s, after the switch | done, 1,803 s, after the switch | not Horn: as before |
| `ore_ont_11460` | done, 391 s | done, 328 s | done, 618 s | done, 242 s | done, 163 s | not Horn: as before |
| `ore_ont_15846` | done, 554 s | done, 501 s | done, 1,222 s | done, 590 s | done, 561 s | not Horn: as before |
| `ore_ont_7581` | done, 237 s | done, 222 s | timeout (39,801 of 72,991 classes) | done, 136 s | done, 35 s | done, 17 s |
| `ore_ont_7246` | timeout (48,892 of 70,224 classes) | timeout (64,860) | timeout (423) | timeout | done, 1,481 s | done, 18 s |
| `ore_ont_14817` | timeout, no class classified | timeout (41,104 of 58,366 classes) | timeout, no class classified | done, 341 s | done, 251 s | not Horn: as before |
| `ore_ont_3215` | timeout (495 of 54,975 classes) | timeout (802) | timeout (1,284) | done, 733 s | done, 576 s | not Horn: as before |
| `ore_ont_7914` | timeout (225 of 17,682 classes) | timeout (225) | timeout (188) | done, 123 s | done, 69 s | not Horn: as before |
| `ore_ont_9724` | out of memory | timeout (461 of 23,138 classes) | timeout, no class classified | timeout | timeout | done, 23 s |
| `ore_ont_9663` | out of memory | out of memory | timeout, no class classified | done, 374 s | done, 279 s | not Horn: as before |
| `ore_ont_4669` | out of memory | out of memory | out of memory | out of memory | out of memory | not Horn: as before |
| `ore_ont_1194` | out of memory | out of memory | out of memory | out of memory | out of memory | not Horn: as before |

Every hierarchy that was finished is the same as Konclude's. On the other 301 ontologies of the corpus, the version with the switch gives the same results as Konclude, where Konclude is right, and none takes more than twice as long as before. For `ore_ont_10621`, the test tool first ran out of memory writing the hierarchy, as it wrote an axiom for every pair of its 33,434 unsatisfiable classes; its times are from a run with that fixed.

The two columns before the last are the time of the classification alone, with 12 GB (10 GB for `ore_ont_7246`), measured with a smaller tool that wrote no hierarchy for `ore_ont_10621` within the hour; the other hierarchies are the same as Konclude's. With label lemmas, the other 301 ontologies of the corpus give the same results as before, and the same as Konclude except for `ore_ont_9540`, where JFact gives the same hierarchy as HermiT; one, `ore_ont_10750`, takes 301 seconds instead of 218. With blocking by prototype too, the results are the same, the 298 that finish take 2,976 seconds instead of 3,583 with label lemmas alone, and `ore_ont_10750` takes 279 seconds.

The last column is the time of the whole run of the test framework (loading, classification and writing the hierarchy), with 16 GB; the hierarchies are the same as Konclude's. The ontologies that aren't Horn are classified by tableau tests, as in the column before.

## Classification by saturation

The atomic concepts of a Horn ontology without nominals, datatypes or description graphs are classified by saturation (consequence-based reasoning, `SaturationClassification`) instead of a tableau test per concept (`Configuration.useSaturation`, on by default). A context stands for all elements of the canonical model with the same core: the filler concepts of the existential that created them, the roles from their predecessor, and those concepts of the predecessor that a DL-clause can read through these roles. A context computes its label once, for all its elements, by applying the DL-clauses with its predecessor, itself (through reflexive properties) and its successors as neighbours; edges lead from a context to the contexts of its successors. When the label of a context grows by a concept that a successor can read, the edge moves to the context of the larger core. A merge of two successors (a functional property) gives a successor with both cores and both roles, which replaces them; a successor that is the predecessor (an inverse functional property) gives the predecessor its core and the edge its roles. A tableau test builds a tree per concept instead, with a node per element, and nodes of different tests with the same label are built again.

Why the result is the classification:

- Sound: a context's label follows from its core, because every DL-clause is applied only where its body holds, with neighbours whose concepts follow from their cores, and every element with the core has them.
- Complete: at the end, every edge leads to the context of the core that the source's final label gives, and every DL-clause is applied to every match of its body in a context and its neighbours. Unravelling the contexts along the edges gives a model of the ontology (in which merged successors are one), and a concept's context has exactly the concepts of an element of it.

A DL-clause that the saturation doesn't support (a disjunction, a nominal, a datatype, an at-least restriction for more than one successor with at-most restrictions) makes the reasoner classify by tableau tests, as does a merge that it doesn't support (a successor through other roles than the reflexive ones that is the element itself). With the system property `org.semanticweb.HermiT.verifySaturation=true`, the reasoner classifies both ways and throws an exception if the hierarchies differ; the test suite passes that way, and the 192 Horn ontologies of the ORE 2015 classification corpus give the same hierarchies as by tableau tests or, where these didn't finish, as Konclude.

## Label lemmas

With creation order, a tree node now waits with its expansion while a prototype finds what follows from the atomic concepts of its label, its key: a new NI node with the key and nothing else, whose tree is built like any other. The atomic concepts that the prototype gets from the key alone, its lemmas, are copied to every waiting node with the same key and kept for the later tests. A waiting node is expanded once nothing else is left to do, with a label that is far more often complete, so that it is blocked before its subtree is built.

Why the lemmas are sound:

- The tree of a prototype stays apart from the other nodes. Lemmas are used only in ontologies without nominals, description graphs or DL-clauses whose bodies aren't connected, and when no axioms are added for a test. So no DL-clause can match nodes of the prototype's tree together with other nodes. The NI rule of at-most restrictions merges into new root nodes only the neighbours of a root node that aren't its children, and the prototype has none.
- The prototype's key gets the dependency set of a branching point of its own, pushed when the prototype is created, with nothing to choose. A concept of the prototype whose dependency set has no other branching point follows from the key alone. The waiting nodes get it with the dependency sets of their own key concepts.
- A clash that backtracks to the prototype's branching point shows that the key is unsatisfiable. It becomes a clash of the node that the prototype was created for, with the dependency sets of that node's key concepts, and the key is kept as unsatisfiable.
- In a deterministic tableau, which keeps no dependency sets and doesn't backtrack, every concept of a prototype follows from its key.
- Waiting doesn't change what is expanded: a model is accepted only when no waiting node is active, unblocked and has an existential to expand. The prototypes' trees are part of the model. The system property `org.semanticweb.HermiT.verifyLemmas=true` checks this and the bookkeeping.
- A test that backtracks more than 100 times is done again from scratch without lemmas. In small ontologies with many choices, the waiting nodes and the prototypes' trees made the search for a model much longer.

### Blocking by prototype

With `Configuration.useBlockingByPrototype` (on by default), a waiting node whose whole label (all concepts and data ranges) is that of its prototype isn't expanded. In the model, the node gets a copy of the prototype's tree. Why that is a model:

- Each node of the copy has the same label and edges as in the prototype's tree, and the node has the prototype's label.
- A DL-clause with one neighbour of the node holds as it does at the prototype for the copied children, and as in the tableau for the node's own neighbours: its parent, and its children if it waits again after it was expanded.
- A DL-clause centred at a copied child sees the node as the child saw the prototype.
- A DL-clause with several neighbours, such as an at-most restriction, could match one of the node's own neighbours together with a copied child, which no node of the tableau checked. The node is expanded if, by the roles of the edges, every neighbour of such a DL-clause can match an own neighbour or a child of the prototype, and one can match an own neighbour and another a child. If a DL-clause with several neighbours has a role atom between two of them, no node is blocked this way.
- A node that took the stored lemmas of its key is blocked in the same way by the key's prototype in the model of an earlier test, with its label and the roles of its children's edges as they were there. That tree was apart from the other nodes too, so a copy of it is a tree for the node.

The test suite passes with blocking by prototype on, with all verify properties, and its guard test fails without the guard. The random corpora without nominals give the same results with and without it.

## Known issues

- Two of the ontologies above (`ore_ont_4669` and `ore_ont_1194`) still aren't classified within an hour. Both aren't Horn. `ore_ont_4669` defines 36,495 classes as `not (has_part some X)`, so every element of every model has each of them or a `has_part` successor. In `ore_ont_1194`, concepts go from the parts to the wholes through inverse properties of `part_of` and `starts`: the models of the tableau tests are large, and a saturation of its Horn part, with or without the parts' concepts in the cores, didn't finish either (millions of contexts, or thousands of conditions per concept).

On the random test ontologies (3,000 with nominals, and 2,000 with many property axioms), HermiT gives the same results as this fork of JFact, and finishes on all of them within 20 seconds (since 1.4.6.519-eccenca.13), apart from those whose property axioms aren't regular, which it rejects. On 6,000 more random test ontologies without nominals, where label lemmas and blocking by prototype are used, HermiT gives the same results as JFact wherever both finish within 20 seconds; HermiT doesn't finish 3 of them, JFact 4.

## License

HermiT is licensed under the [GNU Lesser General Public License 3.0](http://www.gnu.org/licenses/lgpl-3.0.html) or later, and so are the changes in this fork.
