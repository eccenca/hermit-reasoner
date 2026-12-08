# Changelog

Changes of this fork of [HermiT](https://github.com/owlcs/hermit-reasoner) by eccenca GmbH,
relative to its `master` branch at df7e00b9 (after the 1.4.5.519 release, with the unreleased
fix of class expression simplification for OWL API 5). Upstream HermiT has no changelog; its
changes are in the commit history.

The format is based on [Keep a Changelog](https://keepachangelog.com/).

## [Unreleased]

## [1.4.6.519-eccenca.15] 2026-12-08

### Added

- `LICENSE`, a copy of `lgpl-3.0.txt`, so that GitHub and other tools that look for that file name recognise the LGPL 3.0 of HermiT. The license itself doesn't change, and `lgpl-3.0.txt` and `gpl.txt` stay as they are.
- The license header of HermiT, with eccenca GmbH as the copyright holder, in the 27 files that this fork added and that had none. The files inherited from upstream are left as they are, among them the 51 of the bundled JAutomata package (`rationals`), which is third-party code under LGPL 2.1.
- `Taskfile.yaml` for the local build: `task build` builds the jars without running the tests, `task test` runs the test suite, and `task check` does both; `task version` and `task release-notes` print the version and the section of this changelog that belongs to it. `task` alone lists them. It needs [Task](https://taskfile.dev/), Java 25 (the Java version of the environment this reasoner runs in) and Maven 3.9 or later.
- A GitHub Actions pipeline that runs `task check` on every push to `develop` and on every pull request, and keeps the jars of the run for 90 days. A tag `hermit-<version>` publishes the artifacts to the GitHub package registry of this repository and creates a release whose notes are the section of this changelog of that version. The tests are not repeated when the build of the same commit is already green; when the commit and the tag are pushed together, the release waits for that build.

### Changed

- The artifacts are published to the GitHub package registry of this repository (`https://maven.pkg.github.com/eccenca/hermit-reasoner`) instead of the Sonatype OSS repository, which has been shut down. Resolving them needs a token with the `read:packages` scope. The `nexus-staging-maven-plugin` of the `release` profile, which deployed to that repository, is removed.

### Removed

- `.travis.yml`: it built a `HermiT-mvn` directory that this repository does not have, with JDK 6 and 7, and the pipeline above replaces it.

## [1.4.6.519-eccenca.14] 2026-11-30

### Added

- `Configuration.useSaturation` (on by default): the atomic concepts of a Horn ontology without nominals, datatypes or description graphs are classified by saturation (consequence-based reasoning, `SaturationClassification`) instead of a tableau test per concept. A context stands for all elements of the canonical model with the same core: the filler concepts of their existential, the roles from their predecessor, and the predecessor's concepts that a DL-clause can read through these roles; it computes its label once, and edges lead to the contexts of the successors. Functional and inverse functional properties (merges of successors, and of a successor with the predecessor), role hierarchies with inverses, transitive and reflexive properties are supported; anything else makes the reasoner classify by tableau tests as before. With the system property `org.semanticweb.HermiT.verifySaturation=true`, the reasoner classifies both ways and throws an exception if the hierarchies differ.
- `Configuration.useBlockingByPrototype` (on by default): with label lemmas, a waiting node whose label is that of its key's prototype, in the current test or in the model of an earlier one, isn't expanded; a copy of the prototype's tree stands for its subtree. A node is expanded as before if a DL-clause with several neighbours could match one of its own neighbours together with a child of the prototype. The README gives the argument why the copy is part of a model. With it, ore_ont_7246 of the ORE 2015 corpus is classified in 1,481 seconds with 10 GB (the hierarchy is that of Konclude), and ore_ont_7914, ore_ont_14817, ore_ont_3215 and ore_ont_9663 take 69, 251, 576 and 279 seconds instead of 123, 341, 733 and 374 with label lemmas alone.

### Changed

- Horn ontologies are classified by saturation (see `Configuration.useSaturation` above). Of the ORE 2015 classification corpus, `ore_ont_9724` (GALEN) wasn't classified within an hour, and the whole run (loading, classification and writing the hierarchy) now takes 23 s; for `ore_ont_7246`, the classification alone took 1,481 s and the whole run now takes 18 s; `ore_ont_10750` takes 125 s instead of 356; every hierarchy is the same as Konclude's. The other ontologies of the corpus give the same results as before, and none is slower: the 301 shorter ones take 1,758 s together instead of 2,979.
- With the default existential strategy (creation order), a node can be expanded before its label is complete, and be blocked only when the concepts that its children add complete it: its subtree stays in the model. In ore_ont_9944 and ore_ont_11311 of the ORE 2015 corpus (the Drosophila anatomy ontology, with part-of transitive and many inverse properties), every test did this level after level until 16 GB were used up; in one test of a 225-axiom extract, 311,050 of the 313,583 tree nodes were in such subtrees. A test now stops once 100,000 of its tree nodes are indirectly blocked (the tests that end in the ORE 2015 classification corpus, the test ontologies and the benchmarks have at most 13,366), and the consistency check, classification or realisation is repeated with individual reuse, which builds no such subtrees; the same happens when it runs out of memory. If individual reuse fails the same way, the computation is repeated with creation order without the check. `Configuration.switchExistentialStrategyForLargeModels` (true by default) turns this off, and the warning monitor reports each switch. ore_ont_9944 now takes 22 seconds and ore_ont_11311 13 (both ran out of memory), ore_ont_10621 31 minutes instead of about 2.8 hours, with the same hierarchies as Konclude; the other ontologies of the corpus, the test ontologies and the benchmarks give the same results in about the same time.
- With the default existential strategy (creation order), a tree node now waits with its expansion while a prototype finds what follows from the atomic concepts of its label: a new node with these concepts and nothing else, whose tree is built like any other. The atomic concepts that the prototype gets from them alone are copied to the waiting nodes with the same concepts, and kept for the later tests. A node is expanded once nothing else is left to do, with a label that is far more often complete, so that it is blocked before its subtree is built. In the ORE 2015 corpus, ore_ont_7914, ore_ont_14817, ore_ont_3215 and ore_ont_9663, which weren't classified within an hour, now are, in 123, 341, 733 and 374 seconds of classification with 12 GB, and ore_ont_9944 and ore_ont_11311 in 6 and 5 seconds without the switch to individual reuse; all hierarchies are those of Konclude. Label lemmas are used only in ontologies without nominals, description graphs or DL-clauses whose bodies aren't connected, with exact blocking, and when no axioms are added for a test, so that the tree of a prototype stays apart from the other nodes. A test that backtracks more than 100 times is done again without them: in small ontologies with many choices, such as WebOnt-description-logic-208, 209 and 661 of the W3C tests, the waiting nodes and the trees of the prototypes made the search for a model much longer. `Configuration.useLabelLemmas` turns them off. On the other 301 ontologies of the corpus the results are the same; ore_ont_10750 takes 279 seconds instead of 218 (with blocking by prototype, 301 without).
- With label lemmas, the nodes that wait for a prototype stayed among the nodes that every search for existentials to expand went through. With 275,000 waiting nodes in the consistency check of `ore_ont_1194` of the ORE 2015 corpus, the tableau did about 100 iterations per second; it now does about 2,000. (That ontology is still not classified.)
- When an atomic concept was added to a node, every DL-clause with that concept as its first body atom was tried. With many such DL-clauses, as from definitions like `A EquivalentTo B and (part_of some C)` for many `A` with the same `B`, most of them failed at the second atom. The DL-clauses of a concept that has at least 16 of them are now indexed by a second concept atom of their body, at the same node or at a neighbour through a role atom, and only those whose atom holds are tried, as was done for role atoms already. The system property `org.semanticweb.HermiT.conceptGuardThreshold` sets the number. In ore_ont_3215 of the ORE 2015 corpus, the classification got through 34 tests in 10 minutes, and now through more than 7,800.
- With core blocking (`BlockingStrategyType.SIMPLE_CORE` or `COMPLEX_CORE`), every validation of the blocks checked every block from the first changed node on, although almost all of them hadn't changed. A block is now validated again only if the node, its parent or its blocker changed, or the node has another blocker; before a model is accepted, all blocks from the first one left out are validated.
- An invalid block tried every possible blocker, and every try checked the parent's constraints again. A possible blocker is now skipped if one with the same atomic concepts violated the parent's constraints, where these depend on the atomic concepts only.
- Checking a parent's constraints went through all neighbours for every DL-clause, and checking a blocker through every DL-clause without X concepts. The parent's constraints are now checked only against the blocked neighbours, and a blocker only against the DL-clauses that can match the blocked node's parent.

With core blocking, the classification of ore_ont_9944 of the ORE 2015 corpus (16,635 axioms) takes 866 seconds instead of more than an hour, with the same hierarchy as Konclude. The 3,000 random and 2,000 property test ontologies give the same results; one random ontology takes 5.2 seconds instead of 2.7, as blocks that became invalid after they were last validated are now found before the model is accepted.

### Fixed

- With individual reuse, expanding an existential pushes a branching point while the search for existentials goes through the nodes. Backtracking to it searched only from the node recorded when the search started, which was after the node being expanded, so the nodes from there on were skipped: a model of the ABox was accepted with existentials not expanded, and the classification of p22_0390 of the property test ontologies missed a subsumption. Since 1.4.6.519-eccenca.4, whose search for existentials started from the first node that can have any; p22_0390 shows it since 1.4.6.519-eccenca.5, which changed the order of the nodes.
- A node whose existential is satisfied by a node that can still be merged, pruned or blocked is checked by every search for existentials. When it was taken off that list after a branching point, backtracking didn't put it back, and the search no longer noticed when the existential stopped being satisfied. Found by the check of the search (`org.semanticweb.HermiT.verifyExistentials`) in r11_0136 of the random test ontologies, with both strategies; no wrong result is known. Since 1.4.6.519-eccenca.4.
- When the automaton of the inverse of an object property was built before the property's own, and only the property had sub-properties or chains below it, the property lost them: the inverse got the automaton of a property without sub-properties, and its mirrored copy replaced the property's. Whether this happens depends on the order in which the properties are visited. In ore_ont_9663 of the ORE 2015 corpus, `RO_0002202` lost its sub-property `RO_0002225` with the chain `RO_0002207 o BFO_0000050`, and the classification missed the superclasses of 5 classes that follow from it. In HermiT 1.4.5.519 for an inverse used in a chain (`ObjectInverseOf`); since 1.4.6.519-eccenca.10 also for a declared inverse (`InverseObjectProperties`), which is the case in ore_ont_9663.

## [1.4.6.519-eccenca.13] 2026-11-03

### Changed

- The realisation builds up to three models of the ABox that avoid the possible types, each time the possible types that are left; another one helps only if they include types that exclude each other. If they are one class and its superclasses, it is now skipped, and the possible instances are tested together: with 20,000 linked pizzas, a second model avoiding the 779 that may be an `InterestingPizza` refuted none of them and took 5 seconds.
- Reading off the values of properties that aren't simple adds two axioms per individual and property, which were normalised and clausified for every individual: 2.9 seconds for 20,000 linked pizzas. They are the same for every individual, so those of a template individual are now clausified once and copied for each individual.
- A test done from scratch instead of on the model of the ABox cleared that model, and the next test on it built it again: with 20,000 linked pizzas, testing the possible instances of `InterestingPizza` together had to be done from scratch, and the reading-off of property values then built the model again, in 7 seconds. If the facts of such a test are about individuals of the ABox, its model is now kept as the model of the ABox, with the facts depending on a branching point of their own, so that a later test whose clash depends on them is done from scratch.
- The model of the ABox that avoids the possible types tries the avoided disjuncts last, but a disjunct that adds a node could make the node an instance of an avoided class anyway: a pizza with anchovies took "has a meat topping" instead of "has a fish topping", got a new topping node, and then had enough toppings to be an `InterestingPizza`. With 20,000 linked pizzas, 779 possible instances of `InterestingPizza` were left and had to be tested together from scratch, in 7 seconds. An existential that a neighbour of the node already satisfies is now tried first in that model, and no possible types are left for the pizzas.
- Every match of a DL-clause with a disjunction in its head made the dependency set of the match permanent before checking whether one of the disjuncts already held, in which case the disjunction was dropped. With long dependency sets, a chain of 800 choices in a random ontology with number restrictions and nominals, this took three quarters of the time of every test: its classification took 26 seconds. The disjuncts are now checked first: 2.3 seconds.
- Disjunction learning orders the disjuncts by how often the search backtracked from them, but kept atomic concepts before existentials. With a symmetric property `p`, `C` equivalent to `p max 2` and `C SubClassOf p value i`, every node took `C` before `p min 3`, all of them became neighbours of `i`, and merging them down to two took 97 seconds in one random ontology and didn't end in 15 minutes in another (JFact: a fraction of a second). A disjunct now also moves past the existentials once the search backtracked from it 1,000 times more than from the next disjunct, plus 5 times per individual, as in a large ABox every individual may backtrack from a disjunct once per model: 0.6 and 3.4 seconds.

On 3,000 random ontologies, none takes more than 20 seconds any more (three did), with the same results; one takes 2.3 seconds instead of 0.6.

With all axiom generators of eccenca-reasoner, 4,000 linked pizzas take 6.6 seconds instead of 10.9, and 20,000 take 28 seconds instead of 55 (JFact: 30), with the same output; with the classes and types only, 20,000 take 18.5 seconds instead of 30. The other benchmarks don't change.

## [1.4.6.519-eccenca.12] 2026-11-03

### Changed

- The classification of classes reads the possible subsumers off the model of the ABox once, but read the concept assertions of all nodes other than those of individuals, e.g. the base that an existential gives every pizza, again after every test: 8.5 seconds for 20,000 linked pizzas. The nodes that are active and not blocked in the model, whose labels are those of a model of the ontology, are now read off once too: 0.8 seconds.
- The classification of object properties and the reading-off of property values add axioms with fresh concepts and individuals; their facts made the tests start from scratch, covering the whole ABox, and the model of the ABox was forgotten and built again by the next step. If each DL-clause of these axioms needs one of the fresh predicates, their facts are now loaded on the model of the ABox like those of a test, and the model is kept: the classification of object properties of 20,000 linked pizzas takes 0.2 seconds instead of 14.

With all axiom generators of eccenca-reasoner, 4,000 linked pizzas take 10.9 seconds instead of 16.9, and 20,000 take 55 seconds instead of 90, with the same output; the other benchmarks don't change.

### Fixed

- Since 1.4.6.519-eccenca.4, the ground disjunctions over individuals were taken newest first, after those with a tree node. With few individuals and many nodes made by existentials or the nominal introduction rule, the choices for those nodes came before the choices for the individuals that ended the search: three of 3,000 random ontologies that HermiT 1.4.5.519 checks within a second didn't finish in 20 seconds. This order now holds only with at least 100 individuals, where it is needed (800 linked pizzas: 0.4 instead of 62 seconds); with fewer, the ground disjunctions are taken in the order they were derived, as in HermiT 1.4.5.519. No order was found that suits both. Another of the 3,000, which took 7 seconds, no longer finishes in 20, as in HermiT 1.4.5.519.

## [1.4.6.519-eccenca.11] 2026-10-30

### Changed

- With individuals referred to in class expressions (nominals), the symmetry, reflexivity and transitivity of a property that isn't simple (e.g. a transitive one) were each tested with an additional ontology of their own, which built a model of the whole ABox for the test and made the next test build the model without it again; OWLAPI's check for trivially transitive properties (the satisfiability of `R some (R some owl:Thing)`) did the same. The characteristics of all properties are now tested with one additional ontology, with facts on fresh individuals, so that its model of the ABox is built once; the asymmetry of a property that isn't simple is tested with positive role facts, as for a simple one; and a chain of existentials ending in `owl:Thing` is tested with role facts on fresh individuals. On 4,000 pizzas linked to their toppings, the characteristics of all properties took 11.6 seconds, now 1.2.
- The first query for property values reads off the successors of the properties that aren't simple from concepts added for every individual, in runs that each build a model of the whole ABox, of up to 10,000 axioms: the number of runs grew with the individuals, and so did each run. Runs now have up to 1,000,000 axioms: on 20,000 pizzas, the first query took 199 seconds, now 14 (with a heap of 2 GB).
- After a test on the model of the ABox fell back to a test from scratch, the next tests were done from scratch, which can take far longer than on the model: on a random ontology, an instance test from scratch took 132 seconds and few iterations on the model, and on another one classification didn't finish in 4 minutes, where it took 6 seconds before the model of the ABox was used (since 1.4.6.519-eccenca.4). A test from scratch instead of one on the model, and a test on the model, now stop after four times the iterations of building the model, plus 10,000, and are done the other way. On 3,000 random ontologies, three that timed out after 20 seconds now take 0.1 to 2.5 seconds, the others don't change, and the whole run takes 159 seconds instead of 216.

With all axiom generators of eccenca-reasoner, 4,000 pizzas take 17.8 seconds instead of 37.6, and 20,000 pizzas 97 seconds instead of 354, with the same output; the wine, food, tree and chain inputs take the same time as before.

## [1.4.6.519-eccenca.10] 2026-10-30

### Changed

- With individuals referred to in class expressions (nominals), the symmetry, asymmetry, transitivity and reflexivity of an object property were each tested with an additional ontology, from scratch over the whole ABox, and the next test built the model of the ABox again: the characteristics of all properties took 13.5 seconds on 800 pizzas linked to their toppings. For a simple property they are now tested with role facts on fresh individuals on the model of the ABox, as the disjointness of properties already is: 5.4 seconds. Properties that aren't simple (e.g. transitive ones) are still tested with the additional ontology.
- The classes disjoint with a class C were found by classifying the complement of C as a query concept, whose definition applied to every individual: with nominals, the model of the ABox was built again for every class, and the disjoint classes of all classes didn't finish in 10 minutes on wine, food or 100 pizzas. A class is now tested for being disjoint with C by whether a fresh individual can be an instance of both, on the model of the ABox, from the top of the hierarchy down: wine 4.9 seconds, food 6.4, 4,000 pizzas 7.6.
- Two tests are adapted to the OWL API 5.5.1, which prints the operands of `HasKey` and `DataOneOf` without a space before the closing parenthesis and can't load an empty `owl:unionOf` or `owl:intersectionOf` (OWLLink test 11 is left out).

### Fixed

- A property equivalent to a non-simple one (e.g. transitive) got an automaton only if it had none of its own, and a property declared the inverse of another one only got an automaton from its own sub-properties, so that inferences were missed: with P equivalent to a transitive Q and the chain P o R ⊑ T, P(a,b), P(b,c), R(c,d) gave no T(a,d); a property equivalent to a transitive one wasn't transitive if it had a transitive sub-property of its own; and with Q transitive, Q ⊑ R and P the inverse of R, P(c,a) for Q(a,b), Q(b,c) was missed. The automata are now built for one representative of each set of equivalent properties, declared inverses included, and the others get a copy. A set with a property and its inverse (symmetric) is left as before.
- A set of equivalent properties that contains a property and its inverse (e.g. `r` equivalent to `s`, `s` symmetric and `q` the inverse of `r`) got the automaton of a symmetric property, the union of the automaton and its mirrored copy, which misses paths with steps on both sides: with the chain `q o p ⊑ s`, `s(i5, i5)` and `p(i5, i4)`, `s(i4, i4)` was missed. Such a set now has a representative that stands for the inverses of the members too, and the chains with it as the super-property are mirrored.
- The queries for property values, subjects, instances and relationships went down from the property to its sub-properties, and a possible instance that turned out not to be one of a sub-property was missed by the super-properties processed before it, until the next query. The sub-properties are now processed first.
- A class equivalent to `owl:Thing` was disjoint only with `owl:Nothing`; like `owl:Thing`, it is now disjoint with all unsatisfiable classes.

On 2,000 random ontologies with many property axioms, HermiT's property characteristics, property values and disjoint classes are now the same as this fork of JFact's in all of them where both finish; on 3,000 others the class hierarchy, the types and the same individuals are the same wherever both finish.

## [1.4.6.519-eccenca.9] 2026-10-24

### Changed

- With individuals referred to in class expressions (nominals), the classification of object properties made every test from scratch over the whole ABox, as its concepts for the roles are an additional ontology, which kept the tests off the model of the ABox. Tests with an additional ontology that don't load its facts now start from a model of the ABox built with its DL-clauses: on 4,000 pizzas linked to their toppings, the object property hierarchy took 16.5 seconds, now 6.5. The results are the same, but the order of the later tests can change: on one of 2,244 random test ontologies, a later test of two individuals being the same, which takes more than two minutes on its own in any version, came up instead of a test of a role that took 29 seconds, so the whole run took more than 10 minutes instead of 30 seconds. Without the object property hierarchy, nothing changes there.
- The permanent dependency set of a new tuple is found without merging when the dependency sets it comes from are all the same or empty, as most are: each run over a large ABox takes about 3% less time.

## [1.4.6.519-eccenca.8] 2026-10-24

### Changed

- The index of the tuples of the tableau, a trie, keeps its nodes in flat arrays and finds the child of a node in a hash table with open addressing, instead of nodes in pages chained in buckets: looking up and adding tuples took more than half of the time of the calculus. Each run over a large ABox takes about 14% less time (4,000 pizzas linked to their toppings: 3.5 → 3.0 seconds). The retrievals find the tuples in the same order, so the search and the results are the same.

## [1.4.6.519-eccenca.7] 2026-10-24

### Changed

- A `DisjointClasses` axiom with n classes was turned into a disjunction for each pair, and a `DifferentIndividuals` axiom into an inequality for each pair, n(n-1)/2 of them: with 2,000 members the consistency check took 31 and 13 seconds. Above 8 members they are now encoded with a balanced tree of fresh internal classes, about 3n disjunctions (2,000 members: 0.3 seconds each). The results are the same.
- The build plugins are updated to their current versions (e.g. maven-compiler-plugin 3.6.0 → 3.16.0, maven-surefire-plugin 2.19.1 → 3.6.0, maven-javadoc-plugin 3.0.1 → 3.12.0), and Protégé 4.3.0 is replaced by Protégé 5.6.6 (`protege-editor-owl` and `protege-editor-core`, optional and only for `ProtegeReasonerFactory`). The other dependencies are already their current releases. The bundle's manifest now also imports `java.*` and its own packages.

## [1.4.6.519-eccenca.6] 2026-10-24

### Changed

- With individuals referred to in class expressions (nominals), every test covers the whole ABox, and some steps did the work of a whole ABox again: classification read the possible subsumers off all nodes of the model of the ABox after every test, which it now does once per model; the model that avoids the possible class instances is kept as the model of the ABox that the following tests start from, instead of building that model again; and the tuple indexes keep their size when the tableau is cleared, instead of growing again from 16 buckets for every model. On 20,000 pizzas linked to their toppings, classification and realisation took 136 seconds, now 77 (classification 66 → 31, realisation 70 → 46). The results are the same.

## [1.4.6.519-eccenca.5] 2026-10-24

### Changed

- Realisation with many classes took time quadratic in their number: the search for the types of an individual went up from `owl:Nothing` through the whole class hierarchy, and recording a known or possible type went through all subclasses of the class, for every individual. Each individual now has an index of the classes it is a known or possible instance of, and both go through these: 8,000 subclasses of one class with an instance each took 28 seconds for all types, now 0.6; 40,000 individuals in a tree of 1,023 classes 20 seconds, now 2.4. The results are the same; the system property `org.semanticweb.HermiT.verifyTypesIndex` checks the index against the whole hierarchy.
- The running time of the same ontology could differ depending on how the JVM was started (e.g. `java -jar` or `java -cp`, or the thread): tableau nodes, nodes of the class and property hierarchies and the elements of realisation had identity hash codes, and the order of their sets decides e.g. the order of the tests. They now have hash codes that don't depend on the JVM, so the same ontology always takes the same time.

## [1.4.6.519-eccenca.4] 2026-10-22

### Changed

- Ground disjunctions over individuals are processed newest first, so that the consistency check of individuals linked to each other no longer takes time quadratic in their number: 800 pizzas linked to their toppings took 62 seconds, now 1.1, and 20,000 take about a minute instead of hours (the consistency check alone; with the changes below, 18 seconds). All ground disjunctions were processed oldest first, so a choice for one individual was only found to fail after the choices for all other individuals were made, and backjumping to it undid and redid them. The ground disjunctions with tree nodes are still processed oldest first, before the others: taking the newest first there would leave the labels of a node's ancestors incomplete, so that blocking wouldn't apply.
- With nominals, tests start from a model of the ABox that is built once, instead of loading the whole ABox and making the choices for all individuals again for every test. A test whose clash depends on a choice of that model is done from scratch, as before. Classifying 100 pizzas linked to their toppings took 5 seconds, now 0.2.
- Possible class instances are settled without testing each one on the whole ABox: models of the ABox that try the disjuncts that make an individual an instance of its possible types, or of the types above them, last refute those that aren't types and show those that hold in every model, and the possible instances that are left are tested together. Realising 100 pizzas linked to their toppings took 236 tests and 9 seconds, now 1 test and 0.2 seconds.
- After backtracking, the search for existentials to expand no longer goes through all nodes; the consistency check of 20,000 linked pizzas took about a minute, now 18 seconds.
- Merging a node prunes its descendants without going through all nodes created after it.
- Together, consistency check, classification, realisation and the types of all individuals take 0.6 seconds for 100 linked pizzas (205 before), 2.3 for 800 (over 15 minutes before) and 2 minutes for 20,000 (all of that together, not the consistency check alone); the same for wine and food is 6 to 7 times faster. eccenca-reasoner's reason command (subclasses and class assertions) on 20,000 linked pizzas, which didn't finish in 30 minutes, takes 4 minutes and gives the same output as JFact.

### Added

- The system properties `org.semanticweb.HermiT.verifyExistentials` and `org.semanticweb.HermiT.verifyABoxModel` check the search for existentials to expand and the tests on the model of the ABox against slower ways (see "Building" in the README).

### Fixed

- An existential satisfied by a node other than a root node, the parent or a child could stay unsatisfied when that node was merged, pruned or blocked, since 1.4.6.519-eccenca.1, which can miss inferences. The search for existentials to expand started from the first node that may have some, and nothing made it go back to such a node; it now checks these nodes every time. The new verification found this in four tests of the suite, whose results were right; no wrong result is known.

## [1.4.6.519-eccenca.3] 2026-10-21

### Changed

- The dependencies are updated: commons-cli 1.4 → 1.11.0, commons-logging 1.1.3 → 1.4.0, and for the tests JUnit 4.12 → 4.13.2; the maven-bundle-plugin 3.2.0 → 6.2.0, which can read the updated libraries. Axiom is no longer used (see below), and with it ten libraries are no longer needed: the four Axiom modules, jaxen, woodstox-core-asl, stax2-api, apache-mime4j-core and two Geronimo specs.

### Fixed

- `rdf:XMLLiteral` values lost an attribute that came after another in the opposite of the canonical order (`a="2"` in `<a b="1" a="2"/>`), and characters outside the Basic Multilingual Plane (e.g. emoji) became question marks: the literals were canonicalized with Axiom, now with the JDK.

## [1.4.6.519-eccenca.2] 2026-10-21

### Changed

- The same ontology is processed in the same order in every run, so the search and its running time no longer vary between runs: with 200 pizzas linked to their toppings, the consistency check took between 7 and 19 seconds, now 7. The axioms came in the order of OWLAPI's collections, which can differ between runs, and HermiT's own objects had identity hash codes, which decide the order of its hash sets.
- Realisation uses the model of a failed instance test to rule out other possible instances, which saves tests of the whole ABox: 100 pizzas linked to their toppings take 248 tests instead of 297.

## [1.4.6.519-eccenca.1] 2026-10-21

### Fixed

- Realisation gave individuals types that aren't entailed, and which varied between runs: an individual merged with another in the model because of a choice (e.g. `i14` is `i21` or `i9`, from `C12 SubClassOf {i21, i9}`, `C7 SubClassOf C12` and `i14 : C7`) got the other's types as known types (`i9 : C12`, `i9 : C7`), and which of the two depended on hash order. Such types are now only possible types, which realisation checks.
- `getTypes(i, true)` could give `owl:Thing` as a direct type next to the individual's real direct types, depending on hash order: the search up the class hierarchy could reach `owl:Thing` before a type below it.
- `getSameIndividuals` could miss individuals that are the same, depending on the order of the merges: merging two classes of same individuals updated the class of only one member (e.g. `i16` was the same as `i17` but not as `i2`, although `i17` is `i2`).
- Realisation could miss types of an individual, also asserted ones, depending on hash order: the individuals that aren't instances of a class were passed on to its parents as possible instances in one set shared by the parents, and checking the first parent emptied it for the others (e.g. `i6 : C8` was lost when `i6` could be a `C3` in the first model and `C3`'s parent `C2` or `C7` was checked before `C8`).
- `getSameIndividuals` could miss individuals that are the same: an individual was only tested against the one it was merged into in the first model, so two individuals merged into a third that is neither of them were never tested against each other (e.g. `i3` and `i8` merged into `i20`, with `i3 = i8` entailed). All individuals in the same node are now candidates; each test either finds two of them the same or separates them by the nodes of its model, so that `n` instances of an enumeration such as `{red, green, blue}` still take fewer than `2n` tests.
- `getReasonerVersion()` gave 1.4.1.513, also in the releases after it; it now gives the numbers of the project's version, e.g. 1.4.6.519.

### Changed

- The consistency check with many linked individuals is faster: after every disjunction, blocking was recomputed and existentials were searched for over the whole tableau. Now only the changed nodes and those depending on them are updated, and only nodes with existentials searched. 400 pizzas from the pizza ontology took 60 seconds (median of 6 runs; between 40 seconds and 16 minutes), now 32 (between 13 and 43). The time varies a lot between runs because the order of the search depends on hash codes.
- Realisation (the types of all individuals) is about 10 times faster: the search for an individual's types collected all descendants of every type found so far for every class it went through. 40,000 individuals in a tree of 1,023 classes took 4.8 minutes, now 21 seconds.
- The W3C OWL 2 test cases run on JDK 24 and later, which limit the total size of XML entities below that of the test cases' file: 357 tests that didn't run, all of which pass.
