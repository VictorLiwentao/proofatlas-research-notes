# ProofAtlas research notes

Wentao Li’s working record of attempts on the [ProofAtlas Top 500](https://www.proofatlas.ai/open-problems/). Ranks are specific to each edition. Each entry links to the available arguments or checks.

[**December 24** · 27 entries](#december-24-edition) · [**December 19** · 2](#december-19-edition) · [**December 5** · 55](#december-5-edition) · [**Papers A–Z**](https://github.com/VictorLiwentao/math/blob/main/docs/papers.md)

The **84 entries** count appearances by edition. One question can have several ranks. For example, Erdős similarity appears at 494 on December 19 and 453 on December 24. The numbered folders under [problems](problems/) retain the December 5 numbering. The evidence column distinguishes partial progress, previous work and proposed solutions.

**[ProofAtlas Collaboration](https://www.proofatlas.ai/collaboration/bellmans-lost-in-a-forest-problem/) · Unranked**

[Bellman’s lost-in-a-forest problem](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/bellman-escape) — A proposed construction of an optimal escape path for every planar convex body, with sharp lower bounds. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/bellman-escape/paper.pdf) · [Scope and checks](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/bellman-escape/verification.md)

## December 24 edition

[December 14–26 manuscripts](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/research-archive.md) · [Three unfinished approaches](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/open-questions/)

[December 27–28 collection](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/2026-12-27-28) · 51 research documents across six fields. The table below links the work relevant to this edition.

[ProofAtlas v36, status 12](https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json) · Published December 24, 2026. The source labels the edition December 23. Follow the links to the exact scope of the arguments.

| Rank | Question | Result and evidence |
| ---: | --- | --- |
| 120 | [Conformal invariance of critical random-cluster interfaces](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/2026-12-27-28/papers/fk-boundary/) | **Partial.** Endpoint access gives a boundary comparison. The scaling argument depends on external inputs, including a disputed step. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/papers/fk-boundary/paper.pdf) · [Scope and checks](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/papers/fk-boundary/AUDIT.md) |
| 199 | [Linear sample compression](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/open-questions/sample-compression.md) | **Open.** Encoding a vote over restrictions leaves the problem of obtaining a small common support. |
| 203 | [Exact real Grothendieck constant](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/papers/grothendieck-dimension/paper.pdf) | **Related results.** A proposed strict gap for every finite vector dimension and a [real and complex rank extension](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/papers/grothendieck-rank/paper.pdf). These do not evaluate the constant. [Revised finite-dimensional gap PDF](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/preprints/grothendieck-gap/paper.pdf) · [Five constructions, p. 18](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/five-constructions/constructions.pdf#page=18) |
| 208 | [Infinitely many prime closed geodesics](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/closed-geodesics) | **Partial.** The proposed extension of Shelukhin and Zhang’s Theorem A removes the bumpiness assumption and keeps topological hypotheses. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/closed-geodesics/paper.pdf) |
| 219 | [Bourgain’s universality question for planar Wasserstein space](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/planar-transport) | **Partial.** A doubly exponential lower bound on the number of sites needed to approximate each image of a grid at fixed distortion. The question allows unlimited support. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/planar-transport/paper.pdf) · [Area bound](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/planar-transport/area.pdf) · [Checks](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/planar-transport/check.py) |
| 254 | [Gromov’s filling area conjecture](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/open-questions/filling-area.md) | **Open.** The multiplicity calculation leaves the degree-one boundary requirement unresolved. |
| 277 | [Fourier entropy and influence](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/fourier-entropy/) | **Partial.** A sharp inequality for pivotal indicators with a logarithmic loss in the general case. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/fourier-entropy/paper.pdf) · [Addendum](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/fourier-entropy/addendum/potential.pdf) · [Checks](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/fourier-entropy/check.py) |
| 328 | [Weiss’s hyperfiniteness question](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/open-questions/weiss.md) | **Open.** Pointwise probability estimates do not yield a single Borel exhaustion on every orbit. |
| 342 | [Hadamard maximal determinant](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/hadamard-determinant/) | **Exact algorithm.** Computes the maximum and counts every labelled maximizer in exp(O(n²/log n)) time. The structural question remains open. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/hadamard-determinant/paper.pdf) · [Algorithm](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/hadamard-determinant/solve.py) · [Checks](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/hadamard-determinant/checks.txt) |
| 360 | [Dot-depth hierarchy membership](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/regular-languages/) | **Partial.** A proposed decision procedure for all strict half levels. The general integer levels remain open. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/regular-languages/dot-depth/paper.pdf) · [Boolean closure](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/regular-languages/boolean-closure) · [Lean counterexample to eventual tightness](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/regular-languages/tightness) · [Reduction to incomparable idempotents](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/regular-languages/dot-depth/dotdepth.md) |
| 376 | [Uniform rigidity of nonatomic Lₚ](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/uniform-rigidity) | **Partial.** The argument covers coarse and uniform rigidity for p > 2. For 1 < p < 2, the new argument requires sufficiently small distortion. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/uniform-rigidity/paper.pdf) · [Below two](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/uniform-rigidity/near.pdf) |
| 417 | [Cutoff for vertex-transitive expanders](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/expander-cutoff) | **Partial.** A criterion based on entropy curvature gives cutoff for piecewise linear limiting profiles. [Earlier work](problems/485/) · [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/expander-cutoff/paper.pdf) · [Window under symmetry](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/expander-cutoff/window.pdf) · [Commutator criterion](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/expander-cutoff/angular.md) |
| 418 | [Does every separable reflexive Banach space embed coarsely into a stable metric space?](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/kalton-stability) | A bi-Lipschitz embedding with sharp distortion three. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/kalton-stability/paper.pdf) · [Lean proof of Theorem A](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/kalton-stability/lean) · [Standalone Lean project](https://github.com/VictorLiwentao/kalton-stable-embeddings) |
| 419 | [Small Dowker spaces](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/dowker-spaces/) | **Partial.** A covering obstruction under the P-ideal dichotomy and an assumption on the pseudointersection number. The ZFC question remains open. [Proof](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/dowker-spaces/README.md) |
| 432 | [Kreisel’s conjecture on bounded-step proofs](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/kreisel-induction/) | **Partial.** A proposed proof for induction formulas with a restriction on occurrences of the induction variable. [Extension](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/kreisel-induction/README.md) · [Earlier proof](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/kreisel-induction/bounded-induction.md) |
| 437 | [Exact growth exponent of three-dimensional loop-erased random walk](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/loop-erased-walk) | **Candidate proof.** Two formulas for β and a series with a certified error bound. The result gives a computable real, with no new decimal estimate or closed form. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/loop-erased-walk/paper.pdf) · [Verification notes](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/loop-erased-walk/verification.md) · [Checks](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/loop-erased-walk/check.py) |
| 446 | [Packing regular tetrahedra](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/packing-and-sequences/tetrahedra.pdf) | **Representation.** A transfer-matrix series for the density and a proposed computable packing. [Audit](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/packing-and-sequences/AUDIT.md) |
| 452 | [Online bipartite matching with random arrivals](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/exchangeable-matching/paper.pdf) | **Restricted model.** Independent exchangeable offers admit a description of near-extremal degree laws. The arbitrary random-order graph problem remains open. [Model and checks](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/exchangeable-matching/) |
| 453 | [Erdős similarity conjecture](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/lattice-bridges/similarity.pdf) | **Obstruction.** A family of periodic phase tests fails for rapid decay. See also the [December 19 entry](#december-19-edition). |
| 466 | [Can bounded Borel sets in ℝ³ with equal volume and nonempty interior be equidecomposed using Borel pieces?](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/borel-equidecomposition) | Euclidean equidecomposition in every dimension at least three. The four additional actions in the unified paper have written proofs. [Earlier paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/borel-equidecomposition/paper.pdf) · [Proof notes](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/borel-equidecomposition#dependencies-and-proof-checks) · [Unified manuscript](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/borel-unified/paper.pdf) · [Euclidean Lean statements](https://github.com/VictorLiwentao/borel-equidecomposition/blob/main/BorelEquidecomposition/AllDimensions.lean) |
| 467 | [Chvátal–Sankoff constant](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/packing-and-sequences/subsequences.pdf) | **Representation.** An integral of cycle corrections with an explicit truncation bound for each finite alphabet. [Checks](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/packing-and-sequences/subsequences-check.txt) |
| 473 | [Tammes problem on the sphere](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/packing-and-sequences/tammes.pdf) | **Algorithm.** A proposed singly exponential construction for general N. [Audit](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/packing-and-sequences/AUDIT.md) |
| 478 | [Union problem for hyperfinite Borel equivalence relations](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/hyperfinite-unions) | **Partial.** The gaps between exceptional times tend to infinity. Finitely many exceptions per pair would suffice for hyperfiniteness. [Proof](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/hyperfinite-unions/README.md) |
| 485 | [Complete identification for hierarchical causal models](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/hierarchical-causal-models) | **Partial.** A decision procedure under observation restrictions and a limit on deciding identification for a fixed event with countably many groups. [Finite witnesses](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/hierarchical-causal-models/finite-witnesses/paper.pdf) · [Single parameter](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/hierarchical-causal-models/single-parameter/paper.pdf) · [Fixed graph](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/packing-and-sequences/identification.pdf) · [Countable rules and prior work](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/hierarchical-causal-models/countable-rules/) |
| 487 | [Polar-code scaling on symmetric channels](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/drafts/01-polar-scaling-depends-on-the-channel.md) | **Partial.** Proposed disjoint scaling bounds for erasure and nonerasure channels and a [logarithmic obstruction](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/drafts/02-failure-of-a-pure-power-law.md) to a pure power law. Exact exponents remain undetermined. [Separation PDF](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/preprints/polar-universality/paper.pdf) · [Power-law PDF](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/preprints/polar-power-law/paper.pdf) · [Integer checks](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/drafts/polar.js) · [Separate concavity counterexample](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/2026-12-27-28/preprints/polar-concavity/paper.pdf) |
| 499 | [Connective constant of the simple cubic lattice](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/cubic-connective-constant) | **Exact representations.** Two convergent integrals with finite upper and lower bounds. No new decimal estimate. [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/cubic-connective-constant/paper.pdf) · [Verification](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/cubic-connective-constant/verification.md) · [Checks](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/cubic-connective-constant/check.py) |
| 500 | [Degree–diameter problem](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/degree-diameter/paper.pdf) | **Enumeration.** A finite formula and a reconstruction argument for listing extremizers. The extremal families are not classified. [Scope and programs](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/degree-diameter/) |

## December 19 edition

[ProofAtlas v36, status 7](https://www.proofatlas.ai/data/open-problems/top500-v36-status-7.json) · [Original targets and source links](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/lattice-bridges/targets.json)

| Rank | Question | Result and evidence |
| ---: | --- | --- |
| 399 | [Square-lattice connective constant](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/lattice-bridges/) | **Bounds and representation.** [Bridge polynomials](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/lattice-bridges/bridge-bounds.pdf) · [Six-variable integral](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/square-lattice-integral/square-lattice-integral.pdf). A simpler exact evaluation remains open. |
| 494 | [Erdős similarity conjecture](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/lattice-bridges/similarity.pdf) | **Obstruction.** The periodic test can fail for a countable family of multipliers. This leaves the conjecture open. |

## December 5 edition

**55 entries** · 37 partial results · 9 candidate proofs · 8 prior results · 1 full counterexample.

**[Five Palomar registrations](https://github.com/VictorLiwentao/math#palomar-registrations)** cover 28 named Lean theorems across [#259](problems/259/), [#326](problems/326/), [#378](problems/378/), [#380](problems/380/) and [#495](problems/495/). Registration applies to the linked formal statements. The status column tracks how each result addresses the original question.

**Candidate proofs** · [Binary deletion channel](problems/189/) · [Real Grothendieck constant](problems/241/) · [Curvature on the sphere](problems/259/) · [Kronecker coefficients](problems/292/) · [Planar limit shapes](problems/326/) · [Square-lattice site percolation](problems/336/) · [Lieb–Oxford](problems/378/) · [Witsenhausen](problems/380/) · [Kazhdan–Lusztig](problems/421/)

A candidate proof is a manuscript for a stated interpretation of the question. The linked notes explain any limits on that interpretation. The status describes what the linked record establishes. Partial results can include restricted theorems and obstructions to a proposed proof.

For [#189](problems/189/), [#241](problems/241/), [#336](problems/336/) and [#378](problems/378/), the proposed answers are convergent formulas with error bounds. A series alone does not establish the first evaluation of a constant. The [Lieb–Oxford argument](problems/378/) also constructs laws approaching the bound from below.

The full counterexample is [#495, the Ballier–Stein domino conjecture](problems/495/). Its [paper and Lean development](https://github.com/VictorLiwentao/ballier-stein-domino) have their own repository. See also [Wentao Li’s mathematics catalogue](https://github.com/VictorLiwentao/math).

[Guide to the five supplementary constructions](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/five-constructions/) · The guide compares the arguments for 189, 241, 292, 336 and 421 with earlier work.

## Problems by area

### Algebra, representation & category theory

| Problem | Status | Progress |
|---|---|---|
| [282 · The Word Problem for One-Relation Monoids](problems/282/) | Partial progress | A run comparison decides equality for a restricted family in the monadic case. |
| [292 · A counting rule for Kronecker coefficients](problems/292/) | Candidate proof | [Paper](problems/292/kronecker.pdf) · A tableau correspondence and a [prime-free count](problems/292/kronecker.pdf#page=10) cover all triples. Both tests use cancellation. Membership in #P remains open. [Five constructions, p. 8](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/five-constructions/constructions.pdf#page=8) |
| [421 · A combinatorial interpretation of Kazhdan–Lusztig polynomials](problems/421/) | Candidate proof | [Research folder](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/kazhdan-lusztig-polynomials) · [Paper](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/kazhdan-lusztig-polynomials/masks.pdf) · A comparison with [Henriksson’s earlier rule](https://doi.org/10.5281/zenodo.24988323) and a [separate canonical basis question](problems/421/canonical-leaves/). [Five constructions, p. 2](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/five-constructions/constructions.pdf#page=2) |

### Analysis & PDE

| Problem | Status | Progress |
|---|---|---|
| [202 · Banach-Mazur Rotation Problem](problems/202/) | Partial progress | An orbit criterion tests compact distortions of Hilbert norms. The unrestricted rotation problem remains open. |
| [241 · The real Grothendieck constant](problems/241/) | Candidate proof | [Series](problems/241/grothendieck.pdf) · [Finite nonattainment](problems/241/nonattainment/) · Rational witnesses and an error bound. Computability was already known. [Five constructions, p. 18](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/five-constructions/constructions.pdf#page=18) |
| [330 · The balanced trilinear Hilbert transform](problems/330/) | Prior result | The listed L⁴ estimate follows from earlier bounds. |
| [463 · Stone-Weierstrass Problem for C*-Algebras (Pure States and Zero)](problems/463/) | Partial progress | Reductions through prime quotients and support projections isolate an obstruction. See also [outer cyclic actions](problems/463/outer-actions/). |
| [475 · Hot Spots Conjecture for Convex Planar Domains](problems/475/) | Prior result | Two preprints on nonsmooth planar domains cover the strict hot-spots statement for bounded convex planar domains, including eigenvalue multiplicity. |
| [499 · Global Regularity of the De Gregorio Model on the Circle](problems/499/) | Partial progress | An exact Fourier recurrence gives a finite upper bound on the time Taylor radius even for a globally smooth solution. Real-time blowup remains unresolved. |

### Applied & computational mathematics

| Problem | Status | Progress |
|---|---|---|
| [380 · Witsenhausen’s two-controller problem](problems/380/) | Candidate proof | [Paper and Lean development](https://github.com/VictorLiwentao/witsenhausen-counterexample) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000061&version=1) · The [two-action theorem](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/verification/Controls.lean) checks optimality in the original Gaussian model, including ties. [Revised manuscript](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/witsenhausen-counterexample/witsenhausen.pdf) |

### Combinatorics & discrete geometry

| Problem | Status | Progress |
|---|---|---|
| [279 · Partition Regularity of Pythagorean Triples](problems/279/) | Partial progress | A transfer argument treats multiplicative colorings under quadratic refinements. Arbitrary finite colorings remain unresolved. |
| [301 · Conforti–Cornuéjols Conjecture: Packing Property Implies Max-Flow Min-Cut](problems/301/) | Partial progress | A one-vertex replication test exposes a failure of a proposed matching exchange. |
| [328 · Frankl Union-Closed Sets Conjecture](problems/328/) | Partial progress | The notes derive a simultaneous weighted criterion, give a lower bound on certificate support, and test symmetry and two-coordinate reductions. |
| [364 · Existence of the Diagonal Ramsey Growth Constant](problems/364/) | Partial progress | A prime induced subgraph retains a fixed fraction of an exponential-size Ramsey graph. Comparing different clique thresholds remains open. |
| [367 · Hadwiger-Boltyanski Illumination Conjecture](problems/367/) | Partial progress | Taking Cartesian powers recovers a fractional covering rate. The argument leaves the integral illumination bound unresolved. |
| [395 · Erdos-Turan Conjecture on Additive Bases](problems/395/) | Partial progress | Digit constructions give repeated sums for a class of additive bases. A separate check identifies a failed estimate in a proposed proof. |
| [429 · Edge Reconstruction Conjecture for Graphs](problems/429/) | Partial progress | Switching constructions give an obstruction to producing an edge-deck collision. |
| [431 · Lonely Runner Conjecture](problems/431/) | Partial progress | A residue-class argument gives witnesses for a family of speeds and examples where a prime-square grid misses a continuous witness. |
| [452 · Berge-Fulkerson conjecture](problems/452/) | Partial progress | A second certificate covers an infinite family with unbounded cutwidth. It closes 377 five-port signature bounds under three joins and rules out both proposed signatures throughout the family. |
| [455 · Caccetta-Haggkvist Conjecture on Directed Girth](problems/455/) | Partial progress | Layered directed graphs exhibit large minimum support for fractional out-neighborhood certificates. |
| [476 · Rota Basis Conjecture](problems/476/) | Partial progress | Four advance arrangements suffice for the repeated-basis setting analyzed in the note. |
| [478 · The Erdős–Ulam problem](problems/478/) | Prior result | [Cross-distances](problems/478/cross-distances/) · A four-landmark deduction from the recent height preprint and a stronger two-set bound under Bombieri–Lang. |
| [481 · Two-Family Classification Conjecture for Ovoids in PG(3,q)](problems/481/) | Partial progress | Exchange and covering arguments constrain perturbations of known ovoids with a fixed polarity. |
| [491 · Borsuk Partition Conjecture in Dimension 4](problems/491/) | Partial progress | The partition bound is proved for bounded abelian isometry orbits, with the regular simplex handled separately in the note. |
| [492 · Chvátal's Toughness Conjecture for Hamiltonicity](problems/492/) | Partial progress | Endpoint counts constrain repeated graph constructions proposed as tough non-Hamiltonian examples. |

### Cryptography, coding, information & optimization

| Problem | Status | Progress |
|---|---|---|
| [189 · Capacity of the binary deletion channel](problems/189/) | Candidate proof | [Paper](problems/189/deletion.pdf) · A single update per length gives a capacity series. The paper also argues that the optimal stationary input is unique. [Five constructions, p. 11](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/five-constructions/constructions.pdf#page=11) |
| [294 · Computability of the Shannon Capacity of Finite Graphs](problems/294/) | Partial progress | A type-class reduction relates Shannon capacity to finite symmetry problems. See also [five related papers](problems/294/zero-error/). |

### Geometry & topology

| Problem | Status | Progress |
|---|---|---|
| [259 · The Nirenberg problem on the two-sphere](problems/259/) | Candidate proof | [Paper](problems/259/nirenberg.pdf) · [Lean project](https://github.com/VictorLiwentao/nirenberg-problem) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000033&version=1) · A spectral limit tests prescribed curvature. The test is infinite. [Revised manuscript](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/nirenberg-problem/nirenberg.pdf) |
| [487 · Remeslennikov's Profinite Rigidity Conjecture for Free Groups](problems/487/) | Partial progress | A finite metabelian quotient rules out the three-power relation family as candidates for absolute profinite rigidity counterexamples. |
| [495 · Ballier-Stein conjecture on decidable domino problems](problems/495/) | Full counterexample | [Paper and Lean development](https://github.com/VictorLiwentao/ballier-stein-domino) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000046&version=1) · A two-generator group has a decidable domino problem and finite subgroups of unbounded order. [Revised manuscript](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/ballier-stein-domino/domino.pdf) |

### Logic, foundations & set theory

| Problem | Status | Progress |
|---|---|---|
| [203 · Vaught's conjecture](problems/203/) | Partial progress | A doubling criterion gives a dichotomy for a class of complete theories and applies to the elementary theory of an infinitary example. |
| [212 · Finite Spectrum Problem](problems/212/) | Partial progress | A reduction isolates the full complement question on a sequence of planar spectrum sizes. Further notes test counting and refutation approaches. |
| [327 · Martin's Conjecture for Definable Turing-Invariant Functions](problems/327/) | Partial progress | A slice criterion gives a local-to-global implication for Part I under additional hypotheses. |

### Mathematical physics

| Problem | Status | Progress |
|---|---|---|
| [323 · Finiteness of central configurations for the n-body problem, n >= 4](problems/323/) | Partial progress | Projective lines and collision orders give restrictions on possible families of central configurations. |
| [378 · The optimal Lieb–Oxford constant](problems/378/) | Candidate proof | [Paper](problems/378/lieb-oxford.pdf) · [Lean project](https://github.com/VictorLiwentao/lieb-oxford) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000047&version=1) · An explicit series pairs universal estimates with an optimality construction. [Revised manuscript](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/lieb-oxford/lieb-oxford.pdf) |

### Number theory & arithmetic geometry

| Problem | Status | Progress |
|---|---|---|
| [138 · Manins Conjecture on the Asymptotic Density of Rational Points on Fano Varieties](problems/138/) | Prior result | Batyrev and Tschinkel disproved the Zariski-open formulation. Our separate notes test adaptations of that construction to the modern thin-set conjecture for smooth Fano varieties. |
| [372 · The Ghioca–Tucker conjecture](problems/372/) | Prior result | [Revised paper](https://github.com/VictorLiwentao/math/blob/0c1a1de10e8c9659736a3138ce06f3a87691eaf7/docs/research-notes/ghioca-tucker/dmm.pdf) · [Partial Lean](https://github.com/VictorLiwentao/math/tree/0c1a1de10e8c9659736a3138ce06f3a87691eaf7/docs/research-notes/ghioca-tucker/lean) · Explicit curve over ℚ and a varying family with dense preperiodic points on the geometric generic curve. Henriksson gave an earlier complex example. The later rank 342 was removed with credit to Zhang and Yang. |
| [494 · Uniqueness Conjecture for Markov Numbers](problems/494/) | Partial progress | The notes give arithmetic tests on potential pairs of Markov triples with the same largest entry. |

### Probability, ergodic theory & dynamics

| Problem | Status | Progress |
|---|---|---|
| [326 · Realizable limit shapes in the plane](problems/326/) | Candidate proof | [Paper](problems/326/fpp-shapes.pdf) · [Lean project](https://github.com/VictorLiwentao/fpp-limit-shapes) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000192&version=1) · Countably many radial tests and interpolation theorems for random travel times. [Revised manuscript](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/first-passage-shapes/fpp-shapes.pdf) |
| [336 · Square-lattice site percolation](problems/336/) | Candidate proof | [Paper](problems/336/percolation.pdf) · A series from two lattice counts with an absolute tail bound. No improved numerical estimate is claimed. [Five constructions, p. 15](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/five-constructions/constructions.pdf#page=15) |
| [387 · p-adic Littlewood conjecture](problems/387/) | Partial progress | Digit-block relations constrain candidate exceptions to the mixed Littlewood conjecture. |
| [407 · Decidability of conjugacy for shifts of finite type](problems/407/) | Partial progress | Explicit factorizations test changes to edges between two components. The general conjugacy decision problem remains open. |
| [439 · Strict convexity in planar first-passage percolation](problems/439/) | Prior result | Earlier work implies the listed claim. Three related manuscripts treat flat faces, interfaces and concentration. |
| [447 · Do all triangular billiards have some periodic trajectory?](problems/447/) | Partial progress | Fan itineraries and an exact orbit test a proposed construction for obtuse triangles. |
| [485 · Cutoff for Vertex-Transitive Expander Graphs](problems/485/) | Partial progress | A nonbacktracking path-count criterion and two failed constructions isolate what a transitive expander counterexample would need. |

### Quantum information & computation

| Problem | Status | Progress |
|---|---|---|
| [377 · Entropy Photon-Number Inequality](problems/377/) | Prior result | The finite-energy theorem and a later filtering argument cover the finite-entropy beam-splitter target. |
| [397 · Permanent Anti-Concentration and Robust Classical Hardness of BosonSampling](problems/397/) | Prior result | A small-ball estimate of Koehler and Leung implies the listed Gaussian permanent anti-concentration statement. |

### Theoretical computer science

| Problem | Status | Progress |
|---|---|---|
| [120 · Log-Rank Conjecture in Communication Complexity](problems/120/) | Partial progress | Signed rectangle representations give a communication bound when negative overlaps are small. Finding such a representation for every low-rank matrix remains open. |
| [221 · Deterministic polynomial-time exact bipartite matching](problems/221/) | Partial progress | A [counterexample to the affine-slice determinant test](problems/221/affine-slice/) leaves the general search problem open. |
| [325 · Fourier Entropy-Influence Conjecture](problems/325/) | Partial progress | The notes separate the entropy cost of naming the first spectral coordinate from that of naming the rest, and test lifts and cyclic examples. |
| [389 · Evasiveness Conjecture for Graph Properties](problems/389/) | Partial progress | The argument treats monotone graph properties determined by component sizes. |
| [399 · Trifference Problem: Exponential Rate of Ternary Perfect 3-Hash Codes](problems/399/) | Partial progress | A lower bound on the number of Sherali–Adams rounds limits the box-counting approach. The optimal trifference rate remains unknown. |
| [411 · Existence of EFX Allocations for Additive Indivisible Goods](problems/411/) | Partial progress | Complaint graphs, insertion searches and rematching examples identify obstacles to building complete additive EFX allocations. |
| [419 · Output-Polynomial Enumeration of Minimal Hypergraph Transversals](problems/419/) | Partial progress | An exact extension test gives polynomial delay for incidence relations covered by logarithmically many rectangles. A self-dual family with short output forces exponentially many profiles in the unrestricted algorithm. |
| [424 · Plurality Is Stablest: Balanced Positive-Correlation Clause](problems/424/) | Partial progress | The notes study the small-correlation expansion under a centroid condition and test selectors based on Gaussian block maxima. |
