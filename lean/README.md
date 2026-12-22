# Lean proofs for three ProofAtlas research drafts

This directory tracks the [three manuscripts and their archived checks](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/80a4dcf191c5ddde409642495ace6a82e4e6af53/problems).
The guides below map the three original questions and each numbered theorem
and corollary of the current drafts to their Lean proofs. They also explain
where the proofs use different arguments. The archived source files and
their original status notes have been left unchanged.

| Draft | Paper-to-Lean map | Verified scope in this revision |
|---|---|---|
| #259 | [Geometry and analysis](docs/259.md) · [Finite Hermite matrices](docs/spectral.md) | [The original question](ProofAtlas/Nirenberg/Original.lean) and [Theorem 1.1](ProofAtlas/Nirenberg/Main.lean), including the spectral limit and attainment. [Theorem 1.2 and Corollary 6.2](docs/sharp-topology.md) and [Theorem 5.1](docs/effective-259.md). |
| #326 | [Radial tests](docs/326.md) · [Passage times](docs/detours.md) · [Almost sure convergence](docs/almostsure.md) | [The original question and Theorem 1.1](ProofAtlas/FPP/Occurrence.lean), including optimal moment and attainment. [Theorem 1.2](docs/finite-dimension.md), [Theorem 1.3](docs/interpolation.md) and [Theorem 1.4](docs/infinite-support.md). |
| #378 | [Main proof](docs/378.md) · [Localization](docs/localization.md) · [Particle transfer](docs/transfer.md) · [Grid encoding](docs/encoding.md) | [The sharp constant and Theorem 1.1](ProofAtlas/LiebOxford/Sharp.lean), [Theorem 1.2](ProofAtlas/LiebOxford/ParticleReduction.lean) and [Corollary 7.1](ProofAtlas/LiebOxford/FixedUniform.lean). |

## Which smooth functions are Gauss curvatures?

[The Nirenberg theorem](ProofAtlas/Nirenberg/Original.lean) applies to every
smooth real function K on the unit two-sphere. In both stereographic
charts the unknown metric is the induced round metric multiplied by
$e^{2u}$ for a single smooth real function u. Its Gaussian curvature is
computed from the Christoffel symbols.

At level n take the largest eigenvalue of the [real symmetric matrix](docs/spectral.md)
constructed from the harmonic coefficients of K through degree 4n.
Subtract n times the squared H⁻¹ norm of those coefficients and take
the positive part. These scores converge. A metric of curvature K exists
exactly when the limit is positive. In that case the limit is the
greatest possible minimum of $e^{-u}$ and a metric attains it.
Its reciprocal is the [least maximum length dilation](ProofAtlas/Nirenberg/Dilation.lean).
The [level-64 check](ProofAtlas/Nirenberg/RoundCheck.lean) proves a
shifted top eigenvalue of at least 3/4 for the constant target 1.

[Exact arithmetic](docs/effective-259.md) gives a rational algorithm for
the spherical integrals before normalization and a proof of algebraicity
for the fixed coefficients. The separate [interpolation theorem](ProofAtlas/Nirenberg/Exact.lean)
shows that every finite cutoff can be matched at every positive floor.
For a floor above the optimum, the least L² norm of a match grows linearly
with the cutoff.

## Which planar first-passage shapes occur?

[The occurrence theorem](ProofAtlas/FPP/Occurrence.lean) is an equivalence
for every compact convex subset of the plane. It uses almost sure inner
and outer inclusions for all sufficiently large real times. The law is
Borel, i.i.d. on nearest-neighbour edges, with mass at zero below the bond
threshold and a finite second moment of the minimum of four independent
samples. The proof includes the [positivity threshold](ProofAtlas/FPP/Sharpness.lean)
and [existence and uniqueness of the compact shape](ProofAtlas/FPP/LawNorm.lean)
for each admissible law. The [product probability space](ProofAtlas/FPP/Detours.lean)
uses all unordered pairs of lattice vertices as coordinates. The walk
and [percolation](ProofAtlas/FPP/Percolation.lean) definitions read only
nearest-neighbor coordinates.

The origin must lie in the interior. The other condition is boundedness
of the [radial tests](ProofAtlas/FPP/Generator.lean). The level alone
determines each finite family of rational vectors. Each vector uses at
most two radial measurements. For bodies with the origin in their interior, bounded tests converge
to a limit that equals their supremum and is the least four-sample moment scale among
realizing laws. In the unbounded case the tests tend to infinity. This countable
test leaves the square question undecided.
The [law selection rule](docs/selection.md) specifies a minimizing law
by a weak limit. It uses infinite occurrence. For rational polygons the
[polar distance algorithm](docs/polar.md) gives certified approximations
to the distance from the specified moment class.

The [contact criterion](docs/cone.md) describes where the time constant
agrees with the unit diamond. The [finite interpolation proof](docs/finite-layers.md)
uses this criterion and a [cubical proof of Poincaré–Miranda](docs/miranda.md).
In d distinct sector directions, the data from laws with at most k
atoms have Hausdorff dimension min(d, 2k−1) for k ≥ 1. For d ≤ 2k−1
a common open box is realized by both these laws and laws with smooth
densities. [Countably many directions](docs/interpolation.md) admit a
continuous choice of laws for the prescribed intervals in Theorem 1.3.
Their shapes contain a closed copy of the Hilbert cube.

The [rational box algorithm](ProofAtlas/FPP/BoxSearch.lean) searches
for strict signs at the extreme vertices and returns rational endpoints.
The [infinite-support construction](docs/infinite-support.md) provides a
single limit shape produced by a law on rational values in [1,2].
Every finite law fails to realize that shape, even with unrestricted
nonnegative real edge times. Two executable routines approximate the
law in total variation and the body by rational polygons in Hausdorff
distance. Their proofs guarantee termination for every positive rational
tolerance. No useful bound on the search time is claimed.

## The Lieb–Oxford constant

[The original statement](ProofAtlas/LiebOxford/Sharp.lean) quantifies over
all positive particle numbers and all symmetric probability measures.
The density is derived from the sum of the one-coordinate marginals. The
two Coulomb terms retain the infinite value at coincidences. The theorem
identifies the **least** universal constant as

$$
b_1+\sum_{n=1}^{\infty}(b_{n+1}-b_n).
$$

[The rational terms](ProofAtlas/LiebOxford/Formula.lean) are finite
expressions. A [prescribed symmetric law](ProofAtlas/LiebOxford/Prescription.lean)
violates the bound at each $b_n$. Every admissible law satisfies the
bound at $b_n+12/2^n$. The series converges absolutely and truncation at
$b_{p+4}$ has error strictly below $2^{-p}$. The array counts are immense.
The [error accounting](ProofAtlas/LiebOxford/Remainder.lean) gives the
sharper bound $11.5/2^n$. The [maximum-score algorithm](docs/enumeration.md)
certifies an interval while retaining one array index and the best score.
The proof supplies an error guarantee without a practical numerical evaluation.

## Reproduce

The [verification record](docs/verification.md) lists the checked source
tree, module counts, audit results and commands.

Use Linux with Git, Python 3, elan and bubblewrap (user namespaces enabled). From this
directory run

```sh
lake exe cache get
./verification/verify.sh
```

The [toolchain](lean-toolchain) pins Lean 4.35.0. The
[manifest](lake-manifest.json) fixes [Mathlib 4.35.0](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
and every transitive revision. The script builds both entry points,
checks the dependency revisions and module list, then runs
[finite examples](verification/Examples.lean),
[polar distance checks](verification/PolarExamples.lean) and
[all 6,561 toy arrays](verification/ArrayExamples.lean).
It [audits axioms](verification/Audit.lean) for the two entry points
in separate processes, runs the sandboxed Lake comparator and replays
Solution and its imports from a fresh kernel.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
[compare.sh](verification/compare.sh) supplies an empty mount point in a
separate namespace on hosts without `/run/user`. It keeps Lake's sandbox
enabled.

[Challenge](Challenge.lean) fixes the types of the results in
[comparator.json](comparator.json). [Solution](Solution.lean) uses aliases
that inherit their actual types from the proofs. Challenge itself imports
the supporting modules to prove the written statements without placeholders.
The two entry points share definitions. Comparator checks that the types
match and checks the exported proofs. The interpretation of shared
definitions and fidelity to the papers still require mathematical review.

To verify the supplied file manifests and compare the finite Python checks
byte for byte with the saved logs, install SymPy 1.14.0 as pinned in
[requirements.txt](../problems/259/requirements.txt) and run

```sh
./verification/check_sources.sh
```

These computations include both versions of #326. They are separate from
the Lean proofs.

## Provenance

The three drafts credit Wentao Li and ChatGPT (OpenAI). The Lean development
used Codex with parallel agents. The [formalization record](formalization.yaml)
includes the manuscript revisions, methods and named proof targets. For a
citation, use the [metadata](CITATION.cff) with the Git commit checked.
The formal proofs and automated checks do not establish priority or constitute
external peer review.
