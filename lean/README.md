# Lean proofs for three ProofAtlas research drafts

This directory tracks the [three manuscripts and their archived checks](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/80a4dcf191c5ddde409642495ace6a82e4e6af53/problems).
The exact sharp-constant question in #378 has a Lean proof. The other two
main arguments are in progress in this revision.

| Draft | Paper-to-Lean map | Verified scope in this revision |
|---|---|---|
| #259 | [Geometry and analysis](docs/259.md) · [Finite Hermite matrices](docs/spectral.md) | A sampled derivative criterion, the actual sphere modes, a priori estimates and metric selection. The spectral limit and attainment remain open here. |
| #326 | [Radial tests](docs/326.md) · [Passage times](docs/detours.md) | Directional convergence in mean, the lower certificate lemmas, the uniform gap and strict subcriticality for positive time constants. The characterization of actual growth sets is still in progress. |
| #378 | [Main proof](docs/378.md) · [Localization](docs/localization.md) · [Particle transfer](docs/transfer.md) · [Grid encoding](docs/encoding.md) | [The sharp constant and Theorem 1.1](ProofAtlas/LiebOxford/Sharp.lean) and [particle reduction, Theorem 1.2](ProofAtlas/LiebOxford/ParticleReduction.lean). |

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
The proof supplies an error guarantee without a practical numerical evaluation.

## Reproduce

Use Linux with elan and bubblewrap (user namespaces enabled). From this
directory run

```sh
lake exe cache get
./verification/verify.sh
```

The toolchain and Mathlib are pinned to 4.35.0. The manifest fixes transitive
revisions. The script builds both entry points, audits the axioms of all
project declarations loaded by [Solution](Solution.lean), runs the sandboxed
Lake comparator and replays Solution and its imports from a fresh kernel.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
[compare.sh](verification/compare.sh) supplies an empty mount point in a
separate namespace on hosts without `/run/user`. It keeps Lake's sandbox
enabled.

[Challenge](Challenge.lean) fixes the types of the intermediate results in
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
