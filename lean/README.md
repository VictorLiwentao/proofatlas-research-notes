# Lean proofs for three ProofAtlas research drafts

**In progress. None of the three main theorems is proved here.** The files in
this directory track intermediate results for the manuscripts at
[80a4dcf](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/80a4dcf191c5ddde409642495ace6a82e4e6af53/problems).
The following guides distinguish the proved steps from the remaining work.

| Draft | Proofs and audits | Main remaining steps |
|---|---|---|
| #259 | [Geometry and reciprocal substitution](docs/259.md) · [Finite Hermite matrices and trial vectors](docs/spectral.md) | Prove compactness and regularity for the selected metrics, finish the trial estimates, and derive the spectral limit and attainment |
| #326 | [Radial tests and proof audit](docs/326.md) · [Four-sample estimates and passage times](docs/detours.md) | Establish the remaining phase and shape results, then verify the complete radial test for all compact convex bodies |
| #378 | [Energy and array bounds](docs/378.md) · [Localization](docs/localization.md) · [Particle transfer](docs/transfer.md) · [Grid encoding](docs/encoding.md) | Combine localization with the stopping rule, normalize the bounded pieces and derive the universal upper bound |

The [comparator targets](Challenge.lean) include the curvature equation,
its reciprocal reparametrization, the shifted Rayleigh formula, weak
compactness of the four-sample class, the finite-box second moment, the
radial minimization, the finite array witness, and the reduction from a mean
particle bound to an almost-sure cap. The last result uses measurable
transfers directly on the probability law and avoids a compactness argument
for a minimizing configuration. Other targets cover the Coulomb kernel decomposition, finite row rounding,
and an upper passage-time estimate along varying laws and directions.
For #259 the sampled derivative criterion characterizes prescribability
using a family of finite systems with real sample sites. The proposed
spectral formula still requires a separate proof.

The comparison also covers orthonormality of the spherical modes and
selection of metrics with converging curvatures, convergence in mean for
passage times along lattice rays, and both lower certificate lemmas.
For #378 the targets include the explicit fixed-particle witness, ball
localization, and encoding a normalized bounded piece by actual words.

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
