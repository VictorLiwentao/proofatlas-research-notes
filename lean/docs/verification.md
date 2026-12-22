# Verification record

The three proofs are in the [Lean package](../README.md). The inputs are
the drafts and verification notes at [80a4dcf](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/80a4dcf191c5ddde409642495ace6a82e4e6af53/problems).
The Git tree of `lean/ProofAtlas` for these checks is
`51eb478c041485ef0875f046fae0b5bc71ef1cde`.
Run `git rev-parse HEAD:lean/ProofAtlas` to compare it with a checkout.
The [manifest](../lake-manifest.json) pins all nine dependencies.
The project uses Lean and Mathlib 4.35.0.

## Results

| Check | Observed result |
|---|---|
| `lake build` | Passed for the development tree and a separate build using a new project build directory and the pinned dependency cache |
| Module coverage | All 396 proof modules imported, comprising 131 for Nirenberg, 198 for first passage and 67 for Lieb–Oxford |
| [Axiom audit](../verification/Audit.lean) | 8,465 project declarations through Solution, including private auxiliaries |
| Separate Challenge audit | 8,291 project declarations, with the same axiom policy |
| `#print axioms` | All 100 names in each entry point reported exactly `propext`, `Classical.choice` and `Quot.sound` |
| [Lake comparator](../comparator.json) | Accepted 100 theorem statements and 86 definitions in the sandbox. The default Lean kernel accepted the exported solution |
| `lake env leanchecker --fresh Solution` | Exited successfully after replaying Solution and its imports from an empty kernel environment |
| `lake env leanchecker --verbose Challenge` | Exited successfully after replaying the Challenge declarations against their imports |
| [Statement map](../formalization.yaml) | All 61 mapped declarations found in the specified Lean modules |
| [Finite examples](../verification/Examples.lean) | Passed for the first radial level, the rational mass table, sphere integrals and the small score and quotient calculations |
| [Polar examples](../verification/PolarExamples.lean) | Level-one distances of 1 and 2 for the unit square and diamond at budget 1 |
| [Array examples](../verification/ArrayExamples.lean) | Exhaustive 6,561-array auxiliary test passed, including the moment ratio and the first padding radius |
| [Draft checks](../verification/check_sources.sh) | Source SHA-256 manifests and compared Python output matched for all three problems and the archived first version of #326 |

The two axiom counts overlap. Each traversal checks the transitive axiom
dependencies of declarations defined in the imported project modules.
Only one entry point is loaded at a time because they expose the same
checkpoint names. [Challenge](../Challenge.lean) gives explicit types and
checked proofs. [Solution](../Solution.lean) inherits the types of the
underlying theorems. These entry points share definitions. Comparator
checks the correspondence and exported proof terms. The mathematical
interpretation of those definitions is documented separately for
[#259](259.md), [#326](326.md) and [#378](378.md).

## Reproduction

From `lean/` on Linux with elan, Git, Python and bubblewrap installed,
run the following commands. The Python draft checks require SymPy 1.14.0.

```sh
lake exe cache get
./verification/verify.sh
lake env leanchecker --verbose Challenge
./verification/check_sources.sh
```

The Lean verification script runs the build, pin and coverage checks,
examples, both axiom audits, comparator and fresh replay. The last two
kernel checks were run concurrently for this record. The script runs
them sequentially to reduce peak memory. The separate Challenge replay
and archived Python checks are additional commands. The examples and
archived logs are independent of the universal proofs.
