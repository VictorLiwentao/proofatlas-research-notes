# Lean proofs for three ProofAtlas research drafts

**In progress. None of the three main theorems is proved here.** The files in
this directory track intermediate results for the manuscripts at
[80a4dcf](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/80a4dcf191c5ddde409642495ace6a82e4e6af53/problems).
Each row gives a statement that can be checked independently of the rest of the
manuscript.

| Source | Lean declaration | Scope |
|---|---|---|
| [#259, equation (1.1)](../problems/259/paper.tex) | [Nirenberg.gauss_density](ProofAtlas/Nirenberg/Geometry.lean) | Curvature from the induced round metric and Christoffel symbols in the two stereographic charts |
| [#326, §5](../problems/326/fpp-shapes.tex) | [FPP.rowValue_isLeast](ProofAtlas/FPP/Row.lean) | The maximum over sparse rational linear forms equals the attained minimum cost over all nonnegative scales for one row |
| [#378, §2](../problems/378/lieb-oxford.tex) | [LiebOxford.score_loss](ProofAtlas/LiebOxford/Moments.lean) | Relative loss for a finite moment quotient |
| #378, Proposition 3.2 | [LiebOxford.budget_drop](ProofAtlas/LiebOxford/Budget.lean) | The integrated budget decrease when the radius halves covers the full diagonal term for an active piece |
| #378, Lemma 4.1 | [LiebOxford.Transfer.exists_improving_move](ProofAtlas/LiebOxford/Transfer.lean) | Existence of a strictly improving particle transfer, including possible coincidences between configurations |

Names above are relative to the namespace `ProofAtlas`. In particular the
geometric computation alone does not establish the spectral criterion. The
finite minimization does not prove the input bounds for random passage times.
The budget and transfer lemmas do not establish the universal energy bound or
construct a law approaching the sharp constant.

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
