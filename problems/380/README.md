# 380 · Witsenhausen’s two-controller problem

**Candidate proof** · Stochastic control

[Current paper](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/paper/witsenhausen.pdf) · [Lean development](https://github.com/VictorLiwentao/witsenhausen-counterexample) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000061&version=1) · [Theorem and scope](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/SolvedProblems/Witsenhausen.lean)

The construction represents the minimum cost and selects an optimal pair by taking limits, including at ties. A tolerance on cost gives a finite approximation. The argument gives no comparable bound for the stabilization of a selected strategy at a tie.

The [original-action theorem](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/verification/Controls.lean) proves equality of the two objectives under the policy substitutions and attainment of the original minimum.

Zixuan He’s [December 4](https://doi.org/10.5281/zenodo.24803503) and [December 10](https://doi.org/10.5281/zenodo.25040082) preprints give certified value bounds and a specified attaining pair for the benchmark $\sigma=5$, $\lambda=1/25$. Here the finite path rule selects a convergent sequence for every positive parameter pair. All optimal pairs occur as path limits, up to null sets.

The linked repository contains the December 13 revision. The [original paper](original/witsenhausen.pdf), [source](original/witsenhausen.tex), [checks](original/check.py) and [verification notes](original/verification.md) preserve the December 11 draft. Its comments on formalization refer to that date. See also the [December 11 review](../../reviews/dec11.md).

[All problems](../../README.md)
