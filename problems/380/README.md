# 380 · Witsenhausen’s two-controller problem

**Candidate proof** · Stochastic control

[Current paper](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/paper/witsenhausen.pdf) · [Lean development](https://github.com/VictorLiwentao/witsenhausen-counterexample) · [Theorem and scope](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/SolvedProblems/Witsenhausen.lean)

The construction represents the minimum cost and selects an optimal pair by taking limits, including at ties. A tolerance on cost gives a finite approximation. The argument gives no comparable bound for the stabilization of a selected strategy at a tie.

The linked repository contains the December 12 revision. The [original paper](original/witsenhausen.pdf), [source](original/witsenhausen.tex), [checks](original/check.py) and [verification notes](original/verification.md) preserve the December 11 draft. Its comments on formalization refer to that date. See also the [December 11 review](../../reviews/dec11.md).

[All problems](../../README.md)
