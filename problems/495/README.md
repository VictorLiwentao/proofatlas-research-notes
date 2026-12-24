# 495 · Ballier-Stein conjecture on decidable domino problems

**Full counterexample** · Geometry & topology

## Question

For every finitely generated group G, the domino problem on G is decidable if and only if G has a free subgroup of finite index; the domino problem asks, for finite alphabet and finitely many forbidden finite patterns on a Cayley graph with fixed finite generators, whether a global admissible labeling exists.

## Progress

A two-generator group has a decidable domino problem and finite subgroups of unbounded order. The [Lean theorem](https://github.com/VictorLiwentao/ballier-stein-domino/blob/main/Solution.lean) covers this counterexample.

The [December 10 paper](https://github.com/VictorLiwentao/ballier-stein-domino/blob/main/paper/domino.pdf) also proves that every finite quotient factors through a retained quotient. Their inverse limit is the full profinite completion. This corollary has a written proof. See the [scope of the formalization](https://github.com/VictorLiwentao/ballier-stein-domino/blob/main/paper/verification.md#profinite-completion-and-lean-scope).

[Standalone repository with paper, verification notes and Lean proof](https://github.com/VictorLiwentao/ballier-stein-domino) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000046&version=1) · [Original conjecture](https://doi.org/10.4171/GGD/439)

[Source for the question](https://arxiv.org/html/1311.4222v4)

[Return to the problem index](../../README.md)
