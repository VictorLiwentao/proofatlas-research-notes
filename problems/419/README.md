# 419 · Output-Polynomial Enumeration of Minimal Hypergraph Transversals

**Partial progress** · Theoretical computer science

## Question

Determine whether all inclusion-minimal transversals of an arbitrary finite hypergraph can be enumerated in time polynomial in the combined size of the input hypergraph and the complete output list.

## Progress

An explicit family has short transversal lists and exponentially large ordered decision diagrams for every variable order.

The published reduction from 3-SAT gives a quantitative consequence of any output-polynomial algorithm. Its conditional lower bound assumes ETH, refuted by OpenAI in October 2026. The unrestricted enumeration problem remains open. [Reduction](https://arxiv.org/abs/2610.11473) · [SAT counting theorem](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf)

An exact extension test gives polynomial delay for incidence relations covered by logarithmically many rectangles. A self-dual family with short output forces exponentially many profiles in the unrestricted algorithm.

## Research files

- [notes/private-profiles.md](notes/private-profiles.md)
- [notes/private-profiles.pdf](notes/private-profiles.pdf)
- [notes/private_profiles.py](notes/private_profiles.py)

- [notes/check.py](notes/check.py)
- [notes/research.md](notes/research.md)
- [notes/research.pdf](notes/research.pdf)

[Source for the question](https://arxiv.org/abs/2407.00694)

[Return to the problem index](../../README.md)
