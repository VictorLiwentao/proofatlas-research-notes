# 294 · Computability of the Shannon Capacity of Finite Graphs

**Partial progress** · Cryptography, coding, information & optimization

## Question

Determine whether an algorithm exists which, given the exact adjacency matrix of any nonempty finite simple graph G and an integer t>=1, halts and returns a rational a with |a-Theta(G)|<=2^(-t), where Theta(G)=sup_{m>=1} alpha(G^{boxtimes m})^(1/m), alpha is independence number and boxtimes is the strong graph product. No running-time bound is imposed.

## Progress

A type-class reduction relates Shannon capacity to finite symmetry problems. Effective convergence for arbitrary graphs remains open.

## Research files

- [notes/check.py](notes/check.py)
- [notes/research.md](notes/research.md)
- [notes/research.pdf](notes/research.pdf)

[Source for the question](https://arxiv.org/html/2010.06873v3)

## Further work

[Zero-error information theory and universality](zero-error/) collects five follow-up manuscripts. Section 5 of [the delay paper](zero-error/delay.pdf) gives a computability equivalence. The general capacity algorithm is still missing.

[Return to the problem index](../../README.md)
