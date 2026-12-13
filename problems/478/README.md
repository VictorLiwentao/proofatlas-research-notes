# 478 · The Erdős–Ulam problem

**Prior result** · Combinatorics & discrete geometry

## Question

Prove that no everywhere dense subset S of the Euclidean plane has rational distance between every pair of its points, or construct such an everywhere dense rational-distance set.

## Progress

The negative answer was previously deduced from Bombieri–Lang. Recent manuscripts and a separate Lean development address the required arithmetic or the original problem. See the [source and verification notes](cross-distances/verification.md) for the scope of each claim.

Our [four-landmark proof](cross-distances/#2-a-direct-four-landmark-argument) derives the full negative answer from Theorem A of OpenAI’s December 11 preprint. The stronger [two-set theorem](cross-distances/) allows the distances within each set to be arbitrary. Under weak Bombieri–Lang, sufficiently large sets with rational cross-distances lie on a common line or circle apart from at most four or three points of each set, respectively.

The [geometric classification](cross-distances/#4-classifying-all-low-genus-projections) for eight landmarks and the [sharpness examples](cross-distances/#8-why-four-and-three-cannot-be-reduced) are independent of that arithmetic hypothesis. The earlier orbit notes are preserved below.

## Research files

- [Rational distances between two planar sets](cross-distances/)
- [Proof audit and earlier results](cross-distances/verification.md)
- [Exact arithmetic checks](cross-distances/check.js) · [Output](cross-distances/checks.log)

- [notes/mobius-orbits.md](notes/mobius-orbits.md)
- [notes/mobius-orbits.pdf](notes/mobius-orbits.pdf)

[Solymosi and de Zeeuw on the question](https://arxiv.org/abs/0806.3095)

[Return to the problem index](../../README.md)
