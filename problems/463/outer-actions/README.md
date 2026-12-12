# Outer cyclic actions on counterexamples to Naimark’s problem

[Paper](naimark-outer.pdf) · [LaTeX source](paper.tex) · [Argument and source audit](verification.md) · [Finite checks](verify_finite.py)

Farah and Hirshberg ask on [page 2](https://arxiv.org/pdf/1612.01170v2#page=2) whether a counterexample to Naimark’s problem can have an outer automorphism. The proposed answer is **yes**. For any finite cyclic group of order at least two and any nonempty metrizable Choquet simplex, the paper constructs a simple unital nuclear algebra with one irreducible class and that trace simplex. Every nonidentity group element acts outerly, even in every tracial GNS von Neumann algebra.

For the shortest route to the original question, take order two and the scalar algebra as the first tensor factor. Read Sections 2–4 through the irreducible representation argument and the first part of Section 6. The trace and nuclearity conclusions are stronger than needed for the question.

This extends a line of inquiry in [the Stone–Weierstrass notes](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/8bb72b7b19f8f713d8e14b938b554853de9984a5/problems/463). General pure-state Stone–Weierstrass separation remains unresolved here. The paper does not claim the original ZFC counterexample to Naimark’s problem or the trace-space realization.

Run `sh build.sh` with a TeX Live installation to rebuild the PDF. Run `python3 verify_finite.py` with Python 3.10 or later to check the matrix identities. The written proof carries the infinite-dimensional conclusions. This package contains no Lean certification.
