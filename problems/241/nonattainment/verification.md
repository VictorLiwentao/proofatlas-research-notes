# Proof audit and relation to the sharp constant

[Manuscript](nonattainment.pdf) · [Source](nonattainment.tex) · [Finite checks](check.py)

## What the result would establish

For each positive integer m let K(m,∞) be the supremum of the real Grothendieck ratio over nonzero matrices with m rows and any finite number of columns. The argument gives

$$K(m,\infty)=K(m,2^{m-1})<K_G.$$

The equality is a finite linear programming reduction. Strictness is the research claim. It applies to matrices with arbitrary real entries, repeated directions and arbitrary vector dimensions. The proof does not fix an order of the vector-valued Grothendieck constant.

A consequence is that for any fixed row budget one can in principle find a rational matrix beating **every** matrix within the budget. The maximum for the budget is an algebraic number by compactness and real quantifier elimination, since the sign constraints are finite and the vector problem uses a bounded dimension. Enumerate larger rational matrices and compare their ratios by the same procedure. Density and strictness guarantee termination. This gives no practical complexity bound.

The [ProofAtlas target](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) is entry 241 in the December 5 list. It asks for the sharp universal real constant. Nonattainment does not identify that value, give an improved numerical bound, or exclude a closed formula. An earlier note gives an exact series, whose computational cost prevents its use for new digits.

## External input

* [Heilman, Jones and Malavolta, arXiv:2610.10477v2, Lemma 3.5(ii), pp. 10–11](https://arxiv.org/pdf/2610.10477v2#page=10) gives a **single** probability law on pairs of odd, graded Gaussian sign functions whose mean correlation is exactly t/K_G. See their Lemma 3.3 for compactness. Their numerical bounds play no role.
* [Jones, arXiv:2610.16180v2, Theorem 3.8](https://arxiv.org/pdf/2610.16180v2) supplies the graded compactification. This addresses a source dependency listed as forthcoming in the first preprint. The paper here invokes the rounding result as an external theorem. The present checks do not reprove those preprints.
* [Braverman, Makarychev, Makarychev and Naor, Theorems 1.1 and 1.3](https://arxiv.org/pdf/1103.6161#page=4) provide a second way to finish once Proposition 4.3 is proved. Both endings use the same crossing argument. They are not independent verifications of the entire proof.

## Points to check most closely

1. **Normalization and merging.** The same line can occur on both sides. Merge orientations with their signs first. The classical bound can only decrease. Using equal random signs on the merged indices bounds the diagonal sum in absolute value. The vector objective is one, so the off-diagonal linear multiplier is strictly positive.
2. **Off-diagonal injectivity on bounded odd functions.** A finite exponential sum with distinct positive bases and at least one nonzero coefficient is eventually nonzero. A bounded odd function in the kernel therefore has bounded total grade. Its finite-block conditional expectations are bounded polynomials and vanish. No claim of injectivity on all of L² is needed.
3. **Simultaneous state selection.** A pointwise change could alter both signs and incur an interaction cost. By cutting a positive-measure improvement set with a thin interval one gets a gain of order h and an error of order h². There are only finitely many off-diagonal pairs and each pair has a bounded bivariate density in the selected coordinate. The diagonal term is included exactly.
4. **Exceptional sets.** The analytic argument takes place on each finite block. The sign pair can be represented by a deterministic label off a null analytic zero set. Minimal multiplicity followed by maximal distinct root count yields regular separating graphs even when a defining function has a multiple root.
5. **Crossings.** Two prescribed evaluations are jointly onto in each finite block. If their lifted interfaces meet, the restriction of a third evaluation is a submersion unless both normals lie along the same grade-one line. Linear independence of three tensor powers of distinct directions at grades ≥ 2 is essential. Under the submersion condition all other boundaries can be avoided at once. The score on four open regions then recovers the mixed difference exactly.
6. **Infinite tails.** Conditional tails at two sites need not have a joint density on infinite product space. The positivity argument in (3.1) only uses positive-probability rectangles. Analyticity on every finite block and the tail law show that the conditional probability of a positive event is positive almost everywhere. This permits comparing essential normals at different sites.
7. **One common line.** For nonconstant fg a single-sign flip occurs for all sufficiently large blocks. It couples to every flip changing the other sign. For constant fg the trace-free interaction on distinct lines has some nonzero symmetric entry because its linear multiplier is nonzero. The conditional-expectation argument prevents the common line from escaping to infinity.
8. **Dilation.** Only after reduction to one ordinary linear form is the common Gaussian vector finite dimensional. Its rescalings have equivalent laws. Compactness of the one-dimensional off-diagonal multiplier follows from exponential decay. A nonzero analytic weak-limit response bounds the number of jumps of the dilated sign functions on a fixed interval. Finally the uniquely farthest standardized jump cannot cancel in the differentiated identity.
9. **Uniformity over columns.** Optimize nonnegative column weights with one inequality per left sign vector up to reversal. A basic optimal solution has at most 2^(m−1) positive weights. Compactness in that fixed size upgrades strictness for individual matrices to a uniform gap for the row budget.

## Finite checks and source search

The [recorded run](checks.log) verifies 280 tensor independence instances, 49 adjoint rank calculations, 3,600 mixed differences and 135 unique-distance tests by exact arithmetic. It also tests all eight sectors of a coplanar CHSH example where a hyperplane rule really does give constant score. This example explains why the crossing proof has a parallel-normal exception.

Searches on December 12, 2026 included arXiv and OpenAlex combinations of “Grothendieck constant” with attainment, finite matrix, finite settings, extremizing sequence, finite order, strict monotonicity and Hermite projections. [Xie and Zhang](https://arxiv.org/abs/2608.14817) prove finite-dimensional nonattainment for the separate König bilinear form. [Designolle, Vértesi and Pokutta](https://arxiv.org/abs/2409.03739) address fixed vector dimension. These statements do not imply the matrix-size conclusion. The search did not establish priority for this draft.
