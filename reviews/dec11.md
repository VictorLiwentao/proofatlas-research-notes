# Review of two proposed solutions

December 11, 2026 · Review of the written arguments and replay of the supplied checks

**December 13 update.** This review records the earlier drafts. See the [comparison with Henriksson’s December 8 proposals](../problems/421/) and the [revised Lean proof and benchmark comparison](../problems/380/). The December 11 running-time proposal is outside the current Witsenhausen theorem.

**Conclusion.** Both drafts address the general parameters of their respective questions. I found no decisive counterexample or fatal gap in the core arguments on this pass. I would describe #421 as a proposed general solution to the stated nonrecursive counting problem and #380 as a proposed exact limit representation with quantitative approximation guarantees. Neither result has independent confirmation here.

The [December 5 ProofAtlas file](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) lists #421 as open with solved subcases and #380 as open. This edition predates both drafts. It contains no assessment of either submission.

## #421 · Kazhdan–Lusztig polynomials

[GitHub paper and checks](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/kazhdan-lusztig-polynomials) · [Brenti, Problem 1.10, pages 5–6](https://www.samuelfhopkins.com/OPAC/files/proceedings/brenti.pdf#page=5)

Brenti asks for an explicit combinatorial set and statistic. He specifically explains why Deodhar’s recursive definition of the set is usually excluded. The draft defines membership by two finite graphs, with no input from a previous polynomial or selection on shorter words. A reduced expression can be fixed from the outset. The resulting set can depend on that expression, and the claimed generating polynomial is independent of it.

### Steps checked

1. In the phase comparison, the product of translation differences kills precisely the nonprimitive Fourier frequencies. Integer counts make the remaining evaluations Galois conjugate. This validates the determinant test even at composite orders.
2. The stalk shift is consistent with [Soergel, 6.1, 6.4, 6.6](https://arxiv.org/abs/math/0403496) and [Elias–Williamson, §§3.1 and 3.5](https://arxiv.org/abs/1212.0791). Removing the product of length-many roots lowers the generating degree by twice the endpoint length. The adjusted monomials are triangular by the last differing mask bit. Their diagonal factors are signed real roots and stay nonzero at the all-ones specialization.
3. The key projection argument survives the presence of extra realization variables. Specializing only the entries of a projection at those variables equal to zero preserves the commutators and the reduction modulo the positive-degree ideal. This witnesses a generically invertible lower block D. In the block matrix with entries (0,b,c,D), the composite bD⁻¹c kills the bottom degree of the top summand. Its degree-zero endomorphisms are scalars, so this composite vanishes. The image is therefore a graph over the complement.
4. Evaluation at ones recovers the reduced stalk only after quotienting by the earlier degrees. On equal-degree coefficients evaluation has no effect. The final column selection counts the dimension left in each degree after removing the complement.

**Qualification.** The selection test has cancellations inside it. It implements linear independence using counts of matchings. This is compatible with the literal nonrecursive statement. Its acceptance as the intended combinatorial explanation is a separate question. The draft supplies neither a local cancellation-free membership test nor an independent proof of positivity.

## #380 · Witsenhausen’s two-controller problem

[Paper](../problems/380/original/witsenhausen.pdf) · [Harvard problem statement](https://people.seas.harvard.edu/~ho/DEDS/OO/Lecture4/Slide01.html)

The original question asks for an optimal pair and its exact cost. The paper takes λ as the coefficient of the squared first action. In the common convention with k² the conversion is λ = k².

### Steps checked

1. The lower cost bound requires that every true optimizer have an approximating word. The argument uses an entire cost function for a fixed optimal decoder, a count of intervals skipped by the first controller, and rounding with a positive tilt. This covers jumps of a monotone forward policy without assuming forward continuity.
2. If all scores have error at most τ¹⁶ and a covering word has excess cost at most τ²⁶, the minimum score v obeys v − τ¹⁶ − τ²⁶ ≤ V ≤ v + τ¹⁶. This implies the stated interval. The series telescopes. Its content is the explicit error bound for each finite term.
3. For a fixed prefix length j, the set of prefixes extendible to depth m is finite, nonempty, and decreases with m. Its least element eventually stabilizes. These stabilized prefixes agree with one another. After stabilization, every continuation lies within twice τⱼ⁴⁸ of its level-j word on the level-j window. Letting j grow proves convergence even with several optima. The common growth bound and lower semicontinuity then give an optimal limiting policy.
4. The precision bound for the faster algorithm depends on sharing one polynomial across all contact intervals. Its stated use of [Basu, Theorem 2.27](https://arxiv.org/abs/1409.1534) has one block of O(p) real variables and a scalar universal variable. The bound is for a fixed positive parameter box. The full elimination algorithm has not been run.

**Qualification.** One cannot infer from a small cost gap that a particular selected controller is close to its ultimate limit. At ties there is no stopping certificate for that assertion in this proof. This is a limitation of effective recovery. It does not invalidate the limit argument. [Saldi, Yüksel and Linder, Theorem 12](https://arxiv.org/abs/1511.04657) already give convergence in cost, and [Zhu](https://arxiv.org/abs/2609.18992) studies optimal limit points. The proposed quantitative bounds and deterministic selection need separate novelty assessment. The historical scope of “determine” is important when describing a limit solution.

## Reproducibility

Both SHA-256 manifests matched. The GitHub source for #421 had the same Git blob ID as the local source, 02ceeada357aba7f4e95649740bfae3752a4bbd9. All five replays in fresh working copies matched their saved logs byte for byte.

| Draft | Command | Coverage |
|---|---|---|
| #421 | python certificate.py | Direct rank and matching certificate for 12321 in type A₃ at the identity |
| #421 | python check.py --long --golden | 16 words including infinite and noncrystallographic cases |
| #421 | python check.py --s4 | All 66 reduced words in S₄, 959 word–endpoint pairs |
| #421 | python check.py --multiple | 6 additional test words with higher coefficients |
| #380 | python check.py | 20 comparisons on example formulas and one delayed-prefix example |

The finite checks do not verify the general theorems. This review does not establish priority or provide formal verification.
