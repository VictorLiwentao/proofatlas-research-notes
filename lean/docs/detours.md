# #326 · Four samples and finite-box passage times

[Lean source](../ProofAtlas/FPP/Detours.lean) · [Version 2 manuscript](../../problems/326/fpp-shapes.tex) · [Proof audit](../../problems/326/verification.md)

All declarations below are in `ProofAtlas.FPP`. The law space is
`ProbabilityMeasure ℝ≥0` with its weak topology. Only the minimum of four
independent samples has a second-moment constraint. The normalized class
allows an atom at zero of any size, as required for compactness.

| Paper location | Lean declarations | Established conclusion |
| --- | --- | --- |
| §1, §2 | `fourSamples`, `minFour`, `momentSq`, `normalizedLaws` | Finite product law, minimum, extended second moment, normalized class D |
| (2.3) | `fourSamples_tail`, `tail_mul_le_momentSq`, `normalized_tail` | The minimum tail is the fourth power of the single-edge tail. Markov gives the stated estimate on D |
| §2 before (2.4) | `normalizedLaws_tight`, `momentSq_eq_iSup`, `normalizedLaws_closed`, `normalizedLaws_compact` | Tightness and closedness imply weak compactness by Prokhorov's theorem |
| Lemma 2.1, cap | `normalized_cap_tail` | A sample exceeds the level-n cap with probability at most 1/n² |
| (2.4), single step | `FourRoutes.cost_tail`, `FourRoutes.cost_secondMoment`, `FourRoutes.chainCost_secondMoment` | Tail estimate at threshold 9s and the second-moment estimates for a step and a chain of steps |
| (2.4), lattice | `Lattice.detour_valid`, `Lattice.detour_nodup`, `Lattice.eastRoutes`, `Lattice.detour_chain` | The four listed walks are valid, edge-disjoint and simple in their edges. Translations, reflections and swaps concatenate the cheapest local walks inside the box |
| (2.4), first inequality | `Lattice.boxTime_secondMoment`, `Lattice.finiteTime_secondMoment` | For every b ≥ ‖z‖∞ + 2 the integral of the squared passage time is at most (1458 ‖z‖∞)², including for the product over exactly the box edges |
| Theorem 4.1, fixed graph | `Lattice.boxTime_continuous`, `Lattice.finiteTime_continuous`, `Lattice.boxLaw_continuous`, `Lattice.cap_lintegral_error`, `Lattice.finiteMean_continuous` | Continuity of passage times in the weights and of their expectations on the normalized law space |
| (2.1), right side | `Lattice.passageTime`, `Lattice.shift_measurePreserving`, `Lattice.expected_add_le`, `Lattice.tendsto_meanTime_div`, `Lattice.timeConstant_eq_inf` | The limit of expected passage times divided by distance along a ray equals the infimum of these ratios |
| (2.4), lattice directions | `Lattice.timeConstant_lipschitz`, `Lattice.timeConstant_neg`, `Lattice.timeConstant_nsmul`, `Lattice.timeConstant_add_le` | Lipschitz estimate, symmetry, homogeneity and triangle inequality on integer vectors |
| Theorem 4.1, upper estimate | `Lattice.tendsto_boxTime`, `Lattice.tendsto_finiteMean`, `Lattice.timeConstant_upperSemicontinuous` | Passage times and expectations on increasing boxes converge to their infinite-volume counterparts. The expected time constant in a lattice direction is upper semicontinuous in the law |

## Proof details and audit

* **Atoms and tightness.** Using strict tails, the event that the minimum exceeds s is exactly the product of four open rays. Markov's inequality still applies with a weak threshold on the squared minimum. On D this gives s · ν((s,∞))² ≤ 1. The intervals [0, δ⁻²] therefore leave at most δ mass outside. Truncating the squared minimum gives bounded continuous tests on the product measure. Monotone convergence expresses the moment as their supremum, which proves closure.
* **Heavy tails.** Mark one maximal-weight edge per route. The least route time is at most nine times the minimum of those four marked weights. The maximizing marks depend on the environment, so independence applies only after ranging over all *fixed* markings. There are at most 9⁴ choices. The union bound proves the tail estimate. Bounding the square by 9² times the sum of all marked minimum squares proves the moment bound directly. These arguments never use the mean of a single edge.
* **Geometry.** The fourth walk runs via (−1,2) and (2,2). Every step is checked against Manhattan distance one. Unordered pairs encode edges. Arbitrary returns are allowed in the infimum, and a chain of cheap local walks gives a particular witness. Cauchy–Schwarz for the sum of at most 2‖z‖∞ terms allows overlapping local walks. In the product-space proof, projecting out all coordinates except the adjacent pairs in the box leaves the cost unchanged and gives exactly the finite edge product.
* **Fixed graph.** A given walk has continuous cost, giving the upper semicontinuity of the infimum. For the lower bound choose a scalar strictly below one. On a neighborhood of the initial weights, each new edge weight is at least this scalar times its old value. Only the finitely many positive weights need restrictions. Taking infima preserves this inequality. This avoids a choice of shortest paths at ties. Truncating the continuous cost at n loses at most (1458 ‖z‖∞)² / n in expectation, uniformly over D. Hence finite-box expectations are continuous under weak convergence.

* **Infinite volume.** The infimum of all costs over all finite boxes accounts for every finite walk. Passage time is upper semicontinuous in the weights by testing a single walk at a strict threshold. The product law is invariant under translation because reindexing the unrestricted set of symmetric coordinates preserves independence and the common marginal. Concatenation implies subadditivity of expectations. Fekete's lemma identifies the limit and infimum of the normalized expectations. Monotone convergence from above is legitimate for increasing boxes because the detours give the initial integrable bound. Approximating first by a long ray and then by a large fixed box proves upper semicontinuity in the law.

## Boundary of the result

Fekete's lemma controls expectations. The almost-sure and L¹ assertions
in (2.1), the phase criterion, the shape theorem, the remaining rational
rounding coupling, the uniform gap and the full radial criterion are
outside these results. See the [overall map](326.md) for the remaining
parts of the argument.
