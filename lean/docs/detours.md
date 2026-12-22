# #326 · Four samples and finite-box passage times

[Passage times](../ProofAtlas/FPP/Detours.lean) · [Extension](../ProofAtlas/FPP/TimeConstant.lean) · [Upper test](../ProofAtlas/FPP/Upper.lean) · [Cost stability](../ProofAtlas/FPP/CostStability.lean) · [Coupling](../ProofAtlas/FPP/Coupling.lean) · [Rounding](../ProofAtlas/FPP/Rounding.lean) · [Version 2 manuscript](../../problems/326/fpp-shapes.tex) · [Proof audit](../../problems/326/verification.md)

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
| (2.4), all real vectors | `Lattice.planeTime_location`, `Lattice.timeSeminorm`, `Lattice.timeSeminorm_point`, `Lattice.timeSeminorm_lipschitz` | The unique continuous extension agreeing with the rescaled samples is a seminorm on ℝ² with Lipschitz constant 1458 |
| §2 and Theorem 4.1 | `Lattice.planeTime_joint_upperSemicontinuous`, `Lattice.planeTime_le_rawUpper`, `Lattice.rawUpper_continuous` | Joint upper semicontinuity in the law and direction. Fixed finite-graph upper bounds are continuous |
| (2.6) | `Lattice.graphs_finite`, `Lattice.upper`, `Lattice.upper_attained`, `Lattice.planeTime_le_upper` | The upper entry, including the default and correction, is a finite minimum and bounds the time constant of its own law |
| Theorem 4.1, first inequality of (4.2) | `Lattice.exists_graphBound_lt`, `Lattice.upper_eventually_lt`, `Lattice.upper_tendsto` | The upper limit along varying laws, observation points and levels is bounded by the limiting law’s seminorm at the limiting direction. At a fixed law and direction the entries converge |
| §2, correction term | `Lattice.boxEdges_ncard`, `Lattice.Trip.cut`, `Lattice.Trip.adjust_finset`, `Lattice.boxTime_error` | Exact count 4b(2b+1) and the deterministic graph perturbation bound, even for walks traversing one bond repeatedly |
| (2.7) | `Lattice.failedEdges_measure`, `Lattice.exceptional_cost`, `Lattice.coupled_mean_bound`, `Lattice.coupled_bracket` | An arbitrary one-edge coupling as in (2.5) gives both inequalities, with the correction from (2.6) |
| Lemma 2.1 | `Lattice.Rounding.quantize_le`, `quantize_bound`, `row_normalized`, `row_atom`, `row_zero`, `chosen_isRow` | The actual coupling has downward order, preserves the normalized class, and has masses in multiples of 1/n⁸ on the required capped mesh |
| (2.7), all n ≥ 1 | `Lattice.Rounding.rows_finite`, `Lattice.Rounding.exists_covering_row` | The family of such rows is finite. Every normalized law has one row giving both bounds in every direction |

## Proof details and audit

* **Atoms and tightness.** Using strict tails, the event that the minimum exceeds s is exactly the product of four open rays. Markov's inequality still applies with a weak threshold on the squared minimum. On D this gives s · ν((s,∞))² ≤ 1. The intervals [0, δ⁻²] therefore leave at most δ mass outside. Truncating the squared minimum gives bounded continuous tests on the product measure. Monotone convergence expresses the moment as their supremum, which proves closure.
* **Heavy tails.** Mark one maximal-weight edge per route. The least route time is at most nine times the minimum of those four marked weights. The maximizing marks depend on the environment, so independence applies only after ranging over all *fixed* markings. There are at most 9⁴ choices. The union bound proves the tail estimate. Bounding the square by 9² times the sum of all marked minimum squares proves the moment bound directly. These arguments never use the mean of a single edge.
* **Geometry.** The fourth walk runs via (−1,2) and (2,2). Every step is checked against Manhattan distance one. Unordered pairs encode edges. Arbitrary returns are allowed in the infimum, and a chain of cheap local walks gives a particular witness. Cauchy–Schwarz for the sum of at most 2‖z‖∞ terms allows overlapping local walks. In the product-space proof, projecting out all coordinates except the adjacent pairs in the box leaves the cost unchanged and gives exactly the finite edge product.
* **Fixed graph.** A given walk has continuous cost, giving the upper semicontinuity of the infimum. For the lower bound choose a scalar strictly below one. On a neighborhood of the initial weights, each new edge weight is at least this scalar times its old value. Only the finitely many positive weights need restrictions. Taking infima preserves this inequality. This avoids a choice of shortest paths at ties. Truncating the continuous cost at n loses at most (1458 ‖z‖∞)² / n in expectation, uniformly over D. Hence finite-box expectations are continuous under weak convergence.

* **Infinite volume.** The infimum of all costs over all finite boxes accounts for every finite walk. Passage time is upper semicontinuous in the weights by testing a single walk at a strict threshold. The product law is invariant under translation because reindexing the unrestricted set of symmetric coordinates preserves independence and the common marginal. Concatenation implies subadditivity of expectations. Fekete's lemma identifies the limit and infimum of the normalized expectations. Monotone convergence from above is legitimate for increasing boxes because the detours give the initial integrable bound. Approximating first by a long ray and then by a large fixed box proves upper semicontinuity in the law.

* **All directions.** Scaling each of two integer points by the other denominator proves a Lipschitz bound independent of denominators. The infimum over all rational samples plus 1458 times the distance gives a Lipschitz extension. Rounding both coordinates of a real point down on successively finer common grids proves density. Applying continuity to the triangle inequality and integer homogeneity on these grids yields the real seminorm. Joint upper semicontinuity follows by approximation with one rational sample at a time.

* **Upper entries.** For a strict upper threshold first approximate the direction on a grid of the square boundary. Each numerator has exactly the grid denominator as its sup norm. A long multiple of this vector gives the desired expectation by subadditivity. An enlarged finite box suffices for a strict inequality. Fix this single box and numerator while varying the edge law and direction. Continuity of the box mean and convergence of the correction term preserve the inequality eventually. This works even if the finite minimum is realized by different graphs at every level.

* **Changes in the law.** To compare two edge fields when one bond changes, decompose any walk at that bond. Concatenating two affected segments requires only one crossing when the first and last uses have the same orientation. Opposite orientations let us join the retained pieces at the same vertex, dropping both crossings. Induction over changed bonds bounds the total extra cost by the sum of the edge perturbations even when shortest paths are tied. Outside the exceptional event this costs at most the edge count divided by n. The event itself has probability at most twice the edge count divided by n². Hölder's inequality bounds the additional expectation using the second moment of the original box time.

* **Rounding.** An alternative to rounding the CDF is to round each positive cell probability down to a multiple of 1/n⁸ and move the remaining probability to the atom at zero. Given a cell of mass p with rounded mass q, keep it if an independent uniform draw is at most q/p. A null cell contributes nothing. Each of the n⁵ positive cells loses at most 1/n⁸. The cap event has probability at most 1/n², so the total error is at most 2/n². This produces a row in exactly the prescribed family. The count at zero is obtained by subtracting all positive counts from n⁸. Independence of four draws yields the moment constraint directly by order. The same coupling works throughout the box and in every direction.

## Boundary of the result

Fekete's lemma controls expectations. The almost-sure and L¹ assertions
in (2.1), the phase criterion, the shape theorem, the full rational
table generator, the uniform gap and the full radial criterion are
outside these results. See the [overall map](326.md) for the remaining
parts of the argument.
