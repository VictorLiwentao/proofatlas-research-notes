# Lieb–Oxford, particle reduction and padding

[Source manuscript, §4](../../problems/378/lieb-oxford.tex) · [Lean proof](../ProofAtlas/LiebOxford/Transfer.lean)

The first table uses the namespace `ProofAtlas.LiebOxford.Transfer`.

| Paper step | Lean declaration | Scope |
|---|---|---|
| Improvement of the two configurations | `exists_improving_move` | Strict decrease of the moving particle's potential, even with shared points |
| Paired transfer | `exists_measurable_transfer` | A measurable move between configurations, preserving the combined counting measure |
| From a mean bound to a cap | `support_reduction` | Probability laws with any finite number of slots on a second countable metric space with measurable open sets |
| Pair normalization | `cost_eq_twice_pairEnergyAt`, `Reduction.pairEnergy_le` | The doubled cost equals twice the unordered pair sum, including infinite costs |
| Application to three-dimensional Coulomb laws | `restrictLaw_intensity`, `restrictLaw_pairEnergy_le`, `support_reduction_on` | Any measurable restriction of an admissible fixed-size law with restricted mass at most M |

## Proof and audit

The paper uses a minimizer and excludes improving moves on positive-measure sets. The transfer inequality is consistent with counting unordered pairs. To avoid a separate compactness argument, the Lean proof applies improving moves directly to the law.

Write a configuration as a set of active labels and an array of positions. Inactive entries contribute to neither energy nor intensity. For a donor with a distinct positions and a receiver with b positions, assume a > 3b and a > 1. In the case b = 0 any move improves the energy. Otherwise, normalize each row of reciprocal cross distances so its weights sum to one. If row i has a collision, concentrate its weight on one colliding column. The identity

$$
p_{ik} d(x_i,y_k)=u_i
$$

holds for every column, with the reciprocal of the row sum as the normalizer on regular rows and zero on collision rows. If no collision-free move improves the energy, then each normalizer times the corresponding donor potential is at most one. The triangle inequality gives

$$
\sum_k p_{ik}p_{jk} \le (u_i+u_j)/d(x_i,x_j)
\qquad(i\ne j).
$$

Summing over ordered pairs and including the diagonal yields a bound of 3a for the sum of squares of the column sums. Cauchy–Schwarz now gives a² ≤ 3ab, a contradiction. The finite choice among feasible moves is measurable. If a configuration already has infinite cost, any legal move gives the required weak cost inequality.

For a law with count at most m + 1, m ≥ 3M, let H be the event of count m + 1 and L that of count below M. The count dominates M times the sum of the indicators of H and the complement of L. Integrating and using the mean bound yields P(H) ≤ P(L). Pair the entire donor restriction with the normalized receiver restriction by a product measure, treating zero receiver mass separately. Subtract the matched receiver submeasure from the restriction outside H. Keep the unmatched part and add the two marginals after transfer. Each active count is now at most m almost surely. The expected counting measure is unchanged, and the expected pair sum has not increased. Induction gives the cap 3M.

The specialization to an admissible law retains all active points in the prescribed set almost surely. For every measurable B the expected count in B is exactly the original intensity of A ∩ B. The bound is on the actual number of active labels. In particular, no tail estimate, regularity of the marginal, or existence of an optimal law is needed.

## From a count cap to a fixed law

The following declarations lie in `ProofAtlas.LiebOxford`.

| Paper step | Lean declaration | Scope |
|---|---|---|
| Lemma 4.2, label placement | [Transfer.measurable_restore, Transfer.activeKernel_sum](../ProofAtlas/LiebOxford/Fill.lean) | Measurable increasing enumeration of active labels into K slots. Unordered pair costs between active positions are unchanged. |
| Conditional estimates | [Transfer.restore_test, Transfer.restore_pairCost](../ProofAtlas/LiebOxford/Fill.lean) | Compute the expected counting measure and bound the cost of pairs involving added points, for every capped configuration. |
| General padding | [Transfer.filled_intensity, Transfer.filled_pair, Transfer.exists_padding](../ProofAtlas/LiebOxford/FillLaw.lean) | Construct an admissible, symmetric K-particle law for each auxiliary radius T. Its F decreases by at most 2K²/T and its moment increases by at most K²/T. |
| Existence of the optimum | [ValidAt, least_validAt_of_law](../ProofAtlas/LiebOxford/Fixed.lean), [law_nonempty, least_validAt](../ProofAtlas/LiebOxford/FixedPadding.lean) | The set of valid constants at each positive particle number has a least element. |
| Lemma 4.2, limit | [ValidAt.capped, ValidAt.restriction](../ProofAtlas/LiebOxford/FixedPadding.lean) | Let T tend to infinity for arbitrary correlated laws with a count cap. |
| Theorem 1.2, local input | [ValidAt.local_bound](../ProofAtlas/LiebOxford/FixedPadding.lean) | The fixed 3M-particle inequality applies to every bounded measurable piece of mass at most M. |
| Removal of the support restriction | [tendsto_localDirect, tendsto_localPairs, tendsto_localF, valid_of_bounded](../ProofAtlas/LiebOxford/Limit.lean) | Pass to the limit along expanding balls in the direct, pair, and moment terms. |
| Corollary 7.1, fixed counts | [ValidAt.mono_number](../ProofAtlas/LiebOxford/FixedPadding.lean) | A constant valid at K is valid at every positive N ≤ K, even for unbounded support. |

For Lemma 4.2, sample K independent points in a distant ball. Overwrite the first positions with all active points, in increasing label order, then permute uniformly. The random number of added particles may depend on the positions of the original particles. Conditional on the original configuration, each pair involving an added point costs at most 2/T in expectation by the uniform-ball potential bound. This estimate also applies against a point mass. The argument uses the full K² as an upper bound on the number of pairs. The added intensity is the uniform density multiplied by the expected number of empty slots. The two densities have disjoint support, making their moments additive. The direct term increases by monotonicity.

The proof takes the limit with error bounded by (2 + |C|)K²/T for a candidate constant C. This avoids assuming its sign. Padding the empty configuration also provides an explicit admissible law at each positive particle number. To remove a spatial restriction, the direct integrals converge over increasing Cartesian products of balls. For the pair integral, the contribution from configurations lying entirely inside the ball bounds the restricted cost from below. Every configuration eventually lies inside, so those lower bounds converge to the full cost. No moment of particle positions is required.
