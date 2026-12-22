# Lieb–Oxford, Lemma 4.1

[Source manuscript, §4](../../problems/378/lieb-oxford.tex) · [Lean proof](../ProofAtlas/LiebOxford/Transfer.lean)

All names below lie in `ProofAtlas.LiebOxford.Transfer`.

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

The specialization to an admissible law retains all active points in the prescribed set almost surely. For every measurable B the expected count in B is exactly the original intensity of A ∩ B. The bound is on the actual number of active labels. In particular, no tail estimate, regularity of the marginal, or existence of an optimal law is needed. The subsequent padding construction of Lemma 4.2 remains a separate step.
