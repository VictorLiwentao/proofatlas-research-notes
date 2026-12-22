# Lieb–Oxford, grid encoding and equal weights

[Source manuscript, §6](../../problems/378/lieb-oxford.tex) · [Bounded-count transfer](transfer.md)

All declarations below lie in `ProofAtlas.LiebOxford`.

| Paper step | Lean declaration | What the proof establishes |
|---|---|---|
| §6.1, random shift | [Grid.cut_measure, Grid.address_measure, Grid.exists_shift](../ProofAtlas/LiebOxford/Shift.lean) | The integrated kernel of separated pairs is at most twice the squared mass divided by the side length. |
| §6.1, finite partition | [Grid.pair_partition, Grid.partition_F](../ProofAtlas/LiebOxford/Partition.lean) | A bounded set meets only finitely many boxes. The loss in F is at most m²/L. |
| Half-open cells | [Grid.box_eq](../ProofAtlas/LiebOxford/Encoding.lean) | The cells cover the box of side hℓ. Boundary ties follow the half-open interval convention. |
| §6.2, encoding | [Grid.measurable_encode, Grid.encode_count, Grid.encode_pairs](../ProofAtlas/LiebOxford/Encoding.lean) | Pack active labels in increasing order into K slots. Multiplicities survive. The error per configuration is bounded by 10hK times its count divided by s². |
| Row law | [Grid.rowLaw_intensity, Grid.rowLaw_cost, Grid.encode_restriction](../ProofAtlas/LiebOxford/Encoding.lean) | The pushforward distribution is a probability on the finite row alphabet. It preserves each cell intensity and bounds mean pair cost. |
| Density | [Grid.rowH_le](../ProofAtlas/LiebOxford/EnergyLoss.lean) | Hölder on each measurable subset of a cell of volume h³ gives the required 4/3 moment inequality. |
| Direct energy | [Grid.direct_row_le, Grid.total_loss_on](../ProofAtlas/LiebOxford/EnergyLoss.lean) | Integration over cell pairs with softened kernel. The loss summed over disjoint boxes is at most the full difference-kernel loss. |
| Lemma 6.1 | [Grid.encode_F](../ProofAtlas/LiebOxford/EnergyLoss.lean), [Grid.encode_family, snap_level](../ProofAtlas/LiebOxford/Snapping.lean) | The direct and pair errors on the whole family are at most 3/t and 1/t, respectively. The theorem also proves the total density and mass bounds. |
| §6.3, probability simplex | [compress_rows](../ProofAtlas/LiebOxford/Compression.lean) | Preserve each mean and total probability, keep the pair cost from increasing, and reduce the support to at most d+1 rows. |
| Equal weights | [Grid.equal_weight_array, Grid.round_row_law, round_level_family](../ProofAtlas/LiebOxford/Rounding.lean) | Construct exactly Q rows by rounding multiplicities and filling unused positions with empty rows. The aggregate rounding error is at most 1/(2t). |
| Combined bound | [snap_and_round](../ProofAtlas/LiebOxford/Snapping.lean) | Actual arrays with total H at most one and total restricted F at most the sum of their G values plus 9/(2t). |
| §§6.1–6.3 | [encode_bounded_piece](../ProofAtlas/LiebOxford/Partition.lean) | The normalized bounded piece admits actual words with total H at most one and F at most the sum of G plus 11/(2t). |

## Proof choices

Use one common shift parameter in all three coordinates. In one dimension, a change of floor index between x and y forces a translated grid boundary in the interval between the two points. Translate the corresponding event back into each fundamental interval and use disjointness. Its measure is at most the separation. The union bound in three dimensions only needs the marginal shifts. The coordinate distances sum to at most twice the Euclidean distance, so the integrated Coulomb cost of separated pairs is bounded, with the extended-real convention that zero times infinity is zero. Averaging gives one shift that works for the entire density. The proof uses the factor 2 here in place of the manuscript’s sharper √3. Both give the same allowance of 1/t in F at the specified mass and side length.

For a measurable piece D with mass at most t³, one may apply Lemma 4.1 separately to each intersection of D with a grid box. The expected counting measure on that intersection is unchanged. Each expected pair cost is bounded above by the corresponding restriction of the original law. This suffices because the estimate compares the sum of the restricted energies. There is no independence assumption between points within a row. A possible repeated cell label still incurs a pair charge. The Coulomb cost at a collision is infinite.

Row compression uses the vectors consisting of a constant coordinate and the cell counts. Above d+1 positive weights, linear dependence provides a direction preserving all constraints. Choose its sign so subtraction cannot increase the expected pair cost. Move by the minimum ratio of a positive input weight to a positive direction entry. At least one weight vanishes, and no new row enters the support. This yields the desired small support by induction, avoiding minimizer existence. Rounding each retained weight down to a multiple of 1/Q decreases expected counts. The lost mass can be K times the lost probability. Using the direct kernel bound 1/(2s) on the difference of the two quadratic forms then charges a loss proportional to the original mass of that box. This factor permits a uniform estimate over any finite number of boxes.

The theorem `snap_and_round` takes an admissible law and a measurable piece of mass at most t³ with restricted density moment at most one. It applies to any given finite family of disjoint translated grid boxes. It controls the sum of the within-box energies. The theorem `encode_bounded_piece` also selects the boxes when D is bounded, using the shift argument above. Normalization by dilation and construction of sharp continuum witnesses are separate arguments.
