# Lieb–Oxford array normalization, §7.3

[ArrayChecks.lean](../ProofAtlas/LiebOxford/ArrayChecks.lean) checks the rational definitions of [§2](../../problems/378/lieb-oxford.tex) directly on the arrays in [Formula.lean](../ProofAtlas/LiebOxford/Formula.lean). The statements hold for every `Grid`, including every level in the manuscript. All declaration names below are in `ProofAtlas.LiebOxford.Grid`.

| Array | Theorem | Checked values |
| --- | --- | --- |
| All slots empty | `blank_check` | All counts, both sums, G, the rounded density and the score vanish. |
| One copy of i in each row | `all_rows_check` | The occupied slot can vary by row. The count is Q, the pair sum vanishes, G is Aᵢᵢ/2, the rounded density is 1/h and the score is h/(2(3h+2s)). |
| One copy of i in the entire array | `one_slot_check` | For any row and slot, G is Aᵢᵢ/(2Q²), the rounded density is ⌈Q^(2/3)⌉/(hQ²) and the score is the preceding score divided by ⌈Q^(2/3)⌉. `rounded_two_thirds` identifies the integer cube-root operation with the real ceiling. |
| Two copies of i in distinct slots in one row | `repeated_check` | The pair charge is 2/(sQ) exactly once. The direct contribution is 2Aᵢᵢ/Q². Their difference is nonpositive and the score vanishes. |
| An identical pair with other entries allowed | `repeated_charge` | The summand for the two distinct slots, including the row normalization, remains 2/(sQ) regardless of every other slot. |

`placed_count` and `placed_pairSum` establish the formulas for any selected subset of rows, with one chosen slot per selected row. `placed_eq_sparse` relates these arrays to the strictly positive examples in [Witness.lean](../ProofAtlas/LiebOxford/Witness.lean).
