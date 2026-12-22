# Lieb–Oxford §7.2 · Enumerating the maximum score

[Enumerate.lean](../ProofAtlas/LiebOxford/Enumerate.lean) supplies an executable scan for the finite maximum in [Enumeration.lean](../ProofAtlas/LiebOxford/Enumeration.lean). All names below are under `ProofAtlas.LiebOxford`. The score is the exact rational `Grid.score` from [Formula.lean](../ProofAtlas/LiebOxford/Formula.lean).

| Manuscript step | Lean declarations | What is checked |
| --- | --- | --- |
| Count all arrays | `Grid.wordCount_eq`, `Grid.card_word` | The search has exactly (d + 1)^(KQ) indices, with d = side³. |
| Visit each array once | `Grid.letter`, `Grid.decode` | A bijection from indices to all words, including empty rows, repeated cells and empty slots. |
| Retain the largest score | `Grid.scan`, `Grid.scan_le_iff`, `Grid.enumerate_eq_maxScore` | The final rational is precisely the finite maximum, starting from zero. |
| Bound the scan state | `Grid.running_exists`, `Grid.running_eq`, `level_index_bits`, `level_running_bound` | Every count is visited. The index and counter have explicit bit bounds. Every partial maximum inherits any common bound on zero and individual scores. |
| Compute the interval | `enumerate_interval`, `enumerate_error` | At level n ≥ 1 the rational returned is a lower bound for the sharp constant and adding 12/2ⁿ gives an upper bound. Level p + 4 gives error strictly below 2⁻ᵖ. |

## Arithmetic and storage

The decoder first extracts a row as a base-(d + 1)ᴷ digit, then a slot in that row as a base-(d + 1) digit. The least significant digits correspond to row zero and slot zero. The digit zero means an empty slot. Subtracting one from a positive digit gives a cell number whose three base-side coordinates are obtained by division and remainder. The bijection uses Mathlib's `finFunctionFinEquiv`, `finSuccEquiv` and `finProdFinEquiv`.

The scan starts with the count of arrays and a score of zero. From counter m + 1, decode index m and continue with counter m and the larger of the old and new scores. At counter zero return the current best. The implementation never constructs the full set of arrays. The proof compares its result to the abstract finite maximum using the bijection and nonnegativity of every score.

For n ≥ 1, put t = 2ⁿ and B = 70 · 9 · 2¹⁶ · n · t⁶⁶. Every index is strictly less than 2ᴮ, so `Nat.size` of the index is at most B. The count itself can equal a power of two and the scan counter uses at most B + 1 bits. The score update compares two rationals and selects one. Consequently any bit bound shared by zero and the individual scores remains valid throughout. These are statements about the mathematical states of the algorithm. They give no estimate of the Lean compiler's physical memory use.

### Sizes of the rational accumulators

[ScoreBits](../ProofAtlas/LiebOxford/ScoreBits.lean) defines `Fits q B` by
bounding the magnitude of the reduced numerator and the positive denominator
by 2ᴮ. For inputs with bounds a and b, multiplication and division use
a + b, and addition or subtraction uses a + b + 1. Taking the reciprocal
also covers zero with Lean’s convention. The lemma `Fits.partialSum`
applies to every finite subset, so a bound on the number of summands covers
the subtotals in any order.

The proof bounds all grid distances by the side length and every cell
count by KQ. It then follows the definitions of both kernels, both sums,
the density and the score. The expression `scoreBits t` uses only natural
constants, addition, multiplication and fixed powers of t. The theorem
`score_fits` gives this explicit polynomial bound for an arbitrary array
at t = 2ⁿ. [Register](../ProofAtlas/LiebOxford/Register.lean) combines
it with the counter bound in `running_size`. The bound is for the
maximum-score scan. Computing the moment quotient would involve other
accumulators.

## Small executable check

Run the following from the Lean package directory. The comparison uses a small auxiliary grid with 81 arrays. Both maxima evaluate to 1/10. The theorem proving their equality applies to every grid. The actual levels in the manuscript are impractical to enumerate.

```sh
lake build ProofAtlas.LiebOxford.Enumerate
lake env lean --stdin <<'LEAN'
import ProofAtlas.LiebOxford.Enumerate
open ProofAtlas.LiebOxford
def testGrid : Grid :=
  ⟨1, 2, 1, 2, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
#eval testGrid.wordCount
#eval testGrid.enumerate
#eval testGrid.maxScore
#print axioms Grid.enumerate_eq_maxScore
#print axioms level_index_bits
#print axioms level_running_bound
#print axioms enumerate_interval
#print axioms enumerate_error
LEAN
```
