module

public import ProofAtlas.LiebOxford.Truncation

/-!
# The maximum-score interval and enumeration size

Section 7 gives an alternative finite approximation that requires no
power sums. We give explicit constants for the number of arrays.
-/

@[expose] public section

namespace ProofAtlas.LiebOxford

open Finset

def Grid.maxScore (g : Grid) : ℚ := univ.sup' univ_nonempty g.score

theorem Grid.maxScore_attained (g : Grid) : ∃ w : g.Word, g.maxScore = g.score w := by
  obtain ⟨w, _, h⟩ := exists_mem_eq_sup' univ_nonempty g.score
  exact ⟨w, h⟩

theorem Grid.maxScore_gt (g : Grid) : g.quotient < g.maxScore := by
  obtain ⟨w, hw⟩ := g.strict_witness
  exact hw.trans_le (le_sup' g.score (mem_univ w))

theorem maxScore_interval (n : ℕ) (hn : 1 ≤ n) :
    ((level n).maxScore : ℝ) ≤ sharp ∧ sharp ≤ ((level n).maxScore : ℝ) + 12 / 2^n := by
  constructor
  · obtain ⟨w, hw⟩ := (level n).maxScore_attained
    rw [hw]
    exact (level n).score_le_valid w sharp_least.1
  · have h : b n < (level n).maxScore := (level n).maxScore_gt
    exact (sharp_least.2 (universal_bound n hn)).trans
      (add_le_add (Rat.cast_le.mpr h.le) le_rfl)

theorem maxScore_error (p : ℕ) :
    0 ≤ sharp - ((level (p+4)).maxScore : ℝ) ∧
      sharp - ((level (p+4)).maxScore : ℝ) < 1 / (2 : ℝ)^p := by
  have h : b (p+4) < (level (p+4)).maxScore := (level (p+4)).maxScore_gt
  exact ⟨sub_nonneg.mpr (maxScore_interval _ (by omega)).1,
    (sub_lt_sub_left (Rat.cast_lt.mpr h) sharp).trans (truncation_error p).2⟩

theorem level_slots_bits (n : ℕ) (hn : 1 ≤ n) :
    (level n).bits ≤ 70 * 9 * 2^16 * n * (level n).t^66 := by
  let g := level n
  have ht : 1 ≤ g.t^54 := Nat.one_le_pow _ _ g.ht
  have hd : g.side^3+1 ≤ 2^16 * g.t^54 := by
    change (32 * g.t^18)^3 + 1 ≤ _
    rw [mul_pow, ← pow_mul]
    norm_num
    omega
  have hl : Nat.clog 2 (g.side^3+1) ≤ 70*n := by
    apply Nat.clog_le_of_le_pow
    refine hd.trans ?_
    change 2^16 * (2^n)^54 ≤ _
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq : g.Q ≤ 3 * g.t^3 * (2^16 * g.t^54) * g.t^6 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right g.K hl) hq).trans_eq ?_
  change 70 * n * (3 * g.t^3) * _ = 70 * 9 * 2^16 * n * g.t^66
  ring

/-- Explicit version of exp(O(t^66 log t)) since n = log₂ t. -/
theorem enumeration_bound (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (level n).Word ≤ 2 ^ (70 * 9 * 2^16 * n * (level n).t^66) :=
  (level n).card_word_le.trans (Nat.pow_le_pow_right (by decide) (level_slots_bits n hn))

/-- Contribution of a single pair of repeated letters, including 1/Q. -/
theorem Grid.repeated_letter (g : Grid) (i : g.Cell) :
    g.pair (some i) (some i) / g.Q = 2 / (g.s * g.Q) := by
  have hs := g.hs
  have hh := g.hh
  rw [Grid.pair, Grid.B, radius_self, max_eq_left (by linarith)]
  ring

end ProofAtlas.LiebOxford
