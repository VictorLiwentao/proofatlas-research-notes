module

public import ProofAtlas.LiebOxford.Series

/-!
# Closing the cost of the finite approximation

Given an energy bound of 8, realization bounds each score. The rational
moment and integer rounding losses then total at most 1/t.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory

theorem Grid.score_le_valid (g : Grid) (w : g.Word) {C : ℝ} (hc : ValidConstant C) :
    (g.score w : ℝ) ≤ C := by
  have hc' := hc.pos
  have hH : (0 : ℝ) ≤ g.Hhat w := by exact_mod_cast g.Hhat_nonneg w
  rw [Grid.score, Rat.cast_div, Rat.cast_max, Rat.cast_zero]
  rcases hH.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hc'.le
  rw [div_le_iff₀ h, max_le_iff]
  refine ⟨?_, by positivity⟩
  by_contra! he
  let T := (2+C) * (g.K : ℝ)^2 / ((g.G w : ℝ) - C * g.Hhat w) + 1
  have hgap := sub_pos.mpr he
  have ht : 0 < T := by unfold T; positivity
  have hs : (2+C) * (g.K : ℝ)^2 / T < (g.G w : ℝ) - C * g.Hhat w := by
    rw [div_lt_iff₀ ht, mul_comm _ T, ← div_lt_iff₀ hgap]
    exact lt_add_one _
  rw [add_mul, add_div, mul_div_assoc C] at hs
  obtain ⟨h₁, h₂⟩ := g.realize_bounds w ht
  have h₃ := (hc _ g.hK (g.realize w T ht)).trans h₁
  linarith [mul_le_mul_of_nonneg_left h₂ hc'.le]

theorem level_Q_lower (n : ℕ) : (level n).t ^ 9 ≤ (level n).Q := by
  let g := level n
  change g.t ^ 9 ≤ 3 * g.t ^ 3 * (g.side ^ 3 + 1) * g.t ^ 6
  rw [show 9 = 3 + 6 by decide, pow_add]
  apply Nat.mul_le_mul_right
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem level_density_error (n : ℕ) (hn : 1 ≤ n) :
    ((level n).Q : ℝ)^(-2/3 : ℝ) ≤ 1 / (16 * ((level n).t : ℝ)) := by
  let g := level n
  have ht : (2 : ℝ) ≤ g.t := by
    have h : 2 ≤ (2:ℕ)^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
    exact_mod_cast h
  have ht' : 0 < (g.t : ℝ) := by linarith
  have hq : (g.t : ℝ)^9 ≤ g.Q := by exact_mod_cast level_Q_lower n
  have hs := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 2/3)
  rw [← Real.rpow_natCast_mul ht'.le, show ((↑(9:ℕ) : ℝ)*(2/3)) = ↑(6:ℕ) by norm_num,
    Real.rpow_natCast] at hs
  rw [show (-2/3 : ℝ) = -(2/3) by ring, Real.rpow_neg (by positivity), ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans ?_ hs
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (le_trans (by norm_num : (16:ℝ) ≤ 2^5) (pow_le_pow_left₀ (by norm_num) ht 5)) ht'.le

theorem level_G_upper (h8 : ValidConstant 8) (n : ℕ) (hn : 1 ≤ n) (w : (level n).Word) :
    ((level n).G w : ℝ) ≤ ((b n : ℝ) + 1 / (level n).t) * (level n).H w := by
  let g := level n
  have hs := g.score_le_valid w h8
  have hs' : (0 : ℝ) ≤ g.score w := by exact_mod_cast g.score_nonneg w
  have ht : 0 < (g.t : ℝ) := by exact_mod_cast g.ht
  have hm : (g.score w : ℝ) * (1 - 1 / (16 * (g.t : ℝ))) ≤ (b n : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (g.quotient_lower w)
    push_cast at h
    exact h
  have h' : (g.G w : ℝ) ≤ (g.score w : ℝ) * (g.Hhat w : ℝ) := by
    exact_mod_cast g.G_le_score_mul w
  refine (h'.trans (mul_le_mul_of_nonneg_left (g.density_bounds w).2 hs')).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (g.H_nonneg w)
  have hle := mul_le_mul_of_nonneg_left (level_density_error n hn) hs'
  have he := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 1 / (16 * g.t))
  have ht' : (1 : ℝ) / g.t = 16 * (1 / (16 * (g.t : ℝ))) := by ring
  change (g.score w : ℝ) * (1 + (g.Q : ℝ)^(-2/3 : ℝ)) ≤ (b n : ℝ) + 1 / g.t
  rw [ht']
  linarith

theorem level_family_upper (h8 : ValidConstant 8) (n : ℕ) (hn : 1 ≤ n)
    {C : Type*} [Fintype C] (w : C → (level n).Word) (hw : (∑ c, (level n).H (w c)) ≤ 1) :
    (∑ c, ((level n).G (w c) : ℝ)) ≤ (b n : ℝ) + 1 / (level n).t := by
  have hb : (0 : ℝ) < b n := by exact_mod_cast b_pos n
  refine (Finset.sum_le_sum fun c _ => level_G_upper h8 n hn (w c)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) hw

end ProofAtlas.LiebOxford
