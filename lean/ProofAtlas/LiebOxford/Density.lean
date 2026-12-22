module

public import ProofAtlas.LiebOxford.Witness
public import ProofAtlas.LiebOxford.Kernels

/-!
# Rounding and score estimates

The integer cube root overestimates the density term by at most a factor
1 + Q^(-2/3). The resulting energy bound holds even for an empty array.
-/

@[expose] public section

noncomputable section

namespace ProofAtlas.LiebOxford

open Finset

private theorem cube_of_rpow (m : ℕ) : ((m : ℝ) ^ (1/3 : ℝ)) ^ 3 = m := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem ceilCubeRoot_bounds (m : ℕ) :
    (m : ℝ)^(1/3 : ℝ) ≤ ceilCubeRoot m ∧
    (ceilCubeRoot m : ℝ) < (m : ℝ)^(1/3 : ℝ) + 1 := by
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [cube_of_rpow]
    exact_mod_cast (ceilCubeRoot_le_iff m _).mp le_rfl
  · by_cases h : ceilCubeRoot m = 0
    · rw [h, Nat.cast_zero]
      positivity
    have hlt : (ceilCubeRoot m - 1)^3 < m := by
      rw [← not_le, ← ceilCubeRoot_le_iff]
      omega
    have hx : ((ceilCubeRoot m - 1 : ℕ) : ℝ) < (m : ℝ)^(1/3 : ℝ) := by
      apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
      rw [cube_of_rpow]
      exact_mod_cast hlt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hx
    linarith

private theorem relative_rounding (Q c : ℕ) (hq : 0 < Q) :
    (ceilCubeRoot (Q^2*c) : ℝ) ≤
      (1 + (Q : ℝ)^(-2/3 : ℝ)) * ((Q^2*c : ℕ) : ℝ)^(1/3 : ℝ) := by
  by_cases hc : c = 0
  · have hr : ceilCubeRoot 0 = 0 := Nat.eq_zero_of_le_zero
      ((ceilCubeRoot_le_iff _ _).mpr (by simp))
    simp only [hc, mul_zero, hr, Nat.cast_zero]
    positivity
  refine (ceilCubeRoot_bounds _).2.le.trans ?_
  rw [add_mul, one_mul]
  apply add_le_add_right
  have hm : (Q : ℝ)^2 ≤ ((Q^2*c : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right (Q^2) (Nat.pos_of_ne_zero hc)
  have he := Real.rpow_le_rpow (by positivity) hm (by norm_num : (0 : ℝ) ≤ 1/3)
  calc
    1 = (Q : ℝ)^(-2/3 : ℝ) * ((Q : ℝ)^2)^(1/3 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_add (by positivity)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

namespace Grid

variable (g : Grid)

def H (w : g.Word) : ℝ :=
  (∑ i, ((g.count w i : ℝ) / g.Q)^(4/3 : ℝ)) / g.h

theorem H_nonneg (w : g.Word) : 0 ≤ g.H w := by
  have hh := g.h_pos
  unfold H
  positivity

private theorem H_eq (w : g.Word) :
    g.H w = (∑ i, (g.count w i : ℝ) * ((g.Q^2*g.count w i : ℕ) : ℝ)^(1/3 : ℝ)) /
      ((g.h : ℝ) * (g.Q : ℝ)^2) := by
  have hq := Nat.zero_lt_of_lt g.hQ
  have hh := g.h_pos
  unfold H
  rw [Finset.sum_div, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  let c := g.count w i
  have hc : (c : ℝ)^(4/3 : ℝ) = c * (c : ℝ)^(1/3 : ℝ) := by
    rw [show (4/3 : ℝ) = 1 + 1/3 by ring,
      Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num), Real.rpow_one]
  have hq' : (g.Q : ℝ)^2 = (g.Q : ℝ)^(4/3 : ℝ) * ((g.Q : ℝ)^2)^(1/3 : ℝ) := by
    rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_add (by positivity)]
    norm_num
  push_cast
  rw [Real.div_rpow (by positivity) (by positivity), hc, Real.mul_rpow (by positivity)
    (by positivity)]
  nth_rw 2 [hq']
  field_simp
  rfl

/-- The rounded denominator at any array, with its relative error. -/
theorem density_bounds (w : g.Word) :
    g.H w ≤ (g.Hhat w : ℝ) ∧
    (g.Hhat w : ℝ) ≤ (1 + (g.Q : ℝ)^(-2/3 : ℝ)) * g.H w := by
  have hh := g.h_pos
  have hq := Nat.zero_lt_of_lt g.hQ
  rw [H_eq, Hhat, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  simp only [Rat.cast_mul, Rat.cast_natCast]
  constructor
  · exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (ceilCubeRoot_bounds _).1 (by positivity)) (by positivity)
  · rw [← mul_div_assoc, mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (relative_rounding _ _ hq) (by positivity)

theorem G_le_score_mul (w : g.Word) : g.G w ≤ g.score w * g.Hhat w := by
  rcases (g.Hhat_nonneg w).eq_or_lt with h | h
  · have hq := Nat.zero_lt_of_lt g.hQ
    have hh := g.hh
    have hz := h.symm
    unfold Hhat at hz
    have hs := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    have hc (i : g.Cell) : g.count w i = 0 := by
      have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hs i (mem_univ i)
      by_contra hn
      have hp : 0 < g.count w i := Nat.pos_of_ne_zero hn
      have hr : 0 < ceilCubeRoot (g.Q^2 * g.count w i) := by
        rw [← not_le, ceilCubeRoot_le_iff]
        simp [Nat.ne_of_gt hp, Nat.ne_of_gt hq]
      exact (ne_of_gt (by positivity)) he
    rw [← h, mul_zero, G, directSum]
    simp only [hc, Nat.cast_zero, zero_mul, sum_const_zero, zero_div, zero_sub, neg_nonpos]
    have hs' := g.hs
    refine div_nonneg (sum_nonneg fun a _ => sum_nonneg fun u _ => sum_nonneg fun v _ => ?_)
      (by positivity)
    split
    · cases w a u <;> cases w a v <;> simp only [pair, B] <;> positivity
    · exact le_rfl
  · rw [score, div_mul_cancel₀ _ h.ne']
    exact le_max_left _ _

/-- Both rounding losses, expressed multiplicatively without requiring a
prior numerical estimate for the continuum constant. -/
theorem rounded_score_bound (w : g.Word) :
    (g.G w : ℝ) * (1 - 1 / (16 * (g.t : ℝ))) ≤
      (g.quotient : ℝ) * (1 + (g.Q : ℝ)^(-2/3 : ℝ)) * g.H w := by
  have ht : (1 : ℝ) ≤ g.t := by exact_mod_cast g.ht
  have hm : (0 : ℝ) ≤ 1 - 1 / (16 * (g.t : ℝ)) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  have hx : (g.score w : ℝ) * (1 - 1 / (16 * (g.t : ℝ))) ≤ g.quotient := by
    have h := (Rat.cast_le (K := ℝ)).mpr (g.quotient_lower w)
    push_cast at h
    exact h
  have hd : (0 : ℝ) ≤ g.Hhat w := by exact_mod_cast g.Hhat_nonneg w
  have hb : (0 : ℝ) ≤ g.quotient := by exact_mod_cast g.quotient_pos.le
  have he : (g.G w : ℝ) ≤ (g.score w : ℝ) * g.Hhat w := by
    exact_mod_cast g.G_le_score_mul w
  refine (mul_le_mul_of_nonneg_right he hm).trans ?_
  rw [mul_right_comm, mul_assoc (g.quotient : ℝ)]
  exact mul_le_mul hx (g.density_bounds w).2 hd hb

end Grid

end ProofAtlas.LiebOxford
