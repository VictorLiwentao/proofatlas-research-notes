module

public import ProofAtlas.Nirenberg.Oscillation
public import ProofAtlas.Nirenberg.Projection

/-! # Pointwise variance estimates for the degree-64 example in §7 -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Round
open Harmonic

theorem value_variance (n : ℕ) (s : Sphere) :
    (∑ i : Coherent.Mode n, (Yhat (Series.incl i) s / weight (Series.incl i))^2) ≤ 2 := by
  rw [Series.sum_modes (fun i => (Yhat i s / weight i)^2)]
  classical
  let z : Mode := ⟨0,0⟩
  have hz : z ∈ modes n := mem_modes.mpr (Nat.zero_le _)
  have h (i : Mode) : (Yhat i s / weight i)^2 ≤
      (Yhat i s / eigen i)^2 + (if i = z then 1 else 0) := by
    by_cases he : i = z
    · subst i
      simp [weight,eigen,z]
    rw [ite_eq_right he,add_zero,div_pow,div_pow]
    have hl : i.1 ≠ 0 := by
      rintro h
      rcases i with ⟨l,j⟩
      change l = 0 at h
      subst l
      have e : j = 0 := by ext; omega
      exact he (by rw [e])
    have hpos : 0 < eigen i := by
      have h₀ : 0 < (i.1:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
      unfold eigen
      positivity
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpos)
      (pow_le_pow_left₀ hpos.le (by unfold weight; linarith) _)
  apply (Finset.sum_le_sum (fun i (_ : i ∈ modes n) => h i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left hz]
  linarith [inverse_eigen_sq n s]

theorem lap_variance (n : ℕ) (s : Sphere) :
    (∑ i : Coherent.Mode n,
      (-eigen (Series.incl i)*Yhat (Series.incl i) s / weight (Series.incl i))^2) ≤
      ((n:ℝ)+1)^2 := by
  have h (i : Mode) : (-eigen i * Yhat i s / weight i)^2 ≤ (Yhat i s)^2 := by
    rw [div_pow,mul_pow,neg_sq,div_le_iff₀ (sq_pos_of_pos (weight_pos i)),mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by unfold eigen; positivity)
    unfold weight
    linarith
  apply (Finset.sum_le_sum (fun i _ => h (Series.incl (n:=n) i))).trans
  rw [Series.sum_modes (fun i => (Yhat i s)^2),diagonal_eq,← Series.sum_modes (fun _ => 1)]
  rw [Finset.sum_const, Finset.card_univ, Coherent.card_mode, nsmul_eq_mul]
  simp

theorem first_variance (s : Sphere) :
    (∑ i : Coherent.Mode 64, (Yhat (Series.incl i) s / (64 * weight (Series.incl i)))^2) ≤ 1/2000 ∧
    (∑ i : Coherent.Mode 64,
      (-eigen (Series.incl i)*Yhat (Series.incl i) s / (64 * weight (Series.incl i)))^2) ≤ 2 := by
  have scale (a b : ℝ) : (a / (64*b))^2 = (a/b)^2/64^2 := by
    rw [mul_comm, ← div_div, div_pow]
  simp only [scale,← Finset.sum_div]
  constructor
  · linarith only [value_variance 64 s]
  have h := lap_variance 64 s
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

end ProofAtlas.Nirenberg.Spectral.Round
