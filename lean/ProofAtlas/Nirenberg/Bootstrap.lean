module

public import ProofAtlas.Nirenberg.Exponential

/-! # Elliptic bootstrap for the distributional limit equation

The two derivative gain comes directly from testing with each spherical
mode. The nonlinearity is controlled in every integer Sobolev space
of order at least two by uniform estimates for polynomial approximants.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic

open Surface Filter Topology MeasureTheory

namespace Sobolev

variable {v K : Sphere → ℝ} {C : ℝ} {k : ℕ}

theorem expPoly_uniform (hk : 2 ≤ k) (h : OrderBound k v C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n s, |expPoly v n s| ≤ B := by
  obtain ⟨M,hM,hm⟩ := algebra hk
  let B := Real.exp 2 * Real.exp (2*M*C)
  refine ⟨Real.sqrt (256*B), Real.sqrt_nonneg _, fun n s => ?_⟩
  have hB : OrderBound k (expPoly v n) B :=
    OrderBound.of_mem (expPoly_mem _ _) (expPoly_bound h hM hm n)
  have he : normSq 2 (n*n) (expPoly v n) ≤ B := hB.lower hk (modes (n*n))
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((linfty (expPoly_mem _ _) s).trans
    (mul_le_mul_of_nonneg_left he (by norm_num)))

theorem expPoly_coeff (hk : 2 ≤ k) (h : OrderBound k v C)
    (ht : TendstoUniformly (truncation v) v atTop) (hK : Smooth K) (i : Mode) :
    Tendsto (fun n => coefficient (K * expPoly v n) i) atTop
      (𝓝 (coefficient (K * areaRatio v) i)) := by
  obtain ⟨B,_,he⟩ := expPoly_uniform hk h
  obtain ⟨D,hD,hd⟩ := bound_function ((smooth_Yhat i).mul hK)
  let F (f : Sphere → ℝ) := fun p => Yhat i (chart true p) *
    (K (chart true p) * f (chart true p)) * area p
  have hl : Tendsto (fun n => ∫ p, F (expPoly v n) p) atTop (𝓝 (∫ p, F (areaRatio v) p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => D*B * area p) ?_
      (integrable_area.const_mul _) ?_ ?_
    · intro n
      exact (surface_integrable ((smooth_Yhat i).mul
        (hK.mul (smooth_mem (expPoly_mem v n))))).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun p => ?_
      unfold F
      rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_mul, abs_of_pos (area_pos p)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hd _) (he _ _) (abs_nonneg _)
        hD) (area_pos _).le
    · refine Eventually.of_forall fun p => ?_
      exact (((expPoly_limit ht (chart true p)).const_mul _).const_mul _).mul_const _
  exact hl.div_const total

theorem source_order (hk : 2 ≤ k) (h : OrderBound k v C)
    (ht : TendstoUniformly (truncation v) v atTop) (hK : Smooth K) :
    ∃ B, OrderBound k (K * areaRatio v) B := by
  obtain ⟨M,hM,hm⟩ := algebra hk
  obtain ⟨D,hD⟩ := smooth_orders hK k
  refine ⟨M*D*(Real.exp 2 * Real.exp (2*M*C)), ?_⟩
  exact OrderBound.limit (fun n =>
    smooth_mul_poly hK hD (expPoly_mem v n) (expPoly_bound h hM hm n) hM hm)
    (expPoly_coeff hk h ht hK)

theorem gain {B : ℝ} (h : OrderBound k v C) (hB : OrderBound k (K * areaRatio v) B)
    (he : ∀ i, coefficient (K * areaRatio v) i = coefficient 1 i + eigen i * coefficient v i) :
    OrderBound (k+2) v (C + 4*B) := by
  intro s
  apply le_trans _ (add_le_add (h s) (mul_le_mul_of_nonneg_left (hB s) (by norm_num : (0:ℝ) ≤ 4)))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hz : i.1 = 0
  · have hw : weight i = 1 := by simp [weight,eigen,hz]
    rw [hw]
    simpa only [one_pow, one_mul] using
      le_add_of_nonneg_right (a := coefficient v i^2) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
        (sq_nonneg (coefficient (K * areaRatio v) i)))
  · have hc : coefficient 1 i = 0 := by
      exact coefficient_zero (one_mem 0) (Nat.pos_of_ne_zero hz)
    have hi : (1 : ℝ) ≤ i.1 := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hw : weight i ^ 2 ≤ 4 * eigen i ^ 2 := by
      have he₁ : 1 ≤ eigen i := by unfold eigen; nlinarith
      unfold weight
      nlinarith [sq_nonneg (eigen i - 1)]
    rw [he, hc, zero_add, mul_pow, pow_add]
    have h₀ := mul_nonneg (pow_nonneg (weight_pos i).le k) (sq_nonneg (coefficient v i))
    have h₁ := mul_le_mul_of_nonneg_right hw h₀
    linarith

end Sobolev

open Sobolev

theorem bootstrap {v K : Sphere → ℝ} {C : ℝ} (_hv : Continuous v)
    (hb : H2Bound (coefficient v) C)
    (he : ∀ i, coefficient (K * areaRatio v) i = coefficient 1 i + eigen i * coefficient v i)
    (ht : TendstoUniformly (fun n => truncation v n) v atTop) (hK : Smooth K) :
    ∀ k : ℕ, ∃ D : ℝ, ∀ s : Finset Mode, ∑ i ∈ s, weight i ^ k * (coefficient v i)^2 ≤ D := by
  intro k
  change ∃ D, OrderBound k v D
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k ≤ 2
    · exact ⟨C,OrderBound.lower (show OrderBound 2 v C from hb) hk⟩
    obtain ⟨B,hB⟩ := ih (k-1) (by omega)
    obtain ⟨D,hD⟩ := source_order (by omega) hB ht hK
    exact ⟨_, (gain hB hD he).lower (by omega)⟩

end ProofAtlas.Nirenberg.Harmonic
