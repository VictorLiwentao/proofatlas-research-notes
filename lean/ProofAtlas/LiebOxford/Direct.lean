module

public import ProofAtlas.LiebOxford.Radial
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Direct-energy bounds for arbitrary measurable densities
-/

@[expose] public section

namespace ProofAtlas.LiebOxford

open MeasureTheory
open scoped ENNReal

private theorem split_coulomb (x y : Point) (a : ℝ) :
    coulomb x y ≤ cutoff a (x-y) + (ENNReal.ofReal a)⁻¹ := by
  unfold cutoff
  split
  · simpa only [coulomb, edist_eq_enorm_sub, sub_zero] using
      self_le_add_right (a := coulomb x y) (b := (ENNReal.ofReal a)⁻¹)
  · rename_i h
    rw [zero_add, coulomb, edist_dist, dist_eq_norm]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (not_lt.mp h))

/-- Splitting at any positive scale gives the direct-energy estimate in §3. -/
theorem direct_scale_bound {a : ℝ} (ha : 0 < a) {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ) :
    directEnergy ρ ≤
      ((densityMoment ρ)^(3/2 : ℝ) * ENNReal.ofReal (Real.sqrt (4 * Real.pi * a)) +
       (∫⁻ x, ρ x)^2 * (ENNReal.ofReal a)⁻¹) / 2 := by
  have hcut := direct_kernel_bound hρ (measurable_cutoff a)
  rw [cutoff_square ha, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow] at hcut
  let m := ∫⁻ x, ρ x
  let k := (ENNReal.ofReal a)⁻¹
  apply ENNReal.div_le_div_right
  calc
    _ ≤ ∫⁻ x, ((∫⁻ y, ρ x * ρ y * cutoff a (x-y)) + ρ x * m * k) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [show ρ x * m * k = (∫⁻ y, ρ x * ρ y * k) from by
        rw [lintegral_mul_const _ (hρ.const_mul _), lintegral_const_mul _ hρ],
        ← lintegral_add_right _ ((hρ.const_mul _).mul_const _)]
      apply lintegral_mono
      intro y
      dsimp only
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (split_coulomb x y a) zero_le
    _ ≤ _ := by
      rw [lintegral_add_right _ ((hρ.mul_const _).mul_const _),
        lintegral_mul_const _ (hρ.mul_const _), lintegral_mul_const _ hρ, sq]
      exact add_le_add hcut le_rfl

private theorem optimize_scale {m I : ℝ} (hm : 0 < m) (hI : 0 < I) :
    (I^(3/2 : ℝ) * Real.sqrt (4 * Real.pi * (m^(4/3 : ℝ) / I)) +
      m^2 * (m^(4/3 : ℝ) / I)⁻¹) / 2 ≤ 3 * m^(2/3 : ℝ) * I := by
  have h1 : I^(3/2 : ℝ) = I * Real.sqrt I := by
    rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by ring, Real.rpow_add hI]
    norm_num
  have h2 : m^(4/3 : ℝ) = (m^(2/3 : ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hm.le]
    norm_num
  have h3 : m^2 = (m^(2/3 : ℝ))^3 := by
    rw [← Real.rpow_mul_natCast hm.le]
    norm_num
  have hs : Real.sqrt (4 * Real.pi) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  rw [h1, h3, h2, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_sq (by positivity)]
  have ht := Real.sqrt_pos_of_pos hI
  field_simp
  linarith

/-- Direct energy is finite and bounded by 3 m^(2/3) I. This holds without
any support constraint, even before subtracting pair energy. -/
theorem direct_mass_bound {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ)
    {m I : ℝ} (hm : 0 < m) (hI : 0 < I)
    (hmass : (∫⁻ x, ρ x) = ENNReal.ofReal m) (hmoment : densityMoment ρ = ENNReal.ofReal I) :
    directEnergy ρ ≤ ENNReal.ofReal (3 * m^(2/3 : ℝ) * I) := by
  have ha : 0 < m^(4/3 : ℝ) / I := by positivity
  refine (direct_scale_bound ha hρ).trans ?_
  rw [hmass, hmoment, ENNReal.ofReal_rpow_of_nonneg hI.le (by norm_num),
    ← ENNReal.ofReal_pow hm.le, ← ENNReal.ofReal_inv_of_pos ha,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have h := ENNReal.ofReal_le_ofReal (optimize_scale hm hI)
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat] at h
  exact h

/-- The fixed-particle bound applies to the original symmetric laws. -/
theorem Law.fixed_bound {N : ℕ} (L : Law N) (hN : 0 < N) :
    -(3 * (N : ℝ)^(2/3 : ℝ)) * (densityMoment L.ρ).toReal ≤ L.indirectEnergy := by
  have hm : (0 : ℝ) < N := by exact_mod_cast hN
  have h := direct_mass_bound L.measurable hm (L.moment_pos hN)
    (by rw [L.mass, ENNReal.ofReal_natCast]) (ENNReal.ofReal_toReal L.moment_finite).symm
  have he := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  unfold Law.indirectEnergy
  linarith [ENNReal.toReal_nonneg (a := pairEnergy L.P)]

end ProofAtlas.LiebOxford
