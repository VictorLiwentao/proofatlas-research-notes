module

public import ProofAtlas.LiebOxford.Balls

/-!
# The distribution of radii used in ball localization

The intensity of the mixtures below is expressed relative to Lebesgue
measure. All identities hold at the endpoints of the support as well.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ProofAtlas.LiebOxford

def weight (u : ℝ) : ℝ := 12*u^3*(1-u^2)

theorem weight_nonneg {u : ℝ} (h : u ∈ Ioc (0:ℝ) 1) : 0 ≤ weight u := by
  have hu := h.1
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hu.le h.2))

theorem weight_integral : (∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal (weight u)) = 1 := by
  have hc : Continuous weight := by unfold weight; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono (fun _ h => weight_nonneg h)),
      ← intervalIntegral.integral_of_le zero_le_one]
  have hw : weight = fun u => 12*(u^3-u^5) := by ext; unfold weight; ring
  rw [hw, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((show Continuous (fun x : ℝ => x^3) by fun_prop).intervalIntegrable _ _) ((show Continuous (fun x : ℝ => x^5) by fun_prop).intervalIntegrable _ _),
    integral_pow, integral_pow]
  norm_num

/-- Twice the self-energy correction per expected point. -/
theorem weight_self {r : ℝ} (hr : 0 < r) :
    (∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal (weight u) * ENNReal.ofReal (3/(2*(r*u)))) =
      ENNReal.ofReal (12/(5*r)) := by
  have he (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) : ENNReal.ofReal (weight u) *
      ENNReal.ofReal (3/(2*(r*u))) = ENNReal.ofReal (18/r * (u^2 - u^4)) := by
    have h := hu.1
    rw [← ENNReal.ofReal_mul (weight_nonneg hu)]
    congr 1
    unfold weight
    field_simp
    ring
  have hc : Continuous (fun u : ℝ => 18/r * (u^2-u^4)) := by fun_prop
  have hn : ∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ 18/r * (u^2-u^4) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_pow_of_le_one hu.1.le hu.2 (by decide)))
  rw [setLIntegral_congr_fun measurableSet_Ioc he, ← ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hn, ← intervalIntegral.integral_of_le
    zero_le_one, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _) ((show Continuous (fun x : ℝ => x^4) by fun_prop).intervalIntegrable _ _),
    integral_pow, integral_pow]
  congr 1
  norm_num
  ring

private theorem weighted_inverse_volume {r u : ℝ} (hr : 0 < r) (hu : u ∈ Ioc (0:ℝ) 1) :
    ENNReal.ofReal (weight u) * (volume (ball (0:Point) (r*u)))⁻¹ =
      ENNReal.ofReal (9/(Real.pi*r^3)*(1-u^2)) := by
  have h := hu.1
  have hp := Real.pi_pos
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (weight_nonneg hu)]
  congr 1
  unfold weight
  field_simp
  ring

/-- Mixing the uniform densities on B(0,ru) produces the density
6 H_r(‖x‖)/(πr³) of the difference of two independent uniform points. -/
theorem mixture_density {r : ℝ} (hr : 0 < r) (x : Point) :
    (∫⁻ u in Ioc (0:ℝ) 1, (if ‖x‖ < r*u then
      ENNReal.ofReal (weight u) * (volume (ball (0:Point) (r*u)))⁻¹ else 0)) =
      ENNReal.ofReal (6 / (Real.pi*r^3) * overlap r ‖x‖) := by
  let t := ‖x‖/r
  have ht : 0 ≤ t := by unfold t; positivity
  have he : ∀ u : ℝ, ‖x‖ < r*u ↔ t < u := by
    intro u
    rw [mul_comm r, ← div_lt_iff₀ hr]
  unfold overlap
  split
  · rename_i h
    have ht' : t ≤ 1 := (div_le_one hr).mpr h
    let f : ℝ → ℝ := fun u => 9/(Real.pi*r^3)*(1-u^2)
    have hf : Continuous f := by unfold f; fun_prop
    have hn : ∀ᵐ u ∂volume.restrict (Ioc t 1), 0 ≤ f u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (ht.trans hu.1.le) hu.2))
    have hs : Ioc t 1 ∩ Ioc (0:ℝ) 1 = Ioc t 1 := inter_eq_left.mpr
      (Ioc_subset_Ioc ht le_rfl)
    trans ∫⁻ u in Ioc (0:ℝ) 1, (Ioc t 1).indicator (fun u => ENNReal.ofReal (f u)) u
    · apply setLIntegral_congr_fun measurableSet_Ioc
      intro u hu
      simp only [weighted_inverse_volume hr hu, he]
      simp [indicator, hu.2, f]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hs,
      ← ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hn,
      ← intervalIntegral.integral_of_le ht']
    unfold f
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _), integral_pow, intervalIntegral.integral_const]
    congr 1
    simp only [smul_eq_mul, Nat.cast_ofNat]
    unfold t
    norm_num
    field_simp
    ring
  · rename_i h
    rw [mul_zero, ENNReal.ofReal_zero]
    apply setLIntegral_eq_zero measurableSet_Ioc
    intro u hu
    exact ite_eq_right (not_lt_of_ge ((mul_le_of_le_one_right hr.le hu.2).trans (le_of_not_ge h)))

end ProofAtlas.LiebOxford
