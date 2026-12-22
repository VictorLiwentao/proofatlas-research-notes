module

public import ProofAtlas.LiebOxford.Mixture
public import ProofAtlas.LiebOxford.Newton

/-!
# Ball mixtures as differences of independent displacements

All integrands are nonnegative and extended-valued. The test function can
in particular be a translate of the singular Coulomb kernel.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ProofAtlas.LiebOxford

private theorem translate_ball_integral (r : ℝ) (y : Point) (f : Point → ℝ≥0∞) :
    (∫⁻ z in ball (0 : Point) r, f (y-z)) =
      ∫⁻ x, (ball x r).indicator (fun _ : Point => f x) y := by
  rw [← lintegral_indicator measurableSet_ball,
    ← lintegral_sub_left_eq_self ((ball (0:Point) r).indicator (fun z => f (y-z))) y]
  apply lintegral_congr
  intro x
  simp [indicator, mem_ball, dist_eq_norm]

private theorem difference_raw (r : ℝ) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in ball (0 : Point) r, ∫⁻ z in ball (0 : Point) r, f (y-z)) =
      ∫⁻ x, f x * volume (ball (0:Point) r ∩ ball x r) := by
  simp_rw [translate_ball_integral]
  have hm : Measurable (Function.uncurry (fun y x : Point =>
      (ball x r).indicator (fun _ : Point => f x) y)) := by
    change Measurable (fun p : Point × Point => (ball p.2 r).indicator (fun _ => f p.2) p.1)
    simp only [indicator, mem_ball]
    exact Measurable.ite (measurableSet_lt (measurable_fst.dist measurable_snd)
      measurable_const) (hf.comp measurable_snd) measurable_const
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro x
  rw [lintegral_indicator_const measurableSet_ball, Measure.restrict_apply measurableSet_ball,
    inter_comm]

theorem uniform_difference {r : ℝ} (hr : 0 < r) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, ∫⁻ z, f (y-z) ∂uniformBall (r/2) ∂uniformBall (r/2)) =
      ∫⁻ x, f x * ENNReal.ofReal (6 / (Real.pi*r^3) * overlap r ‖x‖) := by
  let v := volume (ball (0:Point) (r/2))
  have hv : v ≠ 0 := (measure_ball_pos _ _ (by positivity : 0 < r/2)).ne'
  have hf' : v ≠ ∞ := measure_ball_ne_top
  have hv' : v⁻¹ = ENNReal.ofReal (6 / (Real.pi*r^3)) := by
    unfold v
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    field_simp
    ring
  simp only [uniformBall, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hv), difference_raw _ hf,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hv),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hv)]
  apply lintegral_congr
  intro x
  rw [volume_lens 0 x hr, dist_zero_left, ENNReal.ofReal_mul (by positivity), ← hv']
  change v⁻¹ * (v⁻¹ * (f x * (v * _))) = _
  rw [← mul_assoc (f x), mul_left_comm _ (f x * v), ← mul_assoc, mul_comm (f x) v,
    ← mul_assoc v⁻¹ v, ENNReal.inv_mul_cancel hv hf', one_mul]

private theorem weighted_test (r u : ℝ) (f : Point → ℝ≥0∞) :
    ENNReal.ofReal (weight u) * (∫⁻ x, f x ∂uniformBall (r*u)) =
      ∫⁻ x, f x * (if ‖x‖ < r*u then ENNReal.ofReal (weight u) *
        (volume (ball (0:Point) (r*u)))⁻¹ else 0) := by
  by_cases h : 0 < r*u
  · rw [uniformBall, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, mul_comm,
        ← lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.inv_ne_top.mpr (measure_ball_pos _ _ h).ne')),
        ← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro x
    by_cases hx : ‖x‖ < r*u <;> simp [indicator, hx]
  have hz : ∀ x : Point, ¬ ‖x‖ < r*u := fun x => not_lt.mpr
    ((not_lt.mp h).trans (norm_nonneg x))
  simp [uniformBall, ball_eq_empty.mpr (not_lt.mp h), hz]

theorem mixture_difference {r : ℝ} (hr : 0 < r) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal (weight u) * ∫⁻ x, f x ∂uniformBall (r*u)) =
      ∫⁻ y, ∫⁻ z, f (y-z) ∂uniformBall (r/2) ∂uniformBall (r/2) := by
  rw [uniform_difference hr hf]
  simp_rw [weighted_test, ← mixture_density hr]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => lintegral_const_mul _ ?_
    simp_rw [EuclideanSpace.volume_ball_fin_three]
    apply Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
    · unfold weight
      fun_prop
    exact measurable_const
  · simp only [EuclideanSpace.volume_ball_fin_three]
    apply Measurable.aemeasurable
    apply Measurable.mul (hf.comp measurable_snd)
    apply Measurable.ite (measurableSet_lt measurable_snd.norm (measurable_const.mul measurable_fst))
    · unfold weight
      fun_prop
    exact measurable_const

/-- Potential obtained by displacing both points independently. -/
def smeared (r : ℝ) (x : Point) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ z, coulomb (y-z) x ∂uniformBall (r/2) ∂uniformBall (r/2)

theorem smeared_zero {r : ℝ} (hr : 0 < r) :
    smeared r 0 = ENNReal.ofReal (12/(5*r)) := by
  unfold smeared
  rw [← mixture_difference hr (f := fun z => coulomb z 0)
    (measurable_id.edist measurable_const).inv, ← weight_self hr]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have h : 0 < r*u := mul_pos hr hu.1
  simp [newton h, h.le]

theorem newton_overlap {a : ℝ} (ha : 0 < a) (x : Point) :
    coulomb 0 x = ENNReal.ofReal (overlap a ‖x‖) * coulomb 0 x +
      ∫⁻ z, coulomb z x ∂uniformBall a := by
  rw [newton ha, overlap]
  by_cases hz : x = 0
  · simp [hz,ha.le]
  have hd := norm_pos_iff.mpr hz
  rw [coulomb, edist_dist, dist_zero_left, ← ENNReal.ofReal_inv_of_pos hd]
  split
  · rename_i h
    have h₁ : 0 ≤ 1 - 3*‖x‖/(2*a) + ‖x‖^3/(2*a^3) := by
      have he : 1 - 3*‖x‖/(2*a) + ‖x‖^3/(2*a^3) =
          (a - ‖x‖)^2 * (2*a + ‖x‖)/(2*a^3) := by field_simp; ring
      rw [he]
      positivity
    have h₂ : 0 ≤ 3/(2*a) - ‖x‖^2/(2*a^3) := by
      field_simp
      nlinarith [pow_le_pow_left₀ hd.le h 2]
    rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_add (mul_nonneg h₁ (by positivity)) h₂]
    congr 1
    field_simp
    ring
  · simp [one_div]

/-- Identity (3.2), in additive form so it also covers the singular diagonal. -/
theorem split_coulomb {r : ℝ} (hr : 0 < r) (x : Point) :
    coulomb 0 x = (∫⁻ u in Ioc (0:ℝ) 1,
        ENNReal.ofReal (weight u) * ENNReal.ofReal (overlap (r*u) ‖x‖) * coulomb 0 x) +
      smeared r x := by
  have hm : Measurable (fun u => ENNReal.ofReal (weight u) *
      ENNReal.ofReal (overlap (r*u) ‖x‖) * coulomb 0 x) := by
    unfold weight overlap
    apply Measurable.mul _ measurable_const
    refine (show Measurable (fun u : ℝ => ENNReal.ofReal (12*u^3*(1-u^2))) by fun_prop).mul ?_
    apply Measurable.ennreal_ofReal
    exact Measurable.ite (measurableSet_le measurable_const (measurable_const.mul measurable_id))
      (by fun_prop) measurable_const
  rw [smeared, ← mixture_difference hr (f := fun z => coulomb z x)
    (measurable_id.edist measurable_const).inv, ← lintegral_add_left hm]
  calc
    _ = ∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal (weight u) * coulomb 0 x := by
      rw [lintegral_mul_const _ (by unfold weight; fun_prop), weight_integral, one_mul]
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro u hu
      simp only [mul_assoc, ← mul_add, ← newton_overlap (mul_pos hr hu.1)]

end ProofAtlas.LiebOxford
