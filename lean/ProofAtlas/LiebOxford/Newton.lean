module

public import ProofAtlas.LiebOxford.Profile
public import ProofAtlas.LiebOxford.Slices

/-!
# Newton's potential of a uniform ball

Apply Tonelli to the extended nonnegative Coulomb kernel in coordinates
whose axial line contains the source. The single plane through the source
can be discarded before passing to real integrals.
-/

@[expose] public section

noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Set Metric
open scoped ENNReal

private theorem disk_potential {R d : ℝ} (hR : 0 < R) (hd : d ≠ 0) :
    (∫⁻ y : Plane, ENNReal.ofReal
      ((Iio R).indicator (fun r => (Real.sqrt (d^2+r^2))⁻¹) ‖y‖)) =
    ENNReal.ofReal (2 * Real.pi * (Real.sqrt (d^2+R^2) - |d|)) := by
  let f := (Iio R).indicator (fun r => (Real.sqrt (d^2+r^2))⁻¹)
  have hv : (volume : Measure Plane).real (ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  have hi : (∫ r in Ioi (0 : ℝ), r * f r) = Real.sqrt (d^2+R^2) - |d| := by
    have he (r : ℝ) : r * f r = (Iio R).indicator
        (fun u => u * (Real.sqrt (d^2+u^2))⁻¹) r := by
      by_cases h : r < R <;> simp [f, indicator, h]
    simp_rw [he]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    exact disk_integral hd hR.le
  have he : (∫ y : Plane, f ‖y‖) = 2 * Real.pi * (Real.sqrt (d^2+R^2) - |d|) := by
    rw [integral_fun_norm_addHaar volume f, hv, finrank_euclideanSpace_fin]
    simp only [show 2 - 1 = (1 : ℕ) by decide, smul_eq_mul, nsmul_eq_mul,
      pow_one, hi, Nat.cast_ofNat]
    ring
  have hfi : Integrable (fun y : Plane => f ‖y‖) := by
    by_contra h
    have hpos : 0 < Real.sqrt (d^2+R^2) - |d| := by
      rw [sub_pos, Real.lt_sqrt (abs_nonneg _), sq_abs]
      nlinarith
    rw [integral_undef h] at he
    exact (ne_of_gt (by positivity : 0 < 2 * Real.pi * (Real.sqrt (d^2+R^2) - |d|))) he.symm
  rw [← he, ofReal_integral_eq_lintegral_ofReal hfi]
  refine ae_of_all _ (fun y => ?_)
  change 0 ≤ f ‖y‖
  unfold f indicator
  split <;> positivity

private theorem sliced_potential {a : ℝ} (ha : 0 < a) (x : Point) {t : ℝ} (ht : t ≠ ‖x‖) :
    (∫⁻ y : Plane, (ball (0 : Point) a).indicator (fun z => coulomb z x) (slice x (t,y))) =
      (Ioo (-a) a).indicator (fun r => ENNReal.ofReal (2 * Real.pi * profile a ‖x‖ r)) t := by
  let R := Real.sqrt (a^2-t^2)
  let d := t - ‖x‖
  have hd : d ≠ 0 := sub_ne_zero.mpr ht
  have hm (y : Plane) : slice x (t,y) ∈ ball (0 : Point) a ↔ ‖y‖ < R := by
    rw [mem_ball, dist_zero_right, show R = _ from rfl, Real.lt_sqrt (norm_nonneg _)]
    constructor
    · intro h
      nlinarith [slice_norm_sq x t y, norm_nonneg (slice x (t,y))]
    · intro h
      nlinarith [slice_norm_sq x t y]
  by_cases h : t ∈ Ioo (-a) a
  · have h₁ : 0 < a^2-t^2 := by nlinarith [h.1, h.2]
    have hR : 0 < R := Real.sqrt_pos_of_pos h₁
    have h₂ : profile a ‖x‖ t = Real.sqrt (d^2+R^2) - |d| := by
      unfold profile d R
      rw [Real.sq_sqrt h₁.le]
      ring_nf
    rw [indicator_of_mem h, h₂, ← disk_potential hR hd]
    apply lintegral_congr
    intro y
    by_cases hy : ‖y‖ < R
    · have hv : dist (slice x (t,y)) x = Real.sqrt (d^2+‖y‖^2) := by
        rw [show d^2+‖y‖^2 = _ from (slice_dist_sq x t y).symm, Real.sqrt_sq dist_nonneg]
      have hp : 0 < d^2 := sq_pos_of_ne_zero hd
      rw [indicator_of_mem ((hm y).mpr hy), indicator_of_mem (mem_Iio.mpr hy),
        coulomb, edist_dist, hv, ENNReal.ofReal_inv_of_pos (by positivity)]
    · rw [indicator_of_notMem (mt (hm y).mp hy), indicator_of_notMem (mt mem_Iio.mp hy),
        ENNReal.ofReal_zero]
  · rw [indicator_of_notMem h]
    have hn (y : Plane) : slice x (t,y) ∉ ball (0 : Point) a := by
      intro hy
      have hy' := (hm y).mp hy
      have hl := (Real.lt_sqrt (norm_nonneg _)).mp hy'
      apply h
      constructor <;> nlinarith [sq_nonneg ‖y‖]
    simp [hn]

/-- Unnormalized Newton potential in three dimensions, including the center
and the boundary. -/
theorem newton_integral {a : ℝ} (ha : 0 < a) (x : Point) :
    (∫⁻ z in ball (0 : Point) a, coulomb z x) =
      ENNReal.ofReal (2 * Real.pi *
        (if ‖x‖ ≤ a then a^2 - ‖x‖^2/3 else 2*a^3/(3*‖x‖))) := by
  let f := (ball (0 : Point) a).indicator (fun z => coulomb z x)
  have hf : Measurable f := ((measurable_id.edist measurable_const).inv).indicator
    measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball, ← (slice_preserving x).lintegral_comp hf]
  change (∫⁻ w, f (slice x w) ∂((volume : Measure ℝ).prod (volume : Measure Plane))) = _
  rw [lintegral_prod (fun w => f (slice x w)) (hf.comp (slice_preserving x).measurable).aemeasurable]
  refine (lintegral_congr_ae ((volume : Measure ℝ).ae_ne ‖x‖ |>.mono
    fun t ht => sliced_potential ha x ht)).trans ?_
  rw [lintegral_indicator measurableSet_Ioo, ← integrate_profile ha (norm_nonneg x),
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact ((continuous_const.mul (continuous_profile a ‖x‖)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (by positivity) (profile_nonneg (Ioo_subset_Icc_self ht))

/-- Uniform probability on the open ball centered at zero, for positive radius. -/
def uniformBall (a : ℝ) : Measure Point :=
  (volume (ball (0 : Point) a))⁻¹ • volume.restrict (ball 0 a)

theorem uniformBall_prob {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (uniformBall a) := by
  constructor
  rw [uniformBall, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ ha).ne' measure_ball_ne_top

theorem uniformBall_support (a : ℝ) : ∀ᵐ y ∂uniformBall a, ‖y‖ < a := by
  rw [ae_iff, uniformBall, Measure.smul_apply, smul_eq_mul]
  apply mul_eq_zero_of_right
  rw [← ae_iff]
  simpa only [mem_ball, dist_zero_right] using
    (ae_restrict_mem (μ := (volume : Measure Point)) (measurableSet_ball (x := 0) (ε := a)))

/-- Newton's ball potential in the normalization of §3. -/
theorem newton {a : ℝ} (ha : 0 < a) (x : Point) :
    (∫⁻ z, coulomb z x ∂uniformBall a) =
      ENNReal.ofReal (if ‖x‖ ≤ a then 3 / (2*a) - ‖x‖^2 / (2*a^3) else 1 / ‖x‖) := by
  rw [uniformBall, lintegral_smul_measure, smul_eq_mul, newton_integral ha,
    EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow ha.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  split
  · field_simp
    ring
  · rename_i h
    have hx : 0 < ‖x‖ := ha.trans (not_le.mp h)
    field_simp
    norm_num

end ProofAtlas.LiebOxford
