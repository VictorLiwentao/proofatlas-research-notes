module

public import ProofAtlas.LiebOxford.Slices
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Intersection of equal balls in three dimensions

The two-dimensional slices are disks with explicitly truncated squared
radii. The two caps meet in a single plane which is assigned to the first cap.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ProofAtlas.LiebOxford

/-- Fraction of a ball of diameter a covered by its translate through distance d. -/
def overlap (a d : ℝ) : ℝ :=
  if d ≤ a then 1 - 3*d/(2*a) + d^3/(2*a^3) else 0

private theorem disk_measure (b : ℝ) :
    volume {y : Plane | ‖y‖^2 < b} = ENNReal.ofReal b * ENNReal.ofReal Real.pi := by
  have he : {y : Plane | ‖y‖^2 < b} = ball 0 (Real.sqrt b) := by
    ext y
    simp only [mem_ofPred_eq, mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
  rw [he, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  rcases le_total 0 b with hb | hb
  · rw [Real.sq_sqrt hb]
  · rw [Real.sqrt_eq_zero_of_nonpos hb, ENNReal.ofReal_of_nonpos hb]
    simp

private theorem lens_slice (x : Point) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    volume (Prod.mk t ⁻¹' (slice x ⁻¹' (ball 0 r ∩ ball x r))) =
      ENNReal.ofReal (min (r^2 - t^2) (r^2 - (t - ‖x‖)^2)) * ENNReal.ofReal Real.pi := by
  rw [← disk_measure]
  congr 1
  ext y
  simp only [mem_preimage, mem_inter_iff, mem_ball, dist_zero_right, mem_ofPred_eq,
    ← sq_lt_sq₀ (norm_nonneg _) hr, ← sq_lt_sq₀ dist_nonneg hr, slice_norm_sq,
    slice_dist_sq, lt_min_iff]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

private def capSection (r d t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r^2 - (t-d)^2)

private theorem split_caps {r d : ℝ} (hd : 0 ≤ d) (hle : d ≤ 2*r) (t : ℝ) :
    ENNReal.ofReal (min (r^2 - t^2) (r^2 - (t - d)^2)) =
      (Ioc (d-r) (d/2)).indicator (capSection r d) t +
      (Ioc (d/2) r).indicator (capSection r 0) t := by
  rcases le_or_gt t (d/2) with h | h
  · rw [indicator_of_notMem (show t ∉ Ioc (d/2) r from fun hh => h.not_gt hh.1), add_zero,
        min_eq_right (by nlinarith)]
    by_cases ht : d-r < t
    · rw [indicator_of_mem (show t ∈ Ioc (d-r) (d/2) from ⟨ht,h⟩)]
      rfl
    rw [indicator_of_notMem (show t ∉ Ioc (d-r) (d/2) from fun hh => ht hh.1)]
    exact ENNReal.ofReal_of_nonpos (by nlinarith)
  rw [indicator_of_notMem (show t ∉ Ioc (d-r) (d/2) from fun hh => h.not_ge hh.2),
    zero_add, min_eq_left (by nlinarith)]
  rcases le_or_gt t r with ht | ht
  · rw [indicator_of_mem (show t ∈ Ioc (d/2) r from ⟨h,ht⟩), capSection, sub_zero]
  rw [indicator_of_notMem (show t ∉ Ioc (d/2) r from fun hh => ht.not_ge hh.2)]
  exact ENNReal.ofReal_of_nonpos (by nlinarith)

private theorem cap_integral (r d a b : ℝ) (hle : a ≤ b)
    (ha : d-r ≤ a) (hb : b ≤ d+r) :
    (∫⁻ t in Ioc a b, capSection r d t) =
      ENNReal.ofReal ((b-a)*r^2 - ((b-d)^3 - (a-d)^3)/3) := by
  have hc : Continuous (fun t : ℝ => r^2 - (t-d)^2) := by fun_prop
  have hn : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ r^2 - (t-d)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    nlinarith [ht.1, ht.2]
  unfold capSection
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hn,
    ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun t : ℝ => (t-d)^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_sub_right (fun t => t^2), integral_pow]
  norm_num

private theorem caps_sum {d r : ℝ} (hd : 0 ≤ d) (h : d ≤ 2*r) :
    (∫⁻ t, ENNReal.ofReal (min (r^2-t^2) (r^2-(t-d)^2))) =
      ENNReal.ofReal ((2*r-d)^2*(4*r+d)/12) := by
  simp_rw [split_caps hd h]
  have hc : Measurable (capSection r d) := by unfold capSection; fun_prop
  rw [lintegral_add_left (hc.indicator measurableSet_Ioc),
    lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc,
    cap_integral _ _ _ _ (by linarith) le_rfl (by linarith),
    cap_integral _ _ _ _ (by linarith) (by linarith) (by linarith)]
  have hpos : 0 ≤ (2*r-d)^2*(4*r+d)/24 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  rw [← ENNReal.ofReal_add (by linarith only [hpos]) (by linarith only [hpos])]
  congr 1
  ring

/-- The exact lens volume, including the cases of coinciding, disjoint or
externally tangent balls. -/
theorem volume_lens_zero (x : Point) {r : ℝ} (hr : 0 < r) :
    volume (ball (0 : Point) r ∩ ball x r) =
      volume (ball (0 : Point) r) * ENNReal.ofReal (overlap (2*r) ‖x‖) := by
  unfold overlap
  split
  · rename_i h
    have hm : MeasurableSet (ball (0 : Point) r ∩ ball x r) :=
      measurableSet_ball.inter measurableSet_ball
    rw [← (slice_preserving x).measure_preimage hm.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply (hm.preimage (slice_preserving x).measurable)]
    simp_rw [lens_slice x hr.le]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, caps_sum (norm_nonneg x) h,
      EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  · rename_i h
    have hem : ball (0 : Point) r ∩ ball x r = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro y ⟨hy, hx⟩
      rw [mem_ball, dist_zero_right] at hy
      rw [mem_ball, dist_comm] at hx
      have hxy := dist_triangle x y 0
      rw [dist_zero_right, dist_zero_right] at hxy
      exact h (by linarith)
    simp [hem]

/-- Averaging over translations of a ball of diameter a multiplies
each off-diagonal pair by the overlap factor from Lemma 3.1. -/
theorem volume_lens (x y : Point) {a : ℝ} (ha : 0 < a) :
    volume (ball x (a/2) ∩ ball y (a/2)) =
      volume (ball (0 : Point) (a/2)) * ENNReal.ofReal (overlap a (dist x y)) := by
  have he : (fun z => z - x) ⁻¹' (ball 0 (a/2) ∩ ball (y-x) (a/2)) =
      ball x (a/2) ∩ ball y (a/2) := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, sub_zero,
      sub_sub_sub_cancel_right]
  rw [← he, (measurePreserving_sub_right volume x).measure_preimage
    (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet,
    volume_lens_zero _ (by positivity), mul_div_cancel₀ _ two_ne_zero,
    dist_comm x y, dist_eq_norm]

end ProofAtlas.LiebOxford
