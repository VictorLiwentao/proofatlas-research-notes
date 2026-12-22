module

public import ProofAtlas.LiebOxford.Radial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals of the cross sections in Newton's ball potential formula
-/

@[expose] public section

noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Set

/-- Area integral of the Coulomb potential through a plane at coordinate t,
divided by 2π. The source has axial coordinate c. -/
def profile (a c t : ℝ) := Real.sqrt (a^2 + c^2 - 2*c*t) - |t-c|

theorem continuous_profile (a c : ℝ) : Continuous (profile a c) := by
  unfold profile
  fun_prop

theorem profile_nonneg {a c t : ℝ} (ht : t ∈ Icc (-a) a) : 0 ≤ profile a c t := by
  unfold profile
  rw [sub_nonneg, Real.le_sqrt (abs_nonneg _) (by nlinarith [ht.1, ht.2, sq_nonneg (t-c)]),
    sq_abs]
  nlinarith [ht.1, ht.2]

private theorem integrate_abs {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    (∫ t in (-a)..a, |t-c|) = if c ≤ a then a^2 + c^2 else 2*a*c := by
  have left {b : ℝ} (h₁ : -a ≤ b) (h₂ : b ≤ c) :
      (∫ t in (-a)..b, |t-c|) = c*b - b^2/2 - (c*(-a) - (-a)^2/2) := by
    rw [intervalIntegral.integral_congr (g := fun t => c-t) (by
      intro t ht
      rw [uIcc_of_le h₁] at ht
      dsimp only
      rw [abs_of_nonpos (sub_nonpos.mpr (ht.2.trans h₂))]
      ring)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => c*t - t^2/2) ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t _
    convert ((hasDerivAt_id' t).const_mul c).sub (((hasDerivAt_id' t).pow 2).div_const 2)
      using 1
    norm_num
  split
  next h =>
    have hr : (∫ t in c..a, |t-c|) = a^2/2 - c*a - (c^2/2 - c*c) := by
      rw [intervalIntegral.integral_congr (g := fun t => t-c) (by
        intro t ht
        rw [uIcc_of_le h] at ht
        exact abs_of_nonneg (sub_nonneg.mpr ht.1))]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t^2/2 - c*t) ?_
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t _
      convert (((hasDerivAt_id' t).pow 2).div_const 2).sub ((hasDerivAt_id' t).const_mul c)
        using 1
      norm_num
    have hi : Continuous (fun t => |t-c|) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (-a) c)
      (hi.intervalIntegrable c a), left (by linarith) le_rfl, hr]
    ring
  next h =>
    rw [left (by linarith) (by linarith)]
    ring

private theorem integrate_root {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∫ t in (-a)..a, Real.sqrt (a^2+c^2-2*c*t)) =
      ((a+c)^3 - |a-c|^3)/(3*c) := by
  let F := fun t => -(Real.sqrt (a^2+c^2-2*c*t))^3 / (3*c)
  have hd (t : ℝ) (ht : t ∈ Ioo (-a) a) :
      HasDerivAt F (Real.sqrt (a^2+c^2-2*c*t)) t := by
    have hp : 0 < a^2+c^2-2*c*t := by nlinarith [ht.2, sq_nonneg (a-c)]
    have hs := ((hasDerivAt_const t (a^2+c^2)).sub ((hasDerivAt_id' t).const_mul
      (2*c))).sqrt hp.ne'
    have hx := Real.sqrt_pos_of_pos hp
    convert ((hs.pow 3).neg.div_const (3*c)) using 1
    norm_num
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
    (show ContinuousOn F (Icc (-a) a) by unfold F; fun_prop) hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  rw [show a^2+c^2-2*c*a = (a-c)^2 by ring, Real.sqrt_sq_eq_abs,
    show a^2+c^2-2*c*(-a) = (a+c)^2 by ring, Real.sqrt_sq (by positivity)]
  ring

/-- The one-dimensional integral giving the two branches of Newton's formula. -/
theorem integrate_profile {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    (∫ t in (-a)..a, profile a c t) =
      if c ≤ a then a^2 - c^2/3 else 2*a^3/(3*c) := by
  unfold profile
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integrate_abs ha hc]
  rcases hc.eq_or_lt with rfl | hc
  · simp [ha.le, Real.sqrt_sq ha.le, intervalIntegral.integral_const]
    ring
  rw [integrate_root ha hc]
  split
  next h =>
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    field_simp
    ring
  next h =>
    rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]
    field_simp
    ring

/-- Radial integral on a planar disk. -/
theorem disk_integral {d R : ℝ} (hd : d ≠ 0) (hR : 0 ≤ R) :
    (∫ r in Ioo (0 : ℝ) R, r * (Real.sqrt (d^2+r^2))⁻¹) =
      Real.sqrt (d^2+R^2) - |d| := by
  have hd' : 0 < d^2 := sq_pos_of_ne_zero hd
  have hc : Continuous (fun r => r * (Real.sqrt (d^2+r^2))⁻¹) := by
    have hz (r : ℝ) : Real.sqrt (d^2+r^2) ≠ 0 := by positivity
    fun_prop
  have hder (r : ℝ) (_ : r ∈ uIcc (0 : ℝ) R) :
      HasDerivAt (fun t => Real.sqrt (d^2+t^2)) (r * (Real.sqrt (d^2+r^2))⁻¹) r := by
    have hp : 0 < d^2+r^2 := by positivity
    convert ((hasDerivAt_const r (d^2)).add ((hasDerivAt_id' r).pow 2)).sqrt hp.ne' using 1
    norm_num
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _)]
  simp [Real.sqrt_sq_eq_abs]

end ProofAtlas.LiebOxford
