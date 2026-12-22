module

public import ProofAtlas.LiebOxford.Young
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Three-dimensional Coulomb cutoff and softening errors

Both kernels have squared L² norm 4πa. Their values at zero are
infinite. The reduction to real integrals discards only that null set.
-/

@[expose] public section

noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The part of the Coulomb kernel inside a ball. -/
def cutoff (a : ℝ) (x : Point) : ℝ≥0∞ :=
  if ‖x‖ < a then coulomb x 0 else 0

/-- Difference between the Coulomb kernel and the softened kernel of §6. -/
def softening (a : ℝ) (x : Point) : ℝ≥0∞ :=
  coulomb x 0 - (edist x 0 + ENNReal.ofReal a)⁻¹

theorem measurable_cutoff (a : ℝ) : Measurable (cutoff a) := by
  unfold cutoff coulomb
  exact Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    (measurable_id.edist measurable_const).inv measurable_const

theorem measurable_softening (a : ℝ) : Measurable (softening a) := by
  unfold softening coulomb
  fun_prop

private theorem radial_square {a : ℝ} (ha : 0 < a) (k : Point → ℝ≥0∞) (f : ℝ → ℝ)
    (hk : ∀ x ≠ 0, k x ^ 2 = ENNReal.ofReal (f ‖x‖)) (hf : ∀ r, 0 ≤ f r)
    (hi : (∫ r in Ioi (0 : ℝ), r^2 * f r) = a) :
    (∫⁻ x, k x ^ 2) = ENNReal.ofReal (4 * Real.pi * a) := by
  have hv : (volume : Measure Point).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi * 4 / 3)]
  have he : (∫ x : Point, f ‖x‖) = 4 * Real.pi * a := by
    rw [integral_fun_norm_addHaar volume f, hv, finrank_euclideanSpace_fin]
    simp only [show 3 - 1 = (2 : ℕ) by decide, smul_eq_mul, nsmul_eq_mul, hi, Nat.cast_ofNat]
    ring
  have hfi : Integrable (fun x : Point => f ‖x‖) := by
    by_contra h
    rw [integral_undef h] at he
    exact (ne_of_gt (by positivity : 0 < 4 * Real.pi * a)) he.symm
  rw [← he, ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ => hf _)]
  exact lintegral_congr_ae ((volume : Measure Point).ae_ne 0 |>.mono hk)

theorem cutoff_square {a : ℝ} (ha : 0 < a) :
    (∫⁻ x, cutoff a x ^ 2) = ENNReal.ofReal (4 * Real.pi * a) := by
  refine radial_square ha _ (fun r => if r < a then (r⁻¹)^2 else 0) ?_ ?_ ?_
  · intro x hx
    have hp := norm_pos_iff.mpr hx
    simp only [cutoff, coulomb, edist_dist, dist_zero_right]
    split
    · rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hp]
    · simp
  · intro r
    split <;> positivity
  · calc
      _ = ∫ r in Ioi (0 : ℝ), (Iio a).indicator (fun _ => (1 : ℝ)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hr' : 0 < r := hr
        by_cases h : r < a
        · simp [h, indicator, hr'.ne']
        · simp [h, indicator]
      _ = a := by
        rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          inter_comm, Ioi_inter_Iio, setIntegral_const]
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal ha.le]

private theorem radial_softening {a : ℝ} (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ), r^2 * (r⁻¹ - (r+a)⁻¹)^2) = a := by
  let F := fun r : ℝ => -(a^2) / (r+a)
  have hd (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) : HasDerivAt F (a^2/(r+a)^2) r := by
    have hr' : 0 ≤ r := hr
    have h := (hasDerivAt_const r (-(a^2))).div ((hasDerivAt_id' r).add_const a)
      (by dsimp; positivity)
    simpa [F, Pi.div_def] using h
  have ht : Tendsto F atTop (𝓝 0) := by
    have hs : Tendsto (fun r : ℝ => r + a) atTop atTop :=
      tendsto_atTop_mono (fun r => le_add_of_nonneg_right ha.le) tendsto_id
    simpa [F, div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hs).const_mul (-(a^2))
  calc
    _ = ∫ r in Ioi (0 : ℝ), a^2 / (r+a)^2 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr' : 0 < r := hr
      field_simp
      ring
    _ = _ := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (by intros; positivity) ht]
      unfold F
      field_simp
      ring

theorem softening_square {a : ℝ} (ha : 0 < a) :
    (∫⁻ x, softening a x ^ 2) = ENNReal.ofReal (4 * Real.pi * a) := by
  refine radial_square ha _ (fun r => (r⁻¹ - (r+a)⁻¹)^2) ?_
    (fun r => sq_nonneg _) (radial_softening ha)
  intro x hx
  have hp := norm_pos_iff.mpr hx
  have h : 0 ≤ ‖x‖⁻¹ - (‖x‖+a)⁻¹ :=
    sub_nonneg.mpr (by simpa only [one_div] using
      one_div_le_one_div_of_le hp (le_add_of_nonneg_right ha.le))
  rw [ENNReal.ofReal_pow h, ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_add hp.le ha.le, softening, coulomb, edist_dist, dist_zero_right]

theorem softening_bound {a : ℝ} (ha : 0 < a) {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ) :
    (∫⁻ x, ∫⁻ y, ρ x * ρ y * softening a (x-y)) ≤
      (densityMoment ρ)^(3/2 : ℝ) * ENNReal.ofReal (Real.sqrt (4 * Real.pi * a)) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← softening_square ha]
  exact direct_kernel_bound hρ (measurable_softening a)

end ProofAtlas.LiebOxford
