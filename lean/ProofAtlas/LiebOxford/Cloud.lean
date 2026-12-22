module

public import ProofAtlas.LiebOxford.Symmetric
public import ProofAtlas.LiebOxford.Displacement
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A dilute cloud for the padding construction

Each cloud point has uniformly bounded expected interaction with *any*
independent point, including another draw from the same cloud.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Set Metric
open scoped ENNReal

def cloudDensity (z : Point) (T : ℝ) : Point → ℝ≥0∞ :=
  (ball z T).indicator (fun _ => (volume (ball z T))⁻¹)

def cloudLaw (z : Point) (T : ℝ) := volume.withDensity (cloudDensity z T)

theorem measurable_cloudDensity (z : Point) (T : ℝ) : Measurable (cloudDensity z T) :=
  measurable_const.indicator measurableSet_ball

variable (z : Point) {T : ℝ}

theorem cloud_prob (hT : 0 < T) : IsProbabilityMeasure (cloudLaw z T) := by
  constructor
  rw [cloudLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    cloudDensity, lintegral_indicator measurableSet_ball, setLIntegral_const]
  exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ hT).ne' measure_ball_ne_top

theorem cloud_expectation (T : ℝ) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂cloudLaw z T) = ∫⁻ u, f (z+u) ∂uniformBall T := by
  have he : volume (ball z T) = volume (ball (0 : Point) T) := by
    rw [EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_ball_fin_three]
  rw [cloudLaw, lintegral_withDensity_eq_lintegral_mul _ (measurable_cloudDensity z T) hf,
    ← lintegral_add_left_eq_self (cloudDensity z T * f) z,
    uniformBall, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator measurableSet_ball, ← lintegral_const_mul _ (show Measurable
      ((ball (0 : Point) T).indicator (fun u => f (z+u))) by apply Measurable.indicator _ measurableSet_ball; fun_prop)]
  apply lintegral_congr
  intro u
  have hb : z + u ∈ ball z T ↔ u ∈ ball 0 T := by simp [mem_ball, dist_eq_norm]
  by_cases h : u ∈ ball (0 : Point) T <;>
    simp [cloudDensity, hb, h, he]

theorem cloud_interaction (hT : 0 < T) (P : Measure Point) [IsProbabilityMeasure P] :
    mutualEnergy P (cloudLaw z T) ≤ ENNReal.ofReal (2/T) := by
  have he : (∫⁻ _x, ENNReal.ofReal (2/T) ∂P) = ENNReal.ofReal (2/T) := by simp
  refine le_trans ?_ he.le
  apply lintegral_mono
  intro x
  have hf : Measurable (fun y => coulomb x y) := (measurable_const.edist measurable_id).inv
  dsimp only
  rw [cloud_expectation z T hf]
  refine le_trans ?_ ((displaced_one hT z x).trans ((min_le_right _ _).trans
    (ENNReal.ofReal_le_ofReal (by field_simp; norm_num : 3 / (2*T) ≤ 2 / T))))
  exact le_of_eq (lintegral_congr fun u => congrArg (·⁻¹) (edist_comm x (z+u)))

private theorem cloud_moment_arithmetic {K T : ℝ} (hK : 1 ≤ K) (hT : 0 < T) :
    let V := T^3 * (Real.pi*4/3)
    (K / V)^(4/3 : ℝ) * V ≤ K^2 / T := by
  intro V
  have hv : T^3 ≤ V := by
    unfold V
    exact le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])
  have hv' : 0 < V := lt_of_lt_of_le (by positivity) hv
  have hk : K^(4/3 : ℝ) ≤ K^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (4/3 : ℝ) ≤ 2)
  have hr : T ≤ V^(1/3 : ℝ) := by
    have he := Real.rpow_le_rpow (by positivity) hv (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast_mul hT.le] at he
    norm_num at he
    exact he
  calc
    _ = K^(4/3 : ℝ) / V^(1/3 : ℝ) := by
      rw [Real.div_rpow (by linarith) hv'.le,
        show V^(4/3 : ℝ) = V^(1/3 : ℝ) * V by
          rw [← Real.rpow_add_one hv'.ne', show (1/3 : ℝ)+1 = 4/3 by norm_num]]
      field_simp
    _ ≤ _ := div_le_div₀ (sq_nonneg _) hk hT hr

/-- Padding moment for any expected missing count up to K. -/
theorem cloud_moment {K : ℝ} (hK : 1 ≤ K) (hT : 0 < T)
    {m : ℝ≥0∞} (hm : m ≤ ENNReal.ofReal K) :
    densityMoment (fun x => m * cloudDensity z T x) ≤ ENNReal.ofReal (K^2/T) := by
  let V := T^3 * (Real.pi*4/3)
  have hv : 0 < V := by unfold V; positivity
  have he : volume (ball z T) = ENNReal.ofReal V := by
    unfold V
    rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hT.le]
  have hconst (x : Point) :
      (m * cloudDensity z T x) ^ (4/3 : ℝ) = (ball z T).indicator
        (fun _ => (m * (volume (ball z T))⁻¹) ^ (4/3 : ℝ)) x := by
    by_cases h : x ∈ ball z T <;>
      simp [cloudDensity, h, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  unfold densityMoment
  simp_rw [hconst]
  rw [lintegral_indicator measurableSet_ball, setLIntegral_const, he]
  refine (mul_le_mul_of_nonneg_right
    (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_right hm zero_le) (by norm_num)) zero_le).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos hv, ← ENNReal.ofReal_mul (by linarith),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]
  exact ENNReal.ofReal_le_ofReal (cloud_moment_arithmetic hK hT)

end ProofAtlas.LiebOxford
