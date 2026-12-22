module

public import ProofAtlas.LiebOxford.Direct
public import ProofAtlas.LiebOxford.EnergyLoss

/-!
# The starting estimate for localization at unit mass
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory
open scoped ENNReal

theorem densityMoment_indicator {ρ : Point → ℝ≥0∞} {A : Set Point} (hA : MeasurableSet A) :
    densityMoment (A.indicator ρ) = ∫⁻ x in A, ρ x ^ (4/3 : ℝ) := by
  rw [densityMoment, ← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A <;> simp [hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4/3)]

theorem directEnergy_indicator {ρ : Point → ℝ≥0∞} {A : Set Point} (hA : MeasurableSet A) :
    directEnergy (A.indicator ρ) = Grid.localDirect ρ A := by
  unfold directEnergy Grid.localDirect
  rw [← lintegral_indicator hA]
  congr 1
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← lintegral_indicator hA]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ A <;> simp [hy]
  · simp [hx]

theorem zero_moment_direct {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ)
    (hz : densityMoment ρ = 0) : directEnergy ρ = 0 := by
  have he := (lintegral_eq_zero_iff (hρ.pow_const (4/3 : ℝ))).mp hz
  unfold directEnergy
  rw [ENNReal.div_eq_zero_iff]
  left
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero_fun
  filter_upwards [he] with x hx
  have h := (ENNReal.rpow_eq_zero_iff_of_pos (by norm_num : (0:ℝ) < 4/3)).mp hx
  simp [h]

theorem local_moment_finite {N : ℕ} (L : Law N) (A : Set Point) :
    (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)) ≠ ∞ :=
  (lintegral_mono_set (Set.subset_univ A) |>.trans_lt (by
    rw [Measure.restrict_univ]
    exact lt_top_iff_ne_top.mpr L.moment_finite)).ne

theorem local_zero_bound {N : ℕ} (L : Law N) {A : Set Point} (hA : MeasurableSet A)
    (hz : (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)) = 0) : Grid.localF L A ≤ 0 := by
  rw [Grid.localF, ← directEnergy_indicator hA,
    zero_moment_direct (L.measurable.indicator hA) ((densityMoment_indicator hA).trans hz)]
  simp

/-- The direct term alone suffices for any measurable restriction with mass ≤ 1. -/
theorem crude_local (N : ℕ) (L : Law N) (A : Set Point) (hA : MeasurableSet A)
    (_ : Bornology.IsBounded A) (hm : (volume.withDensity L.ρ) A ≤ ENNReal.ofReal 1) :
    Grid.localF L A ≤ 3 * (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)).toReal := by
  by_cases hz : (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)) = 0
  · exact (local_zero_bound L hA hz).trans (by positivity)
  let ρ := A.indicator L.ρ
  have hρ : Measurable ρ := L.measurable.indicator hA
  have hI : 0 < (densityMoment ρ).toReal := by
    rw [show ρ = _ from rfl, densityMoment_indicator hA]
    exact ENNReal.toReal_pos hz (local_moment_finite L A)
  have hme : (∫⁻ x, ρ x) = (volume.withDensity L.ρ) A := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  have hmf : (∫⁻ x, ρ x) ≠ ∞ := (hme.trans_le hm |>.trans_lt ENNReal.ofReal_lt_top).ne
  have hmp : 0 < (∫⁻ x, ρ x).toReal := by
    apply ENNReal.toReal_pos _ hmf
    intro he
    have hzero := (lintegral_eq_zero_iff hρ).mp he
    apply hz
    rw [← densityMoment_indicator hA, densityMoment]
    apply (lintegral_eq_zero_iff (hρ.pow_const (4/3 : ℝ))).mpr
    filter_upwards [hzero] with x hx
    exact (ENNReal.rpow_eq_zero_iff_of_pos (by norm_num : (0:ℝ) < 4/3)).mpr hx
  have hI' : densityMoment ρ ≠ ∞ := by
    rw [show ρ = _ from rfl, densityMoment_indicator hA]
    exact local_moment_finite _ _
  have hbound := direct_mass_bound hρ hmp hI
    (ENNReal.ofReal_toReal hmf).symm (ENNReal.ofReal_toReal hI').symm
  have h := ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
  have hu := Real.rpow_le_rpow hmp.le (ENNReal.toReal_le_of_le_ofReal zero_le_one
    (hme.trans_le hm)) (by norm_num : (0:ℝ) ≤ 2/3)
  rw [Real.one_rpow] at hu
  rw [Grid.localF, ← directEnergy_indicator hA, ← densityMoment_indicator hA]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hu) hI.le

end ProofAtlas.LiebOxford
