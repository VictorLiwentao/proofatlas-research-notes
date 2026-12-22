module

public import ProofAtlas.LiebOxford.Displacement
public import ProofAtlas.LiebOxford.Cells
public import ProofAtlas.LiebOxford.Density

/-!
# Independent displacement and the density functional

Averaging any measurable density against a probability displacement is a
contraction for the 4/3 moment. The initial histogram for any word has
moment exactly H.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Set
open scoped ENNReal

/-- Density after adding an independent random vector. -/
def smooth (ν : Measure Point) (ρ : Point → ℝ≥0∞) (x : Point) : ℝ≥0∞ :=
  ∫⁻ u, ρ (x-u) ∂ν

variable {ρ : Point → ℝ≥0∞} {ν : Measure Point} [IsProbabilityMeasure ν]

theorem measurable_smooth (hρ : Measurable ρ) : Measurable (smooth ν ρ) :=
  Measurable.lintegral_prod_right (f := fun x u => ρ (x-u))
    (hρ.comp (measurable_fst.sub measurable_snd))

theorem smooth_expectation (hρ : Measurable ρ) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, smooth ν ρ x * f x) = ∫⁻ x, ρ x * ∫⁻ u, f (x+u) ∂ν := by
  calc
    _ = ∫⁻ u, ∫⁻ x, ρ (x-u) * f x ∂volume ∂ν := by
      rw [lintegral_lintegral_swap (f := fun u x => ρ (x-u) * f x)
        (by unfold Function.uncurry; fun_prop)]
      apply lintegral_congr
      intro x
      dsimp only [smooth]
      rw [lintegral_mul_const _ (show Measurable (fun u => ρ (x-u)) by fun_prop)]
    _ = ∫⁻ u, ∫⁻ x, ρ x * f (x+u) ∂volume ∂ν := by
      apply lintegral_congr
      intro u
      rw [← lintegral_add_right_eq_self (fun x => ρ (x-u) * f x) u]
      simp
    _ = _ := by
      rw [lintegral_lintegral_swap (f := fun u x => ρ x * f (x+u))
        (by unfold Function.uncurry; fun_prop)]
      apply lintegral_congr
      intro x
      rw [lintegral_const_mul _ (show Measurable (fun u => f (x+u)) by fun_prop)]

theorem smooth_mass (hρ : Measurable ρ) :
    (∫⁻ x, smooth ν ρ x) = ∫⁻ x, ρ x := by
  simpa using smooth_expectation (ν := ν) hρ
    (measurable_const (a := (1 : ℝ≥0∞)))

theorem moment_smooth (hρ : Measurable ρ) : densityMoment (smooth ν ρ) ≤ densityMoment ρ := by
  have h (x : Point) :
      (smooth ν ρ x) ^ (4/3 : ℝ) ≤ smooth ν (fun z => ρ z ^ (4/3 : ℝ)) x := by
    have hm : Measurable (fun u => ρ (x-u) ^ (4/3 : ℝ)) := by fun_prop
    have ih := ENNReal.lintegral_mul_norm_pow_le (μ := ν) hm.aemeasurable
      (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
      (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)
    simp only [← ENNReal.rpow_mul, show (4/3 : ℝ)*(3/4) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at ih
    have he := ENNReal.rpow_le_rpow ih (by norm_num : (0 : ℝ) ≤ 4/3)
    rw [← ENNReal.rpow_mul, show (3/4 : ℝ)*(4/3) = 1 by norm_num, ENNReal.rpow_one] at he
    exact he
  exact (lintegral_mono h).trans_eq (smooth_mass (ν := ν) (hρ.pow_const (4/3 : ℝ)))

namespace Grid

variable (g : Grid) (z : Point)

/-- Density for a single slot before displacement. -/
def cellDensity (i : g.Cell) : Point → ℝ≥0∞ :=
  (g.cube z i).indicator (fun _ => ENNReal.ofReal ((g.h : ℝ)^3)⁻¹)

theorem measurable_cellDensity (i : g.Cell) : Measurable (g.cellDensity z i) :=
  measurable_const.indicator (g.measurableSet_cube z i)

theorem cellDensity_mass (i : g.Cell) : (∫⁻ x, g.cellDensity z i x) = 1 := by
  have hh := g.h_pos
  rw [cellDensity, lintegral_indicator (g.measurableSet_cube z i), setLIntegral_const,
    volume_cube, ← ENNReal.ofReal_pow hh.le, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

/-- The expected counting density of a uniform random row before displacement. -/
def histogram (w : g.Word) (x : Point) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal ((g.count w i : ℝ) / g.Q) * g.cellDensity z i x

theorem measurable_histogram (w : g.Word) : Measurable (g.histogram z w) :=
  Finset.measurable_sum _ fun i _ => (g.measurable_cellDensity z i).const_mul _

private theorem histogram_pow (w : g.Word) (x : Point) :
    (g.histogram z w x) ^ (4/3 : ℝ) = ∑ i, (g.cube z i).indicator
      (fun _ => ENNReal.ofReal ((((g.count w i : ℝ) / g.Q) / (g.h : ℝ)^3)^(4/3 : ℝ))) x := by
  have hh := g.h_pos
  by_cases hx : ∃ i, x ∈ g.cube z i
  · obtain ⟨i, hi⟩ := hx
    have hz (j : g.Cell) (_ : j ∈ Finset.univ) (hj : j ≠ i) : x ∉ g.cube z j :=
      fun h => Set.disjoint_left.mp (g.cubes_disjoint z hj) h hi
    unfold histogram cellDensity
    rw [Finset.sum_eq_single i (fun j h hj => by rw [indicator_of_notMem (hz j h hj), mul_zero])
      (by simp), Finset.sum_eq_single i (fun j h hj => indicator_of_notMem (hz j h hj) _)
      (by simp), indicator_of_mem hi, indicator_of_mem hi,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num), ← div_eq_mul_inv]
  · push Not at hx
    simp [histogram, cellDensity, hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4/3)]

theorem histogram_moment (w : g.Word) :
    densityMoment (g.histogram z w) = ENNReal.ofReal (g.H w) := by
  have hh := g.h_pos
  unfold densityMoment H
  simp_rw [histogram_pow]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (g.measurableSet_cube z i)),
    Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator (g.measurableSet_cube z i), setLIntegral_const, volume_cube,
    ← ENNReal.ofReal_pow hh.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hh.le]
  norm_num
  field_simp

/-- Density bound after displacement, for every word and every probability kernel. -/
theorem smoothed_histogram_moment (w : g.Word) :
    densityMoment (smooth ν (g.histogram z w)) ≤ ENNReal.ofReal (g.H w) :=
  (moment_smooth (g.measurable_histogram z w)).trans_eq (g.histogram_moment z w)

end Grid

end ProofAtlas.LiebOxford
