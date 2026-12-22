module

public import ProofAtlas.LiebOxford.Problem
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Young's convolution bound for the direct Coulomb estimates

A three-factor Hölder inequality on the product space suffices. Extended
nonnegative integrals allow unbounded densities and singular kernels.
-/

@[expose] public section

namespace ProofAtlas.LiebOxford

open MeasureTheory
open scoped ENNReal

private theorem young_point (a b c : ℝ≥0∞) :
    (a^(4/3 : ℝ) * b^(4/3 : ℝ))^(1/2 : ℝ) *
    (a^(4/3 : ℝ) * c^2)^(1/4 : ℝ) *
    (b^(4/3 : ℝ) * c^2)^(1/4 : ℝ) = a * b * c := by
  have hn : (0 : ℝ) ≤ 1/2 := by norm_num
  have hq : (0 : ℝ) ≤ 1/4 := by norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hn, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast_mul]
  have he (x : ℝ≥0∞) :
      x^((4/3 : ℝ)*(1/2)) * x^((4/3 : ℝ)*(1/4)) = x := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hc : c^((↑(2 : ℕ) : ℝ)*(1/4)) * c^((↑(2 : ℕ) : ℝ)*(1/4)) = c := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  convert congrArg₂ (· * ·) (congrArg₂ (· * ·) (he a) (he b)) hc using 1
  ac_rfl

private theorem young_value (I J : ℝ≥0∞) :
    (I * I)^(1/2 : ℝ) * (I * J)^(1/4 : ℝ) * (I * J)^(1/4 : ℝ) =
      I^(3/2 : ℝ) * J^(1/2 : ℝ) := by
  rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/4 : ℝ) + 1/4 = 1/2 by norm_num]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

/-- Young's estimate at exponents 4/3, 2, 4 used in §§3 and 6. -/
theorem direct_kernel_bound {ρ k : Point → ℝ≥0∞} (hρ : Measurable ρ) (hk : Measurable k) :
    (∫⁻ x, ∫⁻ y, ρ x * ρ y * k (x-y)) ≤
      (densityMoment ρ)^(3/2 : ℝ) * (∫⁻ z, k z ^ 2)^(1/2 : ℝ) := by
  let μ := (volume : Measure Point).prod (volume : Measure Point)
  let D := fun x => ρ x ^ (4/3 : ℝ)
  let J := fun z => k z ^ 2
  have hD : Measurable D := hρ.pow_const _
  have hJ : Measurable J := hk.pow_const _
  let A := fun w : Point × Point => D w.1 * D w.2
  let B := fun w : Point × Point => D w.1 * J (w.1 - w.2)
  let C := fun w : Point × Point => D w.2 * J (w.1 - w.2)
  have hA : Measurable A := (hD.comp measurable_fst).mul (hD.comp measurable_snd)
  have hB : Measurable B := (hD.comp measurable_fst).mul
    (hJ.comp (measurable_fst.sub measurable_snd))
  have hC : Measurable C := (hD.comp measurable_snd).mul
    (hJ.comp (measurable_fst.sub measurable_snd))
  have iA : (∫⁻ w, A w ∂μ) = densityMoment ρ * densityMoment ρ :=
    lintegral_prod_mul hD.aemeasurable hD.aemeasurable
  have iB : (∫⁻ w, B w ∂μ) = densityMoment ρ * ∫⁻ z, J z := by
    rw [lintegral_prod B hB.aemeasurable, show densityMoment ρ = ∫⁻ x, D x from rfl,
      ← lintegral_mul_const _ hD]
    apply lintegral_congr
    intro x
    change (∫⁻ y, D x * J (x-y)) = D x * ∫⁻ z, J z
    rw [lintegral_const_mul (f := fun y => J (x-y)) _ (hJ.comp (measurable_const.sub measurable_id)),
      lintegral_sub_left_eq_self]
  have iC : (∫⁻ w, C w ∂μ) = densityMoment ρ * ∫⁻ z, J z := by
    rw [lintegral_prod_symm C hC.aemeasurable, show densityMoment ρ = ∫⁻ x, D x from rfl,
      ← lintegral_mul_const _ hD]
    apply lintegral_congr
    intro y
    change (∫⁻ x, D y * J (x-y)) = D y * ∫⁻ z, J z
    rw [lintegral_const_mul (f := fun x => J (x-y)) _ (hJ.comp (measurable_id.sub measurable_const)),
      lintegral_sub_right_eq_self]
  have hm : ∀ i ∈ Finset.univ, AEMeasurable (![A,B,C] i) μ := by
    intro i _
    fin_cases i
    · exact hA.aemeasurable
    · exact hB.aemeasurable
    · exact hC.aemeasurable
  have h := ENNReal.lintegral_prod_norm_pow_le Finset.univ hm
    (p := ![1/2,1/4,1/4]) (by norm_num [Fin.sum_univ_three])
    (by intro i _; fin_cases i <;> norm_num)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  change (∫⁻ w, (A w)^(1/2 : ℝ) * (B w)^(1/4 : ℝ) * (C w)^(1/4 : ℝ) ∂μ) ≤
    (∫⁻ w, A w ∂μ)^(1/2 : ℝ) * (∫⁻ w, B w ∂μ)^(1/4 : ℝ) * (∫⁻ w, C w ∂μ)^(1/4 : ℝ) at h
  rw [iA, iB, iC, young_value, lintegral_prod _ (by
    exact (((hA.pow_const _).mul (hB.pow_const _)).mul (hC.pow_const _)).aemeasurable)] at h
  refine le_trans ?_ h
  exact le_of_eq (lintegral_congr fun x =>
    lintegral_congr fun y => (young_point (ρ x) (ρ y) (k (x-y))).symm)

end ProofAtlas.LiebOxford
