module

public import ProofAtlas.LiebOxford.Positive

/-!
# The variance estimate in the localization lemma

All nonnegative integrals in this file use the extended reals. The intensity
identity is used on each layer, with no division by a possibly zero mass.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Metric Set Finset
open scoped ENNReal

variable {N : ℕ}

/-- Integrate against the intensity by summing the observables on each sample. -/
theorem Law.intensity_integral (L : Law N) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂volume.withDensity L.ρ) = ∫⁻ z, ∑ i, f (z i) ∂L.P := by
  have he : volume.withDensity L.ρ = ∑ i : Fin N, L.P.map (fun z => z i) := by
    ext A hA
    rw [L.intensity A hA, Measure.finsetSum_apply]
    exact sum_congr rfl fun i _ => (Measure.map_apply (measurable_pi_apply i) hA).symm
  rw [he, lintegral_finsetSum_measure, lintegral_finsetSum univ
    (f := fun (i : Fin N) (z : Configuration N) => f (z i)) (fun i _ => hf.comp (measurable_pi_apply i))]
  exact sum_congr rfl fun i _ => lintegral_map hf (measurable_pi_apply i)

theorem square_mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂P)^2 ≤ ∫⁻ z, f z ^ 2 ∂P := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := P)
    (show Measurable (fun z => f z ^ 2) from hf.pow_const (2:ℕ)).aemeasurable
    (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [← ENNReal.rpow_natCast_mul, show ((2:ℕ):ℝ)*(1/2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at h
  have h' := pow_le_pow_left₀ zero_le h 2
  rwa [← ENNReal.rpow_mul_natCast, show (1/2:ℝ)*((2:ℕ):ℝ) = 1 by norm_num,
    ENNReal.rpow_one] at h'

/-- Factorizing a positive kernel reduces its direct energy to a square on
the layer space. -/
theorem direct_factor {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {W : Layer → X → ℝ≥0∞} (hW : Measurable (Function.uncurry W)) :
    (∫⁻ x, ∫⁻ y, ∫⁻ p, layerFactor p * W p x * W p y ∂layerMeasure ∂μ ∂μ) =
      ∫⁻ p, layerFactor p * (∫⁻ x, W p x ∂μ)^2 ∂layerMeasure := by
  have hW' (p : Layer) : Measurable (W p) := hW.comp (measurable_prodMk_left (x := p))
  let G (p : Layer) (z : X × X) := layerFactor p * W p z.1 * W p z.2
  have hG : Measurable (Function.uncurry G) := by
    exact ((measurable_layerFactor.comp measurable_fst).mul
      (hW.comp (measurable_fst.prodMk measurable_snd.fst))).mul
        (hW.comp (measurable_fst.prodMk measurable_snd.snd))
  have houter : Measurable (fun z : X × X => ∫⁻ p, G p z ∂layerMeasure) :=
    hG.lintegral_prod_left
  rw [← lintegral_prod _ houter.aemeasurable, ← lintegral_lintegral_swap hG.aemeasurable]
  apply lintegral_congr
  intro p
  rw [sq, ← mul_assoc, ← lintegral_const_mul (layerFactor p) (hW' p)]
  exact lintegral_prod_mul (μ := μ) (ν := μ) ((hW' p).const_mul _).aemeasurable (hW' p).aemeasurable

theorem sample_factor {W : Layer → Point → ℝ≥0∞} (hW : Measurable (Function.uncurry W))
    (z : Configuration N) :
    (∑ i, ∑ j, ∫⁻ p, layerFactor p * W p (z i) * W p (z j) ∂layerMeasure) =
      ∫⁻ p, layerFactor p * (∑ i, W p (z i))^2 ∂layerMeasure := by
  have hm (i : Fin N) : Measurable (fun p => W p (z i)) :=
    hW.comp (measurable_prodMk_right (y := z i))
  simp_rw [sq, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rw [lintegral_finsetSum univ (f := fun j p => ∑ i, layerFactor p * W p (z i) * W p (z j))
    (fun j _ => Finset.measurable_sum _ (fun i _ => (measurable_layerFactor.mul (hm i)).mul (hm j)))]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact (lintegral_finsetSum univ
    (f := fun i p => layerFactor p * W p (z i) * W p (z j))
    (fun i _ => (measurable_layerFactor.mul (hm i)).mul (hm j))).symm

theorem Law.variance (L : Law N) {W : Layer → Point → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W)) :
    (∫⁻ x, ∫⁻ y, ∫⁻ p, layerFactor p * W p x * W p y ∂layerMeasure
        ∂volume.withDensity L.ρ ∂volume.withDensity L.ρ) ≤
    ∫⁻ z, ∑ i, ∑ j, ∫⁻ p, layerFactor p * W p (z i) * W p (z j) ∂layerMeasure ∂L.P := by
  let _ := L.prob
  let _ := isFiniteMeasure_withDensity (show (∫⁻ x, L.ρ x) ≠ ∞ by rw [L.mass]; simp)
  have hW' (p : Layer) : Measurable (W p) := hW.comp (measurable_prodMk_left (x := p))
  have hm : Measurable (Function.uncurry fun p (z : Configuration N) =>
      layerFactor p * (∑ i, W p (z i)) ^ 2) := by
    have hh : Measurable (fun p : Layer × Configuration N => ∑ i, W p.1 (p.2 i)) :=
      Finset.measurable_sum _ (fun i _ => hW.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
    exact (measurable_layerFactor.comp measurable_fst).mul (hh.pow_const (2:ℕ))
  rw [direct_factor hW]
  simp_rw [sample_factor hW]
  rw [← lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_mono
  intro p
  have hw : Measurable (fun z : Configuration N => ∑ i, W p (z i)) :=
    Finset.measurable_sum _ (fun i _ => (hW' p).comp (measurable_pi_apply i))
  dsimp only
  rw [L.intensity_integral (hW' p), lintegral_const_mul _ (hw.pow_const (2:ℕ))]
  exact mul_le_mul_right (square_mean_le hw) _

end ProofAtlas.LiebOxford
