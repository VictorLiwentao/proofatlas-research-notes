module

public import ProofAtlas.LiebOxford.Tonelli

/-!
# One step of ball localization

The loss is half of the diagonal value of the smoothed potential per
particle in the region. The inequality also gives integrability of the
child energy over the infinite parameter measure.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford.Local

open MeasureTheory Set Metric
open scoped ENNReal

variable {N : ℕ} {A : Set Point} {r : ℝ}

theorem direct_finite (L : Law N) (hA : MeasurableSet A) :
    direct L (keep A coulomb) ≠ ∞ := by
  have h : Grid.localDirect L.ρ A ≤ directEnergy L.ρ := by
    unfold Grid.localDirect directEnergy
    apply ENNReal.div_le_div_right
    refine (lintegral_mono fun x => lintegral_mono_set (subset_univ A)).trans ?_
    simpa using (lintegral_mono_set (μ := volume) (f := fun x =>
      ∫⁻ y, L.ρ x * L.ρ y * coulomb x y) (subset_univ A))
  rw [← direct_eq L hA] at h
  intro e
  rw [e, ENNReal.top_div_of_ne_top (by simp)] at h
  exact L.direct_finite (top_unique h)

theorem energy_finite (L : Law N) (hA : MeasurableSet A) :
    energy L (keep A coulomb) ≠ ∞ := by
  rw [energy_eq L hA]
  exact ne_top_of_le_ne_top L.pair_finite (Transfer.restrictLaw_pairEnergy_le L hA)

theorem localF_eq (L : Law N) (hA : MeasurableSet A) :
    Grid.localF L A =
    (direct L (keep A coulomb)).toReal / 2 - (energy L (keep A coulomb)).toReal := by
  rw [Grid.localF, ← direct_eq L hA, ← energy_eq L hA, ENNReal.toReal_div]
  simp

theorem ball_localization (L : Law N) (hA : MeasurableSet A) (hr : 0 < r) :
    Integrable (fun p => Grid.localF L (A ∩ child r p)) (cover r) ∧
    Grid.localF L A ≤ (∫ p, Grid.localF L (A ∩ child r p) ∂cover r) +
      6 * (∫ x in A, (L.ρ x).toReal) / (5*r) := by
  let _ := isFiniteMeasure_withDensity (show (∫⁻ x, L.ρ x) ≠ ∞ by rw [L.mass]; simp)
  obtain ⟨md, ed⟩ := split_direct L hA hr
  obtain ⟨mw, ew⟩ := split_energy L hA hr
  have nd := direct_finite L hA
  have nw := energy_finite L hA
  rw [ed, ENNReal.add_ne_top] at nd
  rw [ew, ENNReal.add_ne_top] at nw
  have id := integrable_toReal_of_lintegral_ne_top md.aemeasurable nd.1
  have iw := integrable_toReal_of_lintegral_ne_top mw.aemeasurable nw.1
  have hc (p : Layer) : Grid.localF L (A ∩ child r p) =
      (direct L (retained A r p)).toReal / 2 - (energy L (retained A r p)).toReal :=
    localF_eq L (hA.inter measurableSet_ball)
  simp_rw [hc]
  refine ⟨(id.div_const 2).sub iw, ?_⟩
  have h := restricted_variance L hA hr
  have hf : 2 * energy L (keep A (remainder r)) +
      ENNReal.ofReal (12 / (5 * r)) * (volume.withDensity L.ρ) A ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) nw.2,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  have hh := (ENNReal.toReal_le_toReal nd.2 hf).mpr h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hf).1 (ENNReal.add_ne_top.mp hf).2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    withDensity_apply _ hA] at hh
  rw [localF_eq L hA, ed, ew, ENNReal.toReal_add nd.1 nd.2, ENNReal.toReal_add nw.1 nw.2,
    integral_sub (id.div_const 2) iw, integral_div,
    integral_toReal md.aemeasurable (ae_lt_top md nd.1),
    integral_toReal mw.aemeasurable (ae_lt_top mw nw.1),
    integral_toReal L.measurable.aemeasurable (ae_restrict_of_ae L.density_finite)]
  norm_num at hh
  rw [show 6 * (∫⁻ x in A, L.ρ x).toReal / (5*r) =
    12/(5*r) * (∫⁻ x in A, L.ρ x).toReal / 2 by ring]
  linarith

end ProofAtlas.LiebOxford.Local
