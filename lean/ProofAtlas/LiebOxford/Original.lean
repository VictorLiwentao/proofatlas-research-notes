module

public import ProofAtlas.LiebOxford.Effective
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Sharp Lieb–Oxford constant for symmetric probability measures

Here the input is the probability measure on configurations. There is no
chosen density in the input. We use the Radon–Nikodym derivative of the
expected counting measure with respect to Lebesgue volume.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- The sum of all one-coordinate marginals, of mass N for probability laws. -/
def intensityMeasure (P : Measure (Configuration N)) : Measure Point :=
  ∑ i : Fin N, P.map (fun z => z i)

theorem intensityMeasure_apply (P : Measure (Configuration N)) {A : Set Point}
    (hA : MeasurableSet A) : intensityMeasure P A = ∑ i, P {z | z i ∈ A} := by
  rw [intensityMeasure, Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => Measure.map_apply (measurable_pi_apply i) hA

instance (P : Measure (Configuration N)) [IsProbabilityMeasure P] :
    IsFiniteMeasure (intensityMeasure P) := by
  constructor
  simp [intensityMeasure_apply P MeasurableSet.univ]

/-- One-particle density with the counting normalization. -/
def particleDensity (P : Measure (Configuration N)) : Point → ℝ≥0∞ :=
  (intensityMeasure P).rnDeriv volume

theorem Law.intensity_eq (L : Law N) : intensityMeasure L.P = volume.withDensity L.ρ := by
  ext A hA
  rw [intensityMeasure_apply _ hA, L.intensity _ hA]

theorem Law.density_eq (L : Law N) : particleDensity L.P =ᵐ[volume] L.ρ := by
  rw [particleDensity, L.intensity_eq]
  exact Measure.rnDeriv_withDensity _ L.measurable

theorem direct_congr {f g : Point → ℝ≥0∞} (h : f =ᵐ[volume] g) :
    directEnergy f = directEnergy g := by
  unfold directEnergy
  congr 1
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  rw [hx, hy]

theorem moment_congr {f g : Point → ℝ≥0∞} (h : f =ᵐ[volume] g) :
    densityMoment f = densityMoment g := by
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

/-- The original uniform inequality over all symmetric probability measures
whose intensity admits a density and whose energy terms are finite. -/
def ValidForMeasures (c : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ P : Measure (Configuration n), IsProbabilityMeasure P →
    (∀ σ : Equiv.Perm (Fin n), P.map (fun z => z ∘ σ) = P) →
    intensityMeasure P ≪ volume →
    pairEnergy P ≠ ∞ → directEnergy (particleDensity P) ≠ ∞ →
    densityMoment (particleDensity P) ≠ ∞ →
    -c * (densityMoment (particleDensity P)).toReal ≤
      (pairEnergy P).toReal - (directEnergy (particleDensity P)).toReal

theorem valid_measures_iff (c : ℝ) : ValidForMeasures c ↔ ValidConstant c := by
  constructor
  · intro h n hn L
    have ha : intensityMeasure L.P ≪ volume := by
      rw [L.intensity_eq]
      exact withDensity_absolutelyContinuous _ _
    have hd := direct_congr L.density_eq
    have hm := moment_congr L.density_eq
    have hb := h n hn L.P L.prob L.symmetric ha L.pair_finite
      (hd ▸ L.direct_finite) (hm ▸ L.moment_finite)
    rw [hd, hm] at hb
    exact hb
  intro h n hn P hp hs ha hw hd hm
  let _ := hp
  have hi (A : Set Point) (hA : MeasurableSet A) :
      (volume.withDensity (particleDensity P)) A = ∑ i, P {z | z i ∈ A} := by
    rw [particleDensity, Measure.withDensity_rnDeriv_eq _ _ ha, intensityMeasure_apply _ hA]
  exact h n hn ⟨P, hp, hs, particleDensity P, Measure.measurable_rnDeriv _ _, hi, hd, hw, hm⟩

/-- The effective series with no continuum optimization in its definition. -/
def seriesValue : ℝ := (b 1 : ℝ) + ∑' n : ℕ, ((b (n+2) : ℝ) - b (n+1))

theorem seriesValue_eq : seriesValue = sharp := by
  obtain ⟨C, hl, _, _, hs⟩ := effective_formula
  rw [seriesValue, hs.tsum_eq, hl.unique sharp_least]
  ring

/-- The answer to the sharp-constant question, with simultaneous validity
for all positive particle numbers, absolute convergence and finite witnesses. -/
theorem original :
    IsLeast {c | ValidForMeasures c} seriesValue ∧
    Summable (fun n : ℕ => |(b (n+2) : ℝ) - b (n+1)|) ∧
    (∀ n : ℕ, 1 ≤ n →
      seriesValue ≤ (b n : ℝ) + 12 / 2^n ∧
      ∃ L : Law (3 * 2^(3*n)), L.indirectEnergy < -(b n : ℝ) * (densityMoment L.ρ).toReal) := by
  obtain ⟨C, hl, he, ha, _⟩ := effective_formula
  rw [seriesValue_eq, ← hl.unique sharp_least]
  have e : {c | ValidForMeasures c} = {c | ValidConstant c} := Set.ext valid_measures_iff
  rw [e]
  exact ⟨hl, ha, fun n hn => (he n hn).2⟩

end ProofAtlas.LiebOxford
