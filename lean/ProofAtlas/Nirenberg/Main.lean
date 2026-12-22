module

public import ProofAtlas.Nirenberg.Closure
public import ProofAtlas.Nirenberg.SpectralLower

/-!
# The Nirenberg spectral characterization

Theorem 1.1 of the manuscript. Every smooth real target on the round
unit sphere is allowed. The scores use its coefficients through degree
4n and the fixed array of normalized triple products.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Spectral.Series
open Harmonic Filter Topology

variable {K : Sphere → ℝ}

theorem spectralScore_eq (K : Sphere → ℝ) (n : ℕ) :
    spectralScore K n = max 0 (largest ((table gaunt (coefficient K) n).testMatrix_hermitian n) -
      (n : ℝ) * ∑ i ∈ modes (4*n), coefficient K i ^ 2 / (1 + eigen i)) := by
  rw [← sum_modes]
  rfl

/-- The compactness step in Proposition 3.2. -/
theorem frequent_floor (hK : Smooth K) {b : ℝ} (hb : 0 < b)
    (h : ∃ᶠ n in atTop, b < spectralScore K n) :
    ∃ v, Solves K v ∧ ∀ s, b ≤ v s := by
  obtain ⟨φ,w,F,_,hw,ht⟩ := select_metrics hK hb.le h
  have hf (n : ℕ) (s : Sphere) : b ≤ w n s :=
    ((hw n).2.2.1.le.trans (hw n).2.2.2).trans ((hw n).2.1.1.minimum_le s)
  obtain ⟨v,hv,hb',_⟩ := metric_compactness hK (fun n => (hw n).2.1) hb hf ht
  exact ⟨v,hv,hb'⟩

theorem eventual_upper (hK : Smooth K) {t : ℝ} (ht : beta K < t) :
    ∀ᶠ n in atTop, spectralScore K n < t := by
  obtain ⟨b,hb,hbt⟩ := exists_between ht
  by_contra hf
  have hh : ∃ᶠ n in atTop, b < spectralScore K n :=
    (not_eventually.mp hf).mono (fun n hn => hbt.trans_le (le_of_not_gt hn))
  obtain ⟨v,hv,hb'⟩ := frequent_floor hK (hK.beta_nonneg.trans_lt hb) hh
  obtain ⟨s,hs⟩ := hv.1.minimum_attained
  exact hb.not_ge ((hb' s).trans (hs.le.trans (hv.minimum_le_beta hK)))

/-- Equation (1.3), including existence of the limit, for every smooth K. -/
theorem score_tendsto (hK : Smooth K) :
    Tendsto (spectralScore K) atTop (𝓝 (beta K)) :=
  tendsto_order.mpr ⟨fun _ hb => eventual_lower hK hb, fun _ ht => eventual_upper hK ht⟩

theorem prescribable_iff_positive_limit (hK : Smooth K) :
    Prescribable K ↔ ∃ b : ℝ, 0 < b ∧ Tendsto (spectralScore K) atTop (𝓝 b) := by
  rw [prescribable_iff_beta_pos hK]
  exact ⟨fun hb => ⟨_,hb,score_tendsto hK⟩, fun ⟨_,hb,ht⟩ =>
    hb.trans_eq (tendsto_nhds_unique ht (score_tendsto hK))⟩

/-- The spectral characterization and attainment, Theorem 1.1. -/
theorem spectral_characterization (hK : Smooth K) :
    Tendsto (spectralScore K) atTop (𝓝 (beta K)) ∧
    (Prescribable K ↔ 0 < beta K) ∧
    (0 < beta K → ∃ v, Solves K v ∧ minimum v = beta K) :=
  ⟨score_tendsto hK, prescribable_iff_beta_pos hK, beta_attained hK⟩

end ProofAtlas.Nirenberg.Spectral.Series
