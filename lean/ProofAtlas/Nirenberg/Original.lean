module

public import ProofAtlas.Nirenberg.Main
public import ProofAtlas.Nirenberg.ContDiff

/-!
# The original Nirenberg question in fixed coordinates

The sphere is the unit sphere in three real coordinates. Both charts
evaluate the same function at the same point. The metric coefficient is
the conformal multiplier times 4/(1+|p|²)², the induced round coefficient.
The right side involves only the target, fixed triple integrals and the
largest eigenvalue of a real symmetric matrix at each level.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg

open Filter Topology Set Harmonic Spectral Spectral.Series
open scoped ContDiff

theorem prescribable_iff_metric (K : Sphere → ℝ) :
    Prescribable K ↔
      ∃ u : Sphere → ℝ, (∀ c : Bool, ContDiff ℝ ∞ (u ∘ chart c)) ∧
        ∀ c : Bool, ∀ p : Plane, gauss (fun q =>
          Real.exp (2 * u (chart c q)) * 4 / (1 + q.1^2 + q.2^2)^2) p = K (chart c p) := by
  unfold Prescribable Realizes
  simp_rw [smooth_iff_contDiff]
  rfl

/-- Full spectral criterion with no restriction on the sign or degeneracy of K. -/
theorem nirenberg {K : Sphere → ℝ} (hK : ∀ c : Bool, ContDiff ℝ ∞ (K ∘ chart c)) :
    (∃ u : Sphere → ℝ, (∀ c : Bool, ContDiff ℝ ∞ (u ∘ chart c)) ∧
      ∀ c : Bool, ∀ p : Plane, gauss (fun q =>
        Real.exp (2 * u (chart c q)) * 4 / (1 + q.1^2 + q.2^2)^2) p = K (chart c p)) ↔
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun n : ℕ =>
      max 0 (largest ((table gaunt (coefficient K) n).testMatrix_hermitian n) -
        (n : ℝ) * ∑ i ∈ modes (4*n), coefficient K i ^ 2 / (1 + eigen i))) atTop (𝓝 b) := by
  rw [← prescribable_iff_metric, prescribable_iff_positive_limit ((smooth_iff_contDiff _).mpr hK)]
  exact congrArg (fun f : ℕ → ℝ => ∃ b : ℝ, 0 < b ∧ Tendsto f atTop (𝓝 b))
    (funext (spectralScore_eq K)) |>.to_iff

/-- In the realizable case the limiting floor is the largest minimum
reciprocal length dilation of an actual conformal metric. -/
theorem optimal_floor {K : Sphere → ℝ} (hK : ∀ c : Bool, ContDiff ℝ ∞ (K ∘ chart c)) :
    Tendsto (spectralScore K) atTop (𝓝 (beta K)) ∧
    (0 < beta K → IsGreatest
      {m | ∃ u : Sphere → ℝ, Realizes K u ∧ m = sInf (range fun s => Real.exp (-u s))}
      (beta K)) := by
  have hs := (smooth_iff_contDiff _).mpr hK
  refine ⟨score_tendsto hs, fun hb => ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv, he⟩ := beta_attained hs hb
    refine ⟨_, hv.realizes, ?_⟩
    simp only [neg_neg, Real.exp_log (hv.2.1 _)]
    exact he.symm
  rintro _ ⟨u,hu,rfl⟩
  exact hu.solves.minimum_le_beta hs

end ProofAtlas.Nirenberg
