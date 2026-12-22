module

public import ProofAtlas.Nirenberg.FirstProduct
public import ProofAtlas.Nirenberg.FirstVacuum
public import ProofAtlas.Nirenberg.FirstVariance

/-! # Fourth and eighth moment bounds on the normalized round sphere -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Spectral.Round
open Harmonic Surface

variable {q : ℕ} [NeZero q]

/-- Integrate over both the harmonic nodes and points of the sphere. -/
theorem moment_bound (hq : 9 ≤ q) (f : Input q → Sphere → ℝ) (hf : ∀ k, Smooth (f k))
    (g : Sphere → Slot → ℝ)
    (hg : ∀ k s, f k s = ∑ i : Slot, g s i * (jacobi_hermitian q).eigenvalues (k i))
    {B : ℝ} (hb : ∀ s, (∑ i : Slot, (g s i)^2) ≤ B) :
    (∑ k, μ k * average (fun s => f k s ^ 4)) ≤ 3*B^2 ∧
    (∑ k, μ k * average (fun s => f k s ^ 8)) ≤ 105*B^4 := by
  have h₀ (s) := Finset.sum_nonneg (s := Finset.univ)
    (f := fun i => (g s i)^2) (fun _ _ => sq_nonneg _)
  constructor
  · refine weighted_power μ f hf 4 (fun s => ?_)
    simp_rw [hg]
    exact (vacuum_moments hq (g s)).1.trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h₀ s) (hb s) 2) (by norm_num))
  · refine weighted_power μ f hf 8 (fun s => ?_)
    simp_rw [hg]
    exact (vacuum_moments hq (g s)).2.trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h₀ s) (hb s) 4) (by norm_num))

theorem wave_moments (hq : 9 ≤ q) :
    (∑ k : Input q, μ k * average (fun s => wave k s ^ 4)) ≤ 3*(1/2000)^2 ∧
    (∑ k : Input q, μ k * average (fun s => wave k s ^ 8)) ≤ 105*(1/2000)^4 :=
  moment_bound hq wave wave_smooth
    (fun s i => Yhat (Series.incl i) s / (64 * weight (Series.incl i))) wave_value
    (fun s => (first_variance s).1)

theorem lap_moments (hq : 9 ≤ q) :
    (∑ k : Input q, μ k * average (fun s => lapSphere (wave k) s ^ 4)) ≤ 3*2^2 ∧
    (∑ k : Input q, μ k * average (fun s => lapSphere (wave k) s ^ 8)) ≤ 105*2^4 :=
  moment_bound hq (fun k => lapSphere (wave k)) (fun k => smooth_lapSphere (wave_smooth k))
    (fun s i => -eigen (Series.incl i) * Yhat (Series.incl i) s / (64 * weight (Series.incl i)))
    lap_value (fun s => (first_variance s).2)

end ProofAtlas.Nirenberg.Spectral.Round
