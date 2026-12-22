module

public import ProofAtlas.Nirenberg.Gaunt

/-! # The coefficient identity (1.5) for finite spherical sums -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic
open Surface

def lapCoeffs (f : Coeff) : Coeff := fun i => -eigen i * f i

theorem IsLap.add {u v U V : Sphere → ℝ} (ha : IsLap u U) (hb : IsLap v V)
    (hu : Smooth u) (hv : Smooth v) : IsLap (u+v) (U+V) := by
  intro c p
  exact (L_add hu hv c p).trans (congrArg₂ (· + ·) (ha c p) (hb c p))

theorem lap_synth (n : ℕ) (f : Coeff) :
    IsLap (synth n f) (synth n (lapCoeffs f)) := by
  have h (s : Finset Mode) : IsLap (∑ i ∈ s, f i • Yhat i) (∑ i ∈ s, lapCoeffs f i • Yhat i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact L_const 0
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine IsLap.add ?_ ih ((smooth_Yhat i).scale _) (smooth_sum s (fun j => (smooth_Yhat j).scale _))
      intro c p
      change L (fun t => f i * Yhat i t) c p = lapCoeffs f i * Yhat i (chart c p)
      rw [L_scale _ (smooth_Yhat i), lap_Yhat, lapCoeffs]
      ring
  exact h _

theorem curvature_identity {v u h K : Sphere → ℝ}
    (hv : Smooth v) (hu : IsLap v u) (hh : IsLap (v*v) h)
    (hK : ∀ c p, Q (v ∘ chart c) p = K (chart c p)) :
    K = ((v*v + v*u) + u*v) - (1/2:ℝ) • h := by
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  rw [← hK, Q_lap hv, hu]
  change _ + _ - L (v*v) c p / 2 = _
  rw [hh]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem coefficient_of_Q {v u h K : Sphere → ℝ}
    (hv : Smooth v) (hu : Smooth u) (hh : Smooth h)
    (hl : IsLap v u) (hl' : IsLap (v*v) h)
    (hK : ∀ c p, Q (v ∘ chart c) p = K (chart c p)) (i : Mode) :
    coefficient K i = coefficient (v*v) i + coefficient (v*u) i + coefficient (u*v) i -
      (1/2) * (-eigen i * coefficient (v*v) i) := by
  have hs : Smooth (v*v) := hv.mul hv
  have hs' : Smooth (v*u) := hv.mul hu
  have hs'' : Smooth (u*v) := hu.mul hv
  have hs₁ : Smooth (v*v + v*u) := hs.add hs'
  have hs₂ : Smooth (v*v + v*u + u*v) := hs₁.add hs''
  have hs₃ : Smooth ((1/2:ℝ) • h) := hh.scale _
  rw [curvature_identity hv hl hl' hK, ← coefficient_lap hs hh hl' i]
  unfold coefficient
  rw [pairing_sub (smooth_Yhat _) hs₂ hs₃, pairing_add (smooth_Yhat _) hs₁ hs'',
    pairing_add (smooth_Yhat _) hs hs', pairing_smul]

/-- Formula (1.5) on any exact synthesis. The use of both orderings of the
mixed product incorporates λₚ and λᵩ without a convention about ordered pairs. -/
theorem curvature_series {n : ℕ} {f : Coeff} {K : Sphere → ℝ}
    (hK : ∀ c p, Q (synth n f ∘ chart c) p = K (chart c p)) (i : Mode) :
    coefficient K i = ∑ p ∈ modes n, ∑ q ∈ modes n,
      ((1 + eigen i / 2 - eigen p - eigen q) * gaunt i p q) * (f p * f q) := by
  have hv := synth_mem n f
  obtain ⟨h,hh,hl⟩ := lap_mem (mul_mem hv hv)
  rw [coefficient_of_Q (smooth_synth n f) (smooth_synth n (lapCoeffs f))
    (smooth_mem hh) (lap_synth n f) hl hK, coefficient_mul, coefficient_mul, coefficient_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  unfold lapCoeffs
  ring

end ProofAtlas.Nirenberg.Harmonic
