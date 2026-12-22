module

public import ProofAtlas.Nirenberg.CurvatureSeries
public import ProofAtlas.Nirenberg.Orthonormal

/-! # Exact reconstruction of finite spherical polynomials and curvature -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic
open Surface

theorem coefficient_synth (n : ℕ) (f : Coeff) :
    coefficient (synth n f) = proj n f := by
  ext i
  rw [coefficient, synth, pairing_sum (f := fun j => f j • Yhat j) (smooth_Yhat i)
    (modes n) (fun j => (smooth_Yhat j).scale (f j))]
  simp only [pairing_smul, pairing_Yhat, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, proj]

theorem Y_of_Yhat (i : Mode) : Ynorm i • Yhat i = Y i := by
  ext s
  simp only [Pi.smul_apply, smul_eq_mul, Yhat]
  exact mul_inv_cancel_left₀ (Ynorm_pos i).ne' _

theorem mem_space_iff_synth (n : ℕ) (f : Sphere → ℝ) :
    f ∈ space n ↔ ∃ a, synth n a = f := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := (mem_space_iff _ _).mp h
    let b : Coeff := fun i => if hi : i ∈ modes n then a ⟨i,hi⟩ * Ynorm i else 0
    refine ⟨b, ?_⟩
    rw [synth, ← Finset.sum_attach]
    change ∑ i : modes n, b i • Yhat i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show b i = a i * Ynorm i by unfold b; exact dite_eq_left i.property, mul_smul, Y_of_Yhat]
  · rintro ⟨a,rfl⟩
    exact synth_mem n a

theorem synth_proj (n : ℕ) (f : Coeff) : synth n (proj n f) = synth n f := by
  unfold synth
  exact Finset.sum_congr rfl fun i hi => by simp only [proj, ite_eq_left hi]

theorem synth_coefficient {n : ℕ} {f : Sphere → ℝ} (hf : f ∈ space n) :
    synth n (coefficient f) = f := by
  obtain ⟨a,rfl⟩ := (mem_space_iff_synth n f).mp hf
  rw [coefficient_synth, synth_proj]

theorem synth_profile (n : ℕ) (a : ℝ) (f : Coeff) :
    synth (2*n) (Spectral.Series.V gaunt a f n) = profile a (synth n f) := by
  rw [← coefficient_profile]
  exact synth_coefficient (profile_mem a (synth_mem n f))

/-- Equations (1.4) and (1.5) give the coefficients of the geometric
profile's actual curvature in the orthonormal basis. -/
theorem coefficient_R {n : ℕ} {a : ℝ} {f : Coeff} {K : Sphere → ℝ}
    (hK : ∀ c p, R a (synth n f) c p = K (chart c p)) :
    coefficient K = Spectral.Series.R gaunt a f n := by
  have h : ∀ c p, Q (synth (2*n) (Spectral.Series.V gaunt a f n) ∘ chart c) p =
      K (chart c p) := by
    rw [synth_profile]
    exact hK
  exact funext (curvature_series h)

theorem synth_R (n : ℕ) (a : ℝ) (f : Coeff) (c : Bool) (p : Plane) :
    R a (synth n f) c p = synth (4*n) (Spectral.Series.R gaunt a f n) (chart c p) := by
  obtain ⟨K,hK,h⟩ := R_mem (synth_mem n f) a
  rw [← coefficient_R h, synth_coefficient hK]
  exact h c p

theorem realizes_series (n : ℕ) (f : Coeff) {a : ℝ} (ha : 0 < a^2) :
    Solves (synth (4*n) (Spectral.Series.R gaunt a f n)) (profile a (synth n f)) :=
  profile_solves ha (smooth_synth n f) (synth_R n a f)

end ProofAtlas.Nirenberg.Harmonic
