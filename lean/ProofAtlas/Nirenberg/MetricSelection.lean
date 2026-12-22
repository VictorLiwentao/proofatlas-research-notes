module

public import ProofAtlas.Nirenberg.Bessel
public import ProofAtlas.Nirenberg.Upper

/-!
# From the finite spectral tests to a sequence of actual metrics

The top eigenvalue at any positive level selects a polynomial profile on
the sphere. This is the direction in Proposition 3.2 up to, but excluding,
the use of Proposition 2.2 for the limiting metric.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg
open Surface Harmonic Filter Topology

/-- Lemma 2.1 for polynomial curvatures. The realizing function u need not be
polynomial. This is the case used on the selected metrics. -/
theorem polynomial_estimates {K u : Sphere → ℝ} {n : ℕ} {b : ℝ} (hK : K ∈ space n)
    (h : Realizes K u) (hb : 0 ≤ b) (hf : ∀ s, b ≤ reciprocal u s) :
    b ^ 4 ≤ 3 * dualSq (coefficient K) ∧
    b ^ 8 * energy (areaRatio u) ≤ 9 * dualSq (coefficient K) := by
  let p := areaRatio u
  have hp : Smooth p := smooth_areaRatio h.1
  have h1 := pairing_energy hK hp
  have hp3 : Smooth (p*p*p) := (hp.mul hp).mul hp
  have h2 := pairing_energy hK hp3
  have hm : pairing K p = 1 := mean_test (smooth_mem hK) h
  have he : pairing K (p*p*p) = energy p := energy_test (smooth_mem hK) h
  have hc : b^8 * energy (p*p*p) ≤ 9 * energy p := cubic_areaRatio h.1 hb hf
  rw [hm, one_pow] at h1
  rw [he] at h2
  have hD := (bessel_dual (smooth_mem hK)).sharp.nonneg
  have hpos : 0 < energy p := lt_of_le_of_ne (energy_nonneg _) (by
    intro h
    rw [← h, mul_zero] at h1
    linarith)
  have hE : b^8 * energy p ≤ 9 * dualSq (coefficient K) := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ = b^8 * energy p ^ 2 := by ring
      _ ≤ b^8 * (dualSq (coefficient K) * energy (p*p*p)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = dualSq (coefficient K) * (b^8 * energy (p*p*p)) := by ring
      _ ≤ dualSq (coefficient K) * (9 * energy p) := mul_le_mul_of_nonneg_left hc hD
      _ = _ := by ring
  refine ⟨?_, hE⟩
  apply (sq_le_sq₀ (by positivity : 0 ≤ b^4)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hD)).mp
  have hb' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b^8 by positivity)
  have hd := mul_le_mul_of_nonneg_left hE hD
  nlinarith

theorem polynomial_floor {K v : Sphere → ℝ} {n : ℕ} {b : ℝ} (hK : K ∈ space n)
    (h : Solves K v) (hb : 0 ≤ b) (hf : ∀ s, b ≤ v s) :
    b ^ 4 ≤ 3 * dualSq (coefficient K) := by
  refine (polynomial_estimates hK h.realizes hb ?_).1
  intro s
  simpa only [reciprocal, neg_neg, Real.exp_log (h.2.1 s)] using hf s

namespace Spectral.Series

theorem series_floor (n : ℕ) (f : Coeff) {a : ℝ} (ha : 0 < a^2) :
    (a^2)^4 ≤ 3 * dualSq (R gaunt a f n) := by
  have h := realizes_series n f ha
  have hb := polynomial_floor (synth_mem _ _) h ha.le (profile_ge a _)
  rw [coefficient_R (synth_R n a f)] at hb
  exact hb

/-- The spectral sequence of (1.3) specialized to functions on the actual
unit sphere in the orthonormal harmonic basis. -/
def spectralScore (K : Sphere → ℝ) := score gaunt (coefficient K)

/-- Uniform boundedness of the positive parts in Proposition 3.2. -/
theorem score_bounded {K : Sphere → ℝ} (hK : Smooth K) {n : ℕ} (hn : 0 < n) :
    spectralScore K n < 7 + 6 * pairing K K := by
  by_cases h : 0 < spectralScore K n
  · obtain ⟨a,f,_,hs,hc⟩ := select_control gaunt_supported (bessel_dual hK) hn h
    exact hs.trans_lt (hc (series_floor n f (h.trans_le hs))).1
  · linarith [(bessel_dual hK).nonneg]

/-- Infinitely many scores above b select a sequence of genuine smooth
metrics at that floor. Their full curvatures converge strongly in H⁻¹. -/
theorem select_metrics {K : Sphere → ℝ} (hK : Smooth K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∃ᶠ n in atTop, b < spectralScore K n) :
    ∃ (φ : ℕ → ℕ) (v F : ℕ → Sphere → ℝ), StrictMono φ ∧
      (∀ j, F j ∈ space (4*φ j) ∧ Solves (F j) (v j) ∧
        b < spectralScore K (φ j) ∧ spectralScore K (φ j) ≤ minimum (v j)) ∧
      Tendsto (fun j => dualSq (coefficient (F j) - coefficient K)) atTop (𝓝 0) := by
  obtain ⟨φ,a,f,hφ,hp,ht⟩ := select_subseq gaunt_supported (bessel_dual hK) hb h
  have ha (i : ℕ) : 0 < a i ^ 2 := (hb.trans_lt (hp i).2.1).trans_le (hp i).2.2
  let v := fun j => profile (a j) (synth (φ j) (f j))
  let F := fun j => synth (4*φ j) (R gaunt (a j) (f j) (φ j))
  refine ⟨φ,v,F,hφ,fun j => ⟨synth_mem _ _, realizes_series _ _ (ha j), (hp j).2.1,
    (hp j).2.2.trans (profile_floor _ (smooth_synth _ _))⟩, ?_⟩
  have e (j : ℕ) : coefficient (F j) = R gaunt (a j) (f j) (φ j) :=
    coefficient_R (synth_R _ _ _)
  simp_rw [e]
  exact ht (fun i => series_floor _ _ (ha i))

end Spectral.Series
end ProofAtlas.Nirenberg
