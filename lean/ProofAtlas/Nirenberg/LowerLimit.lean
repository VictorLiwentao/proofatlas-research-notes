module

public import ProofAtlas.Nirenberg.Projection
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # The lower asymptotic estimate for arrays of triple products -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Series

open Harmonic Product Filter Topology

def score (G : Triple) (K : Coeff) (n : ℕ) : ℝ :=
  max 0 ((table G K n).rho n)

theorem harmonic_div :
    Tendsto (fun n => Coherent.harmonic n / (n:ℝ)) atTop (𝓝 0) := by
  have hl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add hl.cesaro
  simpa only [Coherent.harmonic, one_div, div_eq_inv_mul, add_zero, mul_add, mul_one] using h

def lowerValue (a D H : ℝ) (n : ℕ) : ℝ :=
  (1 - 1/(n:ℝ)) * a^2 -
    253 * (1 + H) * (D+5)^3 * (D + 2 * Coherent.harmonic n) / n

theorem lowerValue_tendsto (a D H : ℝ) :
    Tendsto (lowerValue a D H) atTop (𝓝 (a^2)) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := (h.const_sub 1).mul_const (a^2)
  have h₂ := ((h.const_mul D).add (harmonic_div.const_mul 2)).const_mul
    (253 * (1+H) * (D+5)^3)
  have h' := h₁.sub h₂
  simp only [sub_zero, one_mul, mul_zero, add_zero] at h'
  apply h'.congr
  intro n
  unfold lowerValue
  ring

variable {G : Triple} {K f : Coeff} {P C : ℝ}

theorem lowerValue_le (hG : Supported G) (a : ℝ) (hf : H2Bound f C)
    (hp : ∀ᶠ m in atTop, products G m ≤ P) (hK : Tendsto (R G a f) atTop (𝓝 K)) :
    ∀ᶠ n in atTop,
      lowerValue a (1+a^2+C) (216*P + 2*(4*P*(2*(a^2+C))^3*C)) n ≤
        (table G K n).rho n := by
  have hC := hf.nonneg
  have hD : 1 ≤ 1+a^2+C := by linarith [sq_nonneg a]
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4096, ht.eventually (eventually_ge_atTop (2*(1+a^2+C))),
      hp] with n hn hDn hp'
  have hn' : 0 < n := by omega
  have hμ : size (Coherent.strongWeight n) (translation a f n) ≤ 1+a^2+C := by
    rw [translation_strong _ _ hn']
    linarith [hf (modes n)]
  have h := (table G K n).lower_via_products (translation a f n) hn
    (fun j => eigen_nonneg (incl j)) (fun j => eigen_nonneg (incl j)) hD hDn hμ
  rw [translation_a _ _ hn', products_eq] at h
  refine le_trans ?_ h
  have herr := center_rate hG a hf hp hK hn'
  have hb := (le_div_iff₀' (by positivity : (0:ℝ) < (n:ℝ)^2)).mp herr
  have hh : 0 ≤ Coherent.harmonic n := by
    unfold Coherent.harmonic
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => by positivity)
  unfold lowerValue
  rw [mul_assoc 2 ((n:ℝ)^2)]
  gcongr

/-- For a fixed H² profile and a triangular array of products whose three
multiplication norms have bounded product, the coefficient limit exists.
The shifted largest eigenvalues eventually exceed every strict scalar floor. -/
theorem profile_lower (hG : Supported G) (a : ℝ) (hf : H2Bound f C)
    (hp : ∀ᶠ m in atTop, products G m ≤ P) :
    ∃ K : Coeff, Tendsto (R G a f) atTop (𝓝 K) ∧
      ∀ b < a^2, ∀ᶠ n in atTop, b < (table G K n).rho n := by
  obtain ⟨K,hK⟩ := curvature_converges hG a hf hp
  refine ⟨K, hK, fun b hb => ?_⟩
  have h := lowerValue_le hG a hf hp hK
  have ht := lowerValue_tendsto a (1+a^2+C) (216*P + 2*(4*P*(2*(a^2+C))^3*C))
  filter_upwards [h, ht.eventually_const_lt hb] with n hn hn'
  exact hn'.trans_le hn

end ProofAtlas.Nirenberg.Spectral.Series
