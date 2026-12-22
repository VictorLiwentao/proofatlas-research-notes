module

public import ProofAtlas.Nirenberg.Main
public import ProofAtlas.Nirenberg.ProfileRate
public import ProofAtlas.Nirenberg.FloorSize

/-!
# Theorem 5.1, finite obstructions at a prescribed reciprocal floor

For each rational t in (0,b), every large enough level must pass.
The permissible size C is computed from b, B, t alone. Failure at a
single level obstructs every target with those low coefficients under
the same L² bound.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg
open Filter Topology Surface Harmonic Spectral Spectral.Series

variable {K F : Sphere → ℝ} {b B t : ℝ} {n : ℕ}

theorem test_threshold (hK : Smooth K) (hb : 0 < b)
    (hB : max 1 (Real.sqrt (pairing K K)) ≤ B) (hβ : b ≤ beta K)
    (ht : 0 < t) (htb : t < b) (hn : 64 * testC b B t ^ 2 ≤ n) :
    t - 10^21 * testC b B t ^ 8 * Coherent.harmonic n / n ≤ spectralScore K n := by
  obtain ⟨hB₁,hB₂⟩ := max_le_iff.mp hB
  have hB' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hB₂ 2
  rw [Real.sq_sqrt (pairing_nonneg _)] at hB'
  obtain ⟨v,hv,hm⟩ := beta_attained hK (hb.trans_le hβ)
  have hmin := hβ.trans hm.ge
  obtain ⟨w,hw,hp,he⟩ := profile_of_floor ht.le hv.1 (htb.trans_le hmin)
  have hf (s) : b ≤ reciprocal (logFactor v) s := by
    rw [hv.reciprocal_log]
    exact hmin.trans (hv.1.minimum_le s)
  have hs := profile_size hK hv.realizes hb hf hB' hB₁ ht.le htb hw hp
    (he.trans hv.reciprocal_log.symm)
  have e (c p) : R (Real.sqrt t) w c p = K (chart c p) := by
    rw [R,he]
    exact hv.2.2 c p
  have h := profile_rate hw e (testC_ge_one hb hB₁ htb) hs hn
  rw [Real.sq_sqrt ht.le] at h
  exact h

theorem test_limit (b B t : ℝ) :
    Tendsto (fun n : ℕ => t - 10^21 * testC b B t ^ 8 * Coherent.harmonic n / n)
      atTop (𝓝 t) := by
  have h := (harmonic_div.const_mul (10^21 * testC b B t ^ 8)).const_sub t
  simpa only [mul_zero, sub_zero, mul_div_assoc] using h

/-- A failed test exists, with a strict inequality. In fact for a suitable
rational t all sufficiently large levels fail. -/
theorem eventual_failed_tests (hK : Smooth K) (h : beta K < b) (B : ℝ) :
    ∃ t : ℚ, 0 < t ∧ (t : ℝ) < b ∧ ∀ᶠ n : ℕ in atTop,
      64 * testC b B t ^ 2 ≤ n ∧
      spectralScore K n < (t : ℝ) - 10^21 * testC b B t ^ 8 * Coherent.harmonic n / n := by
  obtain ⟨t,h₁,h₂⟩ := exists_rat_btwn h
  have ht : (0:ℝ) < (t:ℝ) := hK.beta_nonneg.trans_lt h₁
  refine ⟨t, by exact_mod_cast ht, h₂, ?_⟩
  have h₃ : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (h₃.eventually (eventually_ge_atTop _)).and
    ((score_tendsto hK).eventually_lt (test_limit b B t) h₁)

/-- Theorem 5.1, with normalized area and the prescribed constants. -/
theorem finite_obstructions (hK : Smooth K) (hb : 0 < b)
    (hB : max 1 (Real.sqrt (pairing K K)) ≤ B) :
    b ≤ beta K ↔
      ∀ t : ℚ, 0 < t → (t:ℝ) < b → ∀ n : ℕ, 64 * testC b B t ^ 2 ≤ n →
        (t:ℝ) - 10^21 * testC b B t ^ 8 * Coherent.harmonic n / n ≤ spectralScore K n := by
  refine ⟨fun h _ ht ht' _ hn => test_threshold hK hb hB h (by exact_mod_cast ht) ht' hn, ?_⟩
  intro h
  by_contra! h'
  obtain ⟨t,ht,ht',he⟩ := eventual_failed_tests hK h' B
  obtain ⟨n,hn,hn'⟩ := he.exists
  exact hn'.not_ge (h t ht ht' n hn)

theorem spectralScore_congr (he : ∀ i ∈ modes (4*n), coefficient K i = coefficient F i) :
    spectralScore K n = spectralScore F n := by
  have h : (coefficient K ∘ incl (n := 4*n)) = coefficient F ∘ incl := by
    ext i
    exact he _ (incl_mem i)
  unfold spectralScore score table
  rw [h]

/-- A single failure is an obstruction uniform over a full class of targets. -/
theorem obstruction_of_failure (hb : 0 < b) (ht : 0 < t) (htb : t < b)
    (hn : 64 * testC b B t ^ 2 ≤ n)
    (hf : spectralScore K n < t - 10^21 * testC b B t ^ 8 * Coherent.harmonic n / n)
    (hF : Smooth F) (hB : max 1 (Real.sqrt (pairing F F)) ≤ B)
    (he : ∀ i ∈ modes (4*n), coefficient K i = coefficient F i) :
    beta F < b := by
  rw [spectralScore_congr he] at hf
  exact lt_of_not_ge fun h => hf.not_ge (test_threshold hF hb hB h ht htb hn)

end ProofAtlas.Nirenberg
