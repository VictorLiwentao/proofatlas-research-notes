module

public import ProofAtlas.Nirenberg.LogEnergy

/-! # Noncollapse and bounded logarithmic energy under H⁻¹ perturbations -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg

open Surface Harmonic Filter Topology

/-- The hypotheses on the sequence in Proposition 2.2. -/
structure Family (K : Sphere → ℝ) (F u : ℕ → Sphere → ℝ) (b : ℝ) : Prop where
  target : Smooth K
  smooth : ∀ n, Smooth (F n)
  realizes : ∀ n, Realizes (F n) (u n)
  pos : 0 < b
  floor : ∀ n s, b ≤ reciprocal (u n) s
  residual : Tendsto (fun n => dualSq (coefficient (F n) - coefficient K)) atTop (𝓝 0)

namespace Family
variable {K : Sphere → ℝ} {F u : ℕ → Sphere → ℝ} {b : ℝ}

theorem log_smooth (h : Family K F u b) (n : ℕ) : Smooth (u n) := (h.realizes n).1

theorem ratio_smooth (h : Family K F u b) (n : ℕ) : Smooth (areaRatio (u n)) :=
  smooth_areaRatio (h.log_smooth n)

theorem ratio_bound (h : Family K F u b) (n : ℕ) (s : Sphere) : areaRatio (u n) s ≤ 1 / b^2 :=
  areaRatio_le h.pos (h.floor n) s

theorem residual_bound (h : Family K F u b) (n : ℕ) :
    DualBound (coefficient (F n) - coefficient K) (dualSq (coefficient (F n) - coefficient K)) := by
  rw [← coefficient_sub (h.smooth n) h.target]
  exact (bessel_dual (show Smooth (F n - K) from (h.smooth n).sub h.target)).sharp

theorem dual_bounded (h : Family K F u b) :
    ∃ J, 0 ≤ J ∧ ∀ n, dualSq (coefficient (F n)) ≤ J := by
  obtain ⟨C,hC⟩ := h.residual.bddAbove_range
  have hm (n : ℕ) : dualSq (coefficient (F n) - coefficient K) ≤ C :=
    hC (Set.mem_range_self n)
  have hC0 := (h.residual_bound 0).nonneg.trans (hm 0)
  have hp := pairing_nonneg K
  refine ⟨2*C + 2*pairing K K, by positivity, fun n => ?_⟩
  have hb := (h.residual_bound n).add (bessel_dual h.target)
  rw [sub_add_cancel] at hb
  exact (hb.summable.tsum_le_of_sum_le hb).trans (by linarith [hm n])

theorem ratio_energy (h : Family K F u b) :
    ∃ E, 0 ≤ E ∧ ∀ n, energy (areaRatio (u n)) ≤ E := by
  obtain ⟨J,hJ,hb⟩ := h.dual_bounded
  have hb0 := h.pos
  refine ⟨9*J / b^8, by positivity, fun n => ?_⟩
  rw [le_div_iff₀' (by positivity)]
  exact (apriori (h.smooth n) (h.realizes n) h.pos.le (h.floor n)).2.trans
    (mul_le_mul_of_nonneg_left (hb n) (by norm_num))

theorem noncollapse (h : Family K F u b) :
    ∀ᶠ n in atTop, 1/2 ≤ pairing K (areaRatio (u n)) := by
  obtain ⟨E,_,he⟩ := h.ratio_energy
  have ht := h.residual.mul_const E
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with n hn
  have hh := pairing_energy_all (show Smooth (F n - K) from (h.smooth n).sub h.target)
    (h.ratio_smooth n)
  rw [coefficient_sub (h.smooth n) h.target, pairing_comm, pairing_sub (h.ratio_smooth n)
    (h.smooth n) h.target, pairing_comm _ (F n), pairing_comm _ K,
    mean_test (h.smooth n) (h.realizes n)] at hh
  have h' := hh.trans (mul_le_mul_of_nonneg_left (he n) (h.residual_bound n).nonneg)
  nlinarith

theorem log_energy (h : Family K F u b) :
    ∃ E, 0 ≤ E ∧ ∀ n, energy (u n) ≤ E := by
  obtain ⟨J,hJ,hb⟩ := h.dual_bounded
  obtain ⟨E,_,he⟩ := log_energy_bound (1/b^2) J hJ h.target
  have ht : IsBoundedUnder (· ≤ ·) atTop (fun n => energy (u n)) := by
    refine ⟨E, ?_⟩
    exact h.noncollapse.mono fun n hn => he (F n) (u n) (h.smooth n) (h.realizes n)
      (hb n) (h.ratio_bound n) hn
  obtain ⟨D,hD⟩ := ht.bddAbove_range
  exact ⟨D, (energy_nonneg (u 0)).trans (hD (Set.mem_range_self 0)),
    fun n => hD (Set.mem_range_self n)⟩

theorem log_rellich (h : Family K F u b) :
    ∃ f : Coeff, ∃ φ : ℕ → ℕ, ∃ E : ℝ, StrictMono φ ∧ H1Bound f E ∧
      (∀ n, H1Bound (coefficient (u n)) E) ∧
      Tendsto (fun n => coefficient (u (φ n))) atTop (𝓝 f) ∧
      Tendsto (fun n => ∑' i, (coefficient (u (φ n)) i - f i)^2) atTop (𝓝 0) := by
  obtain ⟨E,_,he⟩ := h.log_energy
  have hu (n : ℕ) : H1Bound (coefficient (u n)) E :=
    fun s => (bessel (h.log_smooth n) s).trans (he n)
  obtain ⟨f,φ,hφ,hf,ht,hd⟩ := rellich hu
  exact ⟨f,φ,E,hφ,hf,hu,ht,hd⟩

theorem subseq (h : Family K F u b) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Family K (F ∘ φ) (u ∘ φ) b :=
  ⟨h.target, fun n => h.smooth (φ n), fun n => h.realizes (φ n), h.pos, fun n => h.floor (φ n),
    h.residual.comp hφ.tendsto_atTop⟩

end Family
end ProofAtlas.Nirenberg
