module

public import ProofAtlas.LiebOxford.Realization
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Passage from finite energy certificates to the exact least constant

The lower certificates are the actual finite-particle laws. Only the
uniform upper estimates are needed to obtain absolute convergence and
the exact sharpness claim.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Filter Topology

theorem ValidConstant.above_b {C : ℝ} (hc : ValidConstant C) (n : ℕ) :
    (b n : ℝ) < C := by
  obtain ⟨L, hL⟩ := fixed_particle_witness n
  have h := (hc _ (by positivity) L).trans_lt hL
  exact neg_lt_neg_iff.mp (lt_of_mul_lt_mul_right h (L.moment_pos (by positivity)).le)

theorem ValidConstant.pos {C : ℝ} (hc : ValidConstant C) : 0 < C :=
  lt_trans (by exact_mod_cast b_pos 1) (hc.above_b 1)

theorem ValidConstant.mono {C D : ℝ} (hc : ValidConstant C) (hle : C ≤ D) :
    ValidConstant D := by
  intro N hN L
  exact (mul_le_mul_of_nonneg_right (neg_le_neg hle) ENNReal.toReal_nonneg).trans (hc N hN L)

/-- The exact least bound, with existence provided separately. -/
def sharp : ℝ := sInf {c | ValidConstant c}

theorem sharp_isLeast {C : ℝ} (hc : ValidConstant C) : IsLeast {c | ValidConstant c} sharp := by
  have hne : {c | ValidConstant c}.Nonempty := ⟨C, hc⟩
  have hb : BddBelow {c | ValidConstant c} := ⟨0, fun _ h => (ValidConstant.pos h).le⟩
  refine ⟨?_, fun _ h => csInf_le hb h⟩
  intro N hN L
  have hm := L.moment_pos hN
  have hlow : -L.indirectEnergy / (densityMoment L.ρ).toReal ≤ sharp := by
    apply le_csInf hne
    intro c h
    rw [div_le_iff₀ hm]
    have hc : ValidConstant c := h
    linarith [hc _ hN L]
  rw [div_le_iff₀ hm] at hlow
  linarith

private theorem series_limit (C : ℝ)
    (hs : ∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ C ∧ C ≤ (b n : ℝ) + 12 / 2^n) :
    Summable (fun n : ℕ => |(b (n+2) : ℝ) - b (n+1)|) ∧
    HasSum (fun n : ℕ => (b (n+2) : ℝ) - b (n+1)) (C - b 1) := by
  have he (n : ℕ) : (12 : ℝ) / 2^(n+1) = 6 * (1/2 : ℝ)^n := by
    rw [pow_succ, one_div, inv_pow]
    ring
  have h (n : ℕ) : (b (n+1) : ℝ) ≤ C ∧ C ≤ (b (n+1) : ℝ) + 6 * (1/2 : ℝ)^n := by
    rw [← he]
    exact hs _ (by omega)
  have hsum : Summable (fun n : ℕ => |(b (n+2) : ℝ) - b (n+1)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 6)
    intro n
    obtain ⟨h₁, h₂⟩ := h n
    obtain ⟨h₃, h₄⟩ := h (n+1)
    rw [pow_succ] at h₄
    exact abs_le.mpr ⟨by linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n], by linarith⟩
  refine ⟨hsum, (hasSum_iff_tendsto_nat_of_summable_norm (by
    simpa only [Real.norm_eq_abs] using hsum)).mpr ?_⟩
  have ht : Tendsto (fun n : ℕ => C - 6 * (1/2 : ℝ)^n) atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds (x := C)).sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (6:ℝ))
  have hlim : Tendsto (fun n : ℕ => (b (n+1) : ℝ)) atTop (𝓝 C) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => by linarith [(h n).2]) (fun n => (h n).1)
  change Tendsto (fun n => ∑ i ∈ Finset.range n, ((b (i+1+1) : ℝ) - b (i+1))) _ _
  simp_rw [Finset.sum_range_sub (fun i => (b (i+1) : ℝ))]
  exact hlim.sub_const _

/-- Full reduction to the universal finite upper certificates. -/
theorem effective_of_upper (h : ∀ n : ℕ, 1 ≤ n →
    ValidConstant ((b n : ℝ) + 12 / 2^n)) : EffectiveFormula := by
  have hl := sharp_isLeast (h 1 le_rfl)
  have hc : ValidConstant sharp := hl.1
  have hs (n : ℕ) (hn : 1 ≤ n) : (b n : ℝ) ≤ sharp ∧ sharp ≤ (b n : ℝ) + 12 / 2^n :=
    ⟨(hc.above_b n).le, hl.2 (h n hn)⟩
  exact ⟨sharp, hl, fun n hn => ⟨(hs n hn).1, (hs n hn).2, fixed_particle_witness n⟩,
    series_limit sharp hs⟩

theorem effective_iff_upper :
    EffectiveFormula ↔ ∀ n : ℕ, 1 ≤ n → ValidConstant ((b n : ℝ) + 12 / 2^n) := by
  refine ⟨?_, effective_of_upper⟩
  rintro ⟨C, hC, hb, -⟩ n hn
  exact ValidConstant.mono hC.1 (hb n hn).2.1

end ProofAtlas.LiebOxford
