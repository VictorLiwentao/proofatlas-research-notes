module

public import ProofAtlas.LiebOxford.Effective
public import ProofAtlas.LiebOxford.Prescription

/-!
# The truncation rule and the prescribed sharpness witnesses
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open Filter Topology

theorem sharp_series :
    Summable (fun n : ℕ => |(b (n+2) : ℝ) - b (n+1)|) ∧
    sharp = (b 1 : ℝ) + ∑' n : ℕ, ((b (n+2) : ℝ) - b (n+1)) := by
  obtain ⟨C, hC, _, hs, he⟩ := effective_formula
  have h : C = sharp := hC.unique sharp_least
  exact ⟨hs, by rw [he.tsum_eq, h]; ring⟩

theorem truncation_error (p : ℕ) :
    0 < sharp - (b (p+4) : ℝ) ∧ sharp - (b (p+4) : ℝ) < 1 / (2:ℝ)^p :=
  effective_formula.truncation p

/-- Every strictly smaller candidate fails for an actual prescribed law. -/
theorem prescribed_violation {c : ℝ} (hc : c < sharp) :
    ∃ n : ℕ, 1 ≤ n ∧ (level n).witnessLaw.indirectEnergy <
      -c * (densityMoment (level n).witnessLaw.ρ).toReal := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨p, hp⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hc))).exists
  change (1/2 : ℝ)^p < sharp - c at hp
  rw [one_div, inv_pow, ← one_div] at hp
  have hh : c < (b (p+4):ℝ) := by linarith [(truncation_error p).2]
  refine ⟨p+4, by omega, ((level (p+4)).witnessLaw_strict).trans_le ?_⟩
  exact mul_le_mul_of_nonneg_right (neg_le_neg hh.le) ENNReal.toReal_nonneg

end ProofAtlas.LiebOxford
