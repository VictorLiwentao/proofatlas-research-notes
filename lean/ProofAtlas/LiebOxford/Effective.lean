module

public import ProofAtlas.LiebOxford.Stopping
public import ProofAtlas.LiebOxford.EncodeLocal
public import ProofAtlas.LiebOxford.Fixed

/-!
# The effective Lieb–Oxford formula

The uniform upper bound uses localization twice. At mass one the local
direct estimate gives a universal constant 8. This bounds the error due
to rounding in the second application, at the mass cap determined by n.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

theorem valid_eight : ValidConstant 8 := by
  have h := local_to_global 1 (by norm_num) 3 crude_local
  norm_num at h
  exact h

theorem universal_bound (n : ℕ) (hn : 1 ≤ n) : ValidConstant ((b n : ℝ) + 12 / 2^n) := by
  have ht : (0 : ℝ) < (level n).t := by exact_mod_cast (level n).ht
  have h := local_to_global (((level n).t : ℝ)^3) (by positivity) _ (encode_local valid_eight n hn)
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul ht.le,
    show ((↑(3:ℕ) : ℝ) * (1/3)) = 1 by norm_num, Real.rpow_one,
    ← div_eq_mul_inv, add_assoc, ← add_div] at h
  have he : ((level n).t : ℝ) = 2^n := by change ((2^n:ℕ) : ℝ) = _; push_cast; rfl
  rw [he] at h
  norm_num at h
  exact h

theorem sharp_least : IsLeast {c | ValidConstant c} sharp := sharp_isLeast valid_eight

theorem effective_formula : EffectiveFormula := effective_of_upper universal_bound

/-- The intermediate fixed-particle constant is also a genuine least
constant. The lower inequality is strict because of the finite witness. -/
theorem sandwich (n : ℕ) (hn : 1 ≤ n) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt (3 * 2^(3*n)) c} Λ ∧
      (b n : ℝ) < Λ ∧ Λ ≤ sharp ∧ sharp ≤ (b n : ℝ) + 12 / 2^n := by
  obtain ⟨L, hL⟩ := fixed_particle_witness n
  obtain ⟨Λ, hΛ⟩ := least_validAt_of_law (by positivity) L
  have h : ValidAt (3 * 2^(3*n)) Λ := hΛ.1
  have hs : ValidConstant sharp := sharp_least.1
  exact ⟨Λ, hΛ, neg_lt_neg_iff.mp (lt_of_mul_lt_mul_right
    ((h L).trans_lt hL) (L.moment_pos (by positivity)).le),
    hΛ.2 (hs.at_number (by positivity)), sharp_least.2 (universal_bound n hn)⟩

end ProofAtlas.LiebOxford
