module

public import ProofAtlas.LiebOxford.FixedPadding
public import ProofAtlas.LiebOxford.Sharp

/-!
# Theorem 1.2 of the Lieb–Oxford manuscript

The cost of stopping at mean M bounds the gap between the least universal
constant and the least constant for exactly 3M particles.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

theorem theorem_1_2 (M : ℕ) (hM : 1 ≤ M) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt (3*M) c} Λ ∧
      0 ≤ sharp - Λ ∧ sharp - Λ ≤ 5 * (M:ℝ) ^ (-(1/3:ℝ)) := by
  have hM' : 0 < M := hM
  obtain ⟨Λ, hΛ⟩ := least_validAt (N := 3*M) (by positivity)
  have hv : ValidAt (3*M) Λ := hΛ.1
  have hs : ValidConstant sharp := sharp_least.1
  have hu := local_to_global (M:ℝ) (by positivity) Λ (hv.local_bound hM')
  refine ⟨Λ, hΛ, sub_nonneg.mpr (hΛ.2 (hs.at_number (by positivity))), ?_⟩
  linarith [sharp_least.2 hu]

end ProofAtlas.LiebOxford
