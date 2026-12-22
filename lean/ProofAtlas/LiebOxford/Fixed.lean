module

public import ProofAtlas.LiebOxford.Direct
public import ProofAtlas.LiebOxford.Limit

/-!
# Sharp constants at fixed particle number
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory
open scoped ENNReal

/-- Validity for all admissible symmetric laws at a fixed particle number. -/
def ValidAt (N : ℕ) (c : ℝ) : Prop :=
  ∀ L : Law N, -c * (densityMoment L.ρ).toReal ≤ L.indirectEnergy

theorem ValidConstant.at_number {c : ℝ} (h : ValidConstant c) {N : ℕ} (hN : 0 < N) :
    ValidAt N c := h N hN

theorem validAt_of_bound {N : ℕ} (hN : 0 < N) :
    ValidAt N (3 * (N : ℝ)^(2/3 : ℝ)) := fun L => L.fixed_bound hN

theorem validAt_iff {N : ℕ} (hN : 0 < N) (c : ℝ) :
    ValidAt N c ↔ ∀ L : Law N, -L.indirectEnergy / (densityMoment L.ρ).toReal ≤ c := by
  unfold ValidAt
  apply forall_congr'
  intro L
  rw [div_le_iff₀ (L.moment_pos hN), neg_mul]
  exact neg_le

theorem least_validAt_of_law {N : ℕ} (hN : 0 < N) (P : Law N) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt N c} Λ := by
  let S := {c | ValidAt N c}
  have hne : S.Nonempty := ⟨_, validAt_of_bound hN⟩
  have hb : BddBelow S := ⟨-P.indirectEnergy / (densityMoment P.ρ).toReal,
    fun c hc => (validAt_iff hN c).mp hc P⟩
  refine ⟨sInf S, (validAt_iff hN _).mpr ?_, fun _ hc => csInf_le hb hc⟩
  exact fun L => le_csInf hne fun c hc => (validAt_iff hN c).mp hc L

end ProofAtlas.LiebOxford
