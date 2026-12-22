module

public import ProofAtlas.LiebOxford.Original
public import ProofAtlas.LiebOxford.Truncation

/-!
# The original sharp-constant problem and Theorem 1.1

The first statement expands the probability space, symmetry, density,
energy and numerical answer. The second records the finite error bound,
the witness at each level, and optimality against all smaller constants.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory
open scoped ENNReal

theorem sharp_lieb_oxford :
    IsLeast {c : ℝ | ∀ n : ℕ, 0 < n →
      ∀ P : Measure (Fin n → EuclideanSpace ℝ (Fin 3)), IsProbabilityMeasure P →
      (∀ σ : Equiv.Perm (Fin n), P.map (fun z => z ∘ σ) = P) →
      let μ := ∑ i : Fin n, P.map (fun z => z i)
      let ρ := μ.rnDeriv volume
      let W := ∫⁻ z, ∑ i, ∑ j, if i < j then (edist (z i) (z j))⁻¹ else 0 ∂P
      let D := (∫⁻ x, ∫⁻ y, ρ x * ρ y * (edist x y)⁻¹) / 2
      let I := ∫⁻ x, ρ x ^ (4/3 : ℝ)
      μ ≪ volume → W ≠ ∞ → D ≠ ∞ → I ≠ ∞ →
        -c * I.toReal ≤ W.toReal - D.toReal}
      ((b 1 : ℝ) + ∑' n : ℕ, ((b (n+2) : ℝ) - b (n+1))) :=
  original.1

theorem theorem_1_1 :
    IsLeast {c | ValidConstant c} sharp ∧
    (∀ n : ℕ, 1 ≤ n → ∃ Λ : ℝ,
      IsLeast {c | ValidAt (3 * 2^(3*n)) c} Λ ∧
      (b n : ℝ) < Λ ∧ Λ ≤ sharp ∧ sharp ≤ (b n : ℝ) + 12 / 2^n ∧
      (level n).K = 3 * 2^(3*n) ∧
      (level n).witnessLaw.indirectEnergy <
        -(b n : ℝ) * (densityMoment (level n).witnessLaw.ρ).toReal) ∧
    Summable (fun n : ℕ => |(b (n+2) : ℝ) - b (n+1)|) ∧
    sharp = (b 1 : ℝ) + (∑' n : ℕ, ((b (n+2) : ℝ) - b (n+1))) ∧
    (∀ p : ℕ, 0 < sharp - (b (p+4) : ℝ) ∧ sharp - (b (p+4) : ℝ) < 1 / (2:ℝ)^p) ∧
    (∀ c : ℝ, c < sharp → ∃ n : ℕ, 1 ≤ n ∧ (level n).witnessLaw.indirectEnergy <
      -c * (densityMoment (level n).witnessLaw.ρ).toReal) := by
  refine ⟨sharp_least, ?_, sharp_series.1, sharp_series.2, truncation_error,
    fun _ h => prescribed_violation h⟩
  intro n hn
  obtain ⟨Λ, hΛ, hl, hm, hu⟩ := sandwich n hn
  refine ⟨Λ, hΛ, hl, hm, hu, ?_, (level n).witnessLaw_strict⟩
  change 3 * (2^n)^3 = _
  rw [Nat.mul_comm 3 n, pow_mul]

end ProofAtlas.LiebOxford
