module

public import ProofAtlas.Nirenberg.Exact
public import ProofAtlas.Nirenberg.Negative

/-! # Corollary 6.2, sharpness of the negative Sobolev topology -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation

variable {b s : ℝ} {K : Sphere → ℝ}

/-- A single linear bound valid at every cutoff, including zero. -/
theorem all_linear_matches (hK : Smooth K) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ F v, Match K b L F v ∧ roundNorm F ≤ C * (L + 1) :=
  LinearMatches.all_linear_matches (linear_matches hK hb)

theorem closure_gt_one (hb : 0 < b) (hs : 1 < s) :
    closure (atFloor (zero_le_one.trans hs.le) b) = Set.univ :=
  dense_of_linear_matches hs (fun _ hK => linear_matches hK hb)

/-- The strong H⁻¹ closure on smooth targets and the strong H⁻ˢ closure
on all targets for s > 1, at the same prescribed positive floor. -/
theorem sharp_topology (hb : 0 < b) :
    (∀ K, ∀ hK : Smooth K, negative zero_le_one hK ∈ closure (atFloor zero_le_one b) ↔
      ∃ v, Solves K v ∧ ∀ q, b ≤ v q) ∧
    (∀ s, ∀ hs : 1 < s, closure (atFloor (zero_le_one.trans hs.le) b) = Set.univ) :=
  ⟨fun _ hK => closure_one hK hb,fun _ hs => closure_gt_one hb hs⟩

end ProofAtlas.Nirenberg.Interpolation
