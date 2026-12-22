import ProofAtlas.LiebOxford.Transfer
import ProofAtlas.Nirenberg.Geometry
import ProofAtlas.FPP.Row
import ProofAtlas.LiebOxford.Budget
import ProofAtlas.LiebOxford.Moments

/-! Fixed checkpoint statements. Each has a checked proof so that the challenge
itself also builds without introducing axioms or holes. -/

open MeasureTheory
namespace ProofAtlas.Checkpoints

theorem localization {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}
    [IsFiniteMeasure μ] {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hn : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ μ)
    (hI : Integrable (fun x => ρ x ^ (4/3 : ℝ)) μ)
    (hv : μ.real Set.univ ≤ 4 * Real.pi / 3 * r^3) (hm : M ≤ ∫ x, ρ x ∂μ) :
    6 * (∫ x, ρ x ∂μ) / (5*r) ≤
      (∫ x, LiebOxford.budget M r (ρ x) ∂μ) - ∫ x, LiebOxford.budget M (r/2) (ρ x) ∂μ :=
  LiebOxford.budget_drop hM hr hn hρ hI hv hm

theorem momentEstimate {ι : Type*} [Fintype ι]
    {f : ι → ℚ} (hf : ∀ i, 0 ≤ f i) {u : ι} (hu : 0 < f u)
    {a q : ℕ} (ha : 1 < a) (hq : 0 < q)
    (hcard : Fintype.card ι ≤ 2 ^ q) (i : ι) :
    f i * (1 - 1 / a) ≤ LiebOxford.moment f (a * q) :=
  LiebOxford.score_loss hf hu ha hq hcard i

open Nirenberg in
theorem curvature {u : Sphere → ℝ} (hu : Smooth u) (c : Bool) (p : Plane) :
    gauss (density (u ∘ chart c)) p =
      Real.exp (-(2 * u (chart c p))) * (1 - lap (u ∘ chart c) p) :=
  gauss_density hu c p

theorem radialMinimum {V : Type*} [Fintype V] [Nonempty V] {n : ℚ}
    (hn : 0 < n) (L U : V → ℚ) (g : V → ℝ) :
    IsLeast (FPP.scaleCost n L U g '' Set.Ici 0) (FPP.rowValue n L U g) :=
  FPP.rowValue_isLeast hn L U g

theorem transfer {E ι κ : Type*} [MetricSpace E]
    (s : Finset ι) (t : Finset κ) (x : ι → E) (y : κ → E)
    (hs : 1 < s.card) (h : 3 * t.card < s.card) (hx : Set.InjOn x s) :
    ∃ i ∈ s, (∀ k ∈ t, x i ≠ y k) ∧
      ∑ k ∈ t, (dist (x i) (y k))⁻¹ < ∑ j ∈ s, (dist (x i) (x j))⁻¹ :=
  LiebOxford.Transfer.exists_improving_move s t x y hs h hx

end ProofAtlas.Checkpoints
