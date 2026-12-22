module

public import ProofAtlas.LiebOxford.Budget

/-!
# Adaptive splitting on a measure space

The parent has measure μ. A measurable relation E records whether a point
belongs to a child. Integrating the child parameters against ν counts each
point once. No assumption that ν is a probability measure is needed.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProofAtlas.LiebOxford

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {E : Set (Y × X)}

/-- A unit-weight family of restrictions preserves total integrals. -/
theorem integrate_children [SFinite μ] [SFinite ν]
    (hE : MeasurableSet E) (hcover : ∀ x, ν {y | (y,x) ∈ E} = 1)
    {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun y => ∫ x in {x | (y,x) ∈ E}, f x ∂μ) ν ∧
    (∫ y, ∫ x in {x | (y,x) ∈ E}, f x ∂μ ∂ν) = ∫ x, f x ∂μ := by
  let F := E.indicator (fun p : Y × X => f p.2)
  have hc (x : X) : MeasurableSet {y | (y,x) ∈ E} := hE.preimage measurable_prodMk_right
  have heq (x : X) : (fun y => F (y,x)) =
      Set.indicator {y | (y,x) ∈ E} (fun _ => f x) := by
    ext y
    by_cases h : (y,x) ∈ E <;> simp [F, h]
  have hF : Integrable F (ν.prod μ) := by
    refine (integrable_prod_iff' (hf.aestronglyMeasurable.comp_snd.indicator hE)).mpr ⟨?_, ?_⟩
    · apply Eventually.of_forall
      intro x
      change Integrable (fun y => F (y,x)) ν
      rw [heq, integrable_indicator_iff (hc x)]
      exact integrableOn_const (by rw [hcover]; simp)
    · refine hf.norm.congr (Eventually.of_forall fun x => ?_)
      change ‖f x‖ = ∫ y, ‖F (y,x)‖ ∂ν
      simp_rw [congrFun (heq x) _, norm_indicator_eq_indicator_norm]
      rw [integral_indicator (hc x), setIntegral_const]
      simp [Measure.real, hcover]
  have hchild : (fun y => ∫ x in {x | (y,x) ∈ E}, f x ∂μ) =
      (fun y => ∫ x, F (y,x) ∂μ) := by
    funext y
    have hc' : MeasurableSet {x | (y,x) ∈ E} := hE.preimage measurable_prodMk_left
    rw [← integral_indicator hc']
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases h : (y,x) ∈ E <;> simp [F, h]
  rw [hchild]
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [← integral_prod F hF, integral_prod_symm F hF]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (∫ y, F (y,x) ∂ν) = f x
  rw [heq, integral_indicator (hc x), setIntegral_const]
  simp [Measure.real, hcover]

/-- Deterministic budget drop after averaging over all children of an active
node. A child can use any positive radius at most half the parent radius. -/
theorem averaged_budget_drop [IsFiniteMeasure μ] [SFinite ν]
    {M r : ℝ} {ρ : X → ℝ} (hM : 0 < M) (hr : 0 < r)
    (hn : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ μ)
    (hI : Integrable (fun x => ρ x ^ (4/3 : ℝ)) μ)
    (hv : μ.real Set.univ ≤ 4 * Real.pi / 3 * r^3) (hm : M ≤ ∫ x, ρ x ∂μ)
    (hE : MeasurableSet E) (hcover : ∀ x, ν {y | (y,x) ∈ E} = 1)
    (s : Y → ℝ) (hs : ∀ y, 0 < s y ∧ s y ≤ r/2) :
    6 * (∫ x, ρ x ∂μ) / (5*r) ≤ (∫ x, budget M r (ρ x) ∂μ) -
      ∫ y, ∫ x in {x | (y,x) ∈ E}, budget M (s y) (ρ x) ∂μ ∂ν := by
  refine (budget_drop hM hr hn hρ hI hv hm).trans (sub_le_sub_left ?_ _)
  obtain ⟨hi, he⟩ := integrate_children hE hcover (budget_integrable M (r/2) hρ hI)
  rw [← he]
  apply integral_mono_of_nonneg _ hi
  · exact Eventually.of_forall fun y => setIntegral_mono
      (budget_integrable M (s y) hρ hI).integrableOn
      (budget_integrable M (r/2) hρ hI).integrableOn
      (fun x => budget_mono_radius (hs y).1 (hs y).2 (hn x))
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => le_max_right _ _

/-- A single finite depth suffices for all branches. Absolute continuity
of the integral suffices here, even without the 4/3 moment. -/
theorem uniform_depth {ρ : X → ℝ} (hρ : Integrable ρ μ) {M : ℝ} (hM : 0 < M) (V : ℝ) :
    ∃ j : ℕ, ∀ A : Set X, μ A ≤ ENNReal.ofReal (V * (1/8 : ℝ)^j) →
      (∫ x in A, ρ x ∂μ) ≤ M := by
  by_contra! h
  choose A hA hbad using h
  have hzero : Tendsto (fun j : ℕ => ENNReal.ofReal (V * (1/8 : ℝ)^j)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
        (by norm_num : (1:ℝ)/8 < 1)).const_mul V)
  have hs : Tendsto (μ ∘ A) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ => zero_le) hA
  exact hM.not_ge (ge_of_tendsto' (hρ.tendsto_setIntegral_nhds_zero hs) (fun j => (hbad j).le))

end ProofAtlas.LiebOxford
