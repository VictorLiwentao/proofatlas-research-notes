module

public import ProofAtlas.FPP.Sharpness
public import ProofAtlas.FPP.AlmostUpper
public import ProofAtlas.FPP.ShapeInclusions

/-! # The norm and limiting shape of every admissible law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProofAtlas.FPP.Lattice

theorem unitLaw_subcritical (ν : AdmissibleLaw) :
    (unitLaw ν).val {0} < bondThreshold := by
  rw [unitLaw, normalize_zero_mass]
  exact ν.property.2

theorem lawTime_coercive (ν : AdmissibleLaw) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Plane, c * ‖x‖ ≤ lawTime ν x := by
  have hp : 0 < (momentScale ν.val : ℝ) := NNReal.coe_pos.mpr
    (momentScale_pos ν.property.1 (ν.property.2.trans_le bondThreshold_le_one))
  refine ⟨_, mul_pos hp (positive_of_subcritical _ (unitLaw_subcritical ν)), fun x ↦ ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (planeTime_lower _ _) hp.le

theorem lawTime_pos (ν : AdmissibleLaw) {x : Plane} (hx : x ≠ 0) : 0 < lawTime ν x := by
  obtain ⟨c,hc,h⟩ := lawTime_coercive ν
  exact (mul_pos hc (norm_pos_iff.mpr hx)).trans_le (h x)

theorem lawTime_eq_zero_iff (ν : AdmissibleLaw) (x : Plane) : lawTime ν x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ by_contra fun hx ↦ (lawTime_pos ν hx).ne' h, ?_⟩
  rintro rfl
  exact lawTime_zero ν

theorem lawTime_add_le (ν : AdmissibleLaw) (x y : Plane) :
    lawTime ν (x+y) ≤ lawTime ν x + lawTime ν y := by
  unfold lawTime
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (planeTime_add_le _ _ _) (NNReal.coe_nonneg _)

/-- Every admissible law induces a genuine real vector-space norm. -/
theorem lawTime_isNorm (ν : AdmissibleLaw) :
    letI : Norm Plane := ⟨lawTime ν⟩
    NormedSpace.Core ℝ Plane := by
  let _ : Norm Plane := ⟨lawTime ν⟩
  exact {
    norm_nonneg := lawTime_nonneg ν
    norm_smul := fun a x ↦ by rw [Real.norm_eq_abs]; exact lawTime_smul ν x a
    norm_triangle := lawTime_add_le ν
    norm_eq_zero_iff := lawTime_eq_zero_iff ν }

theorem limitShape_compact (ν : AdmissibleLaw) : IsCompact (limitShape ν) := by
  obtain ⟨c,hc,h⟩ := lawTime_coercive ν
  refine (isCompact_closedBall (0 : Plane) (1/c)).of_isClosed_subset
    (isClosed_le (lawTime_continuous ν) continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]
  exact (h x).trans hx

theorem limitShape_convex (ν : AdmissibleLaw) : Convex ℝ (limitShape ν) := by
  intro x hx y hy a b ha hb hab
  refine (lawTime_add_le ν _ _).trans ?_
  rw [lawTime_smul, lawTime_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_of_le_one_right ha hx) (mul_le_of_le_one_right hb hy)).trans_eq hab

theorem ae_limitShape (ν : AdmissibleLaw) :
    ∀ᵐ w ∂field ν.val, ShapeInclusions (limitShape ν) w :=
  (normalized_limit.shape_iff ν (limitShape_compact ν)).mpr rfl

/-- Existence and uniqueness among all compact bodies with no symmetry or
regularity required of a second candidate. -/
theorem exists_unique_limitShape (ν : AdmissibleLaw) :
    ∃! K : Set Plane, IsCompact K ∧ ∀ᵐ w ∂field ν.val, ShapeInclusions K w := by
  refine ⟨limitShape ν, ⟨limitShape_compact ν, ae_limitShape ν⟩, ?_⟩
  exact fun _ h ↦ ((normalized_limit.shape_iff ν h.1).mp h.2).symm

end ProofAtlas.FPP.Lattice
