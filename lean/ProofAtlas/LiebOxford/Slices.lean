module

public import ProofAtlas.LiebOxford.Problem
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Cylindrical coordinates in three dimensions

Orient the first axis toward a given point. The area in each transverse
slice is ordinary two-dimensional Lebesgue measure.
-/

@[expose] public noncomputable section

open MeasureTheory WithLp
open scoped RealInnerProductSpace

namespace ProofAtlas.LiebOxford

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def stack (z : ℝ × Plane) : Point :=
  toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    (z.1, ofLp z.2))

theorem stack_preserving : MeasurePreserving stack volume volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.comp
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))))

theorem stack_norm_sq (t : ℝ) (y : Plane) :
    ‖stack (t,y)‖^2 = t^2 + ‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [stack, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Real.norm_eq_abs, sq_abs]

theorem stack_dist_sq (c t : ℝ) (y : Plane) :
    dist (stack (t,y)) (stack (c,0)) ^ 2 = (t-c)^2 + ‖y‖^2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [stack, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Real.dist_eq, Real.norm_eq_abs, sq_abs]

def align (x : Point) : Point ≃ₗᵢ[ℝ] Point :=
  (ℝ ∙ (stack (‖x‖,0) - x))ᗮ.reflection

theorem align_stack (x : Point) : align x (stack (‖x‖,0)) = x := by
  apply Submodule.reflection_sub
  have h := stack_norm_sq ‖x‖ 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  nlinarith [norm_nonneg (stack (‖x‖,0)), norm_nonneg x]

def slice (x : Point) : ℝ × Plane → Point := (align x) ∘ stack

theorem slice_preserving (x : Point) : MeasurePreserving (slice x) volume volume :=
  (align x).measurePreserving.comp stack_preserving

theorem slice_norm_sq (x : Point) (t : ℝ) (y : Plane) :
    ‖slice x (t,y)‖^2 = t^2 + ‖y‖^2 := by
  rw [slice, Function.comp_apply, LinearIsometryEquiv.norm_map, stack_norm_sq]

theorem slice_dist_sq (x : Point) (t : ℝ) (y : Plane) :
    dist (slice x (t,y)) x ^ 2 = (t - ‖x‖)^2 + ‖y‖^2 := by
  have h := (align x).dist_map (stack (t,y)) (stack (‖x‖,0))
  rw [align_stack] at h
  rw [slice, Function.comp_apply, h, stack_dist_sq]

end ProofAtlas.LiebOxford
