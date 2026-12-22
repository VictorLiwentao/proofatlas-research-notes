module

public import ProofAtlas.Nirenberg.Inversion
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smoothness in the two stereographic charts

The curvature calculation uses iterated partial derivatives. They define
the same class of functions as Mathlib's infinitely Fréchet differentiable
maps on the two coordinate planes.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg

open scoped ContDiff

theorem Reg.contDiff {f : Plane → ℝ} {n : ℕ} (h : Reg n f) : ContDiff ℝ n f := by
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr h.cont
  | succ n ih =>
    have hd := h.lower (by omega : 1 ≤ n+1)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun p => (hd.fderiv p).differentiableAt, by simp, ?_⟩
    intro v
    have he : (fun p => _root_.fderiv ℝ f p v) = fun p => v.1 * D true f p + v.2 * D false f p := by
      funext p
      rw [(hd.fderiv p).fderiv]
      simp
    rw [he]
    exact (contDiff_const.mul (ih (h.deriv (Nat.lt_succ_self _) true))).add
      (contDiff_const.mul (ih (h.deriv (Nat.lt_succ_self _) false)))

def axis (a : Bool) : Plane := if a then (1,0) else (0,1)

theorem step_hasDeriv (a : Bool) (p : Plane) : HasDerivAt (step a p) (axis a) 0 := by
  cases a
  · exact (hasDerivAt_const (0:ℝ) p.1).prodMk ((hasDerivAt_id' (0:ℝ)).const_add p.2)
  exact ((hasDerivAt_id' (0:ℝ)).const_add p.1).prodMk (hasDerivAt_const (0:ℝ) p.2)

theorem axis_derivative {f : Plane → ℝ} (h : Differentiable ℝ f) (a : Bool) (p : Plane) :
    HasDerivAt (fun t => f (step a p t)) (fderiv ℝ f p (axis a)) 0 :=
  (h p).hasFDerivAt.comp_hasDerivAt_of_eq _ (step_hasDeriv a p) (step_zero a p).symm

theorem jet_contDiff {f : Plane → ℝ} (h : ContDiff ℝ ∞ f) (w : List Bool) :
    ContDiff ℝ ∞ (jet f w) := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    obtain ⟨hd,hf⟩ := contDiff_infty_iff_fderiv.mp ih
    have he : D a (jet f w) = fun p => fderiv ℝ (jet f w) p (axis a) :=
      funext fun p => (axis_derivative hd a p).deriv
    rw [jet, he]
    exact hf.clm_apply contDiff_const

theorem smooth_iff_contDiff (f : Sphere → ℝ) :
    Smooth f ↔ ∀ c : Bool, ContDiff ℝ ∞ (f ∘ chart c) := by
  refine ⟨fun hf c => contDiff_infty.mpr fun n => (hf.reg c n).contDiff, ?_⟩
  intro hf c w
  have h := jet_contDiff (hf c) w
  exact ⟨h.continuous, fun a p =>
    (axis_derivative (contDiff_infty_iff_fderiv.mp h).1 a p).differentiableAt⟩

end ProofAtlas.Nirenberg
