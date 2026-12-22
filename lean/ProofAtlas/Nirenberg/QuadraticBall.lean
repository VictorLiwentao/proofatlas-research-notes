module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Fixed point for quadratic errors small on a ball

A quadratic polynomial has a difference across a centered chord linear
in the chord length. A bound on the full ball thus makes the error
contractive on the half-ball. This suffices for the correction in §6.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation

open Metric Set
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Chord (F : V → V) : Prop :=
  ∀ (x y : V) (t : ℝ), F (x+t • y) - F (x-t • y) = t • (F (x+y) - F (x-y))

variable {F : V → V} {r : ℝ}

theorem Chord.half (h : Chord F) (hr : 0 < r) (hb : ∀ z, ‖z‖ ≤ r → ‖F z‖ ≤ r/4)
    {x y : V} (hx : ‖x‖ ≤ r/2) (hy : ‖y‖ ≤ r/2) :
    ‖F x - F y‖ ≤ (1/2:ℝ) * ‖x-y‖ := by
  by_cases he : x = y
  · simp [he]
  let m := (1/2:ℝ) • (x+y)
  let d := (1/2:ℝ) • (x-y)
  let t := r / ‖x-y‖
  have hp := norm_sub_pos_iff.mpr he
  have ht : 0 < t := by unfold t; positivity
  have hm : ‖m‖ ≤ r/2 := by
    unfold m
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith [norm_add_le x y]
  have hd : ‖t • d‖ = r/2 := by
    unfold t d
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    field_simp
  have h₁ := hb (m+t • d) (by linarith [norm_add_le m (t • d)])
  have h₂ := hb (m-t • d) (by linarith [norm_sub_le m (t • d)])
  have ha := (norm_sub_le (F (m+t • d)) (F (m-t • d))).trans (add_le_add h₁ h₂)
  rw [h m d t, show m+d = x by unfold m d; module,
    show m-d = y by unfold m d; module, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at ha
  apply le_of_mul_le_mul_left _ ht
  have h₃ : t * ‖x-y‖ = r := div_mul_cancel₀ _ hp.ne'
  linarith

theorem Chord.fixed [CompleteSpace V] (h : Chord F) (hr : 0 < r)
    (hb : ∀ z, ‖z‖ ≤ r → ‖F z‖ ≤ r/4) :
    ∃ z, ‖z‖ ≤ r ∧ F z = z := by
  let S := closedBall (0:V) (r/2)
  have hm : MapsTo F S S := by
    intro x hx
    unfold S at hx ⊢
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    exact (hb x (by linarith)).trans (by linarith)
  have hc : ContractingWith (1/2:ℝ≥0) (hm.restrict F S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (F x.val) (F y.val) ≤ _ * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    exact h.half hr hb (by simpa only [S, mem_closedBall, dist_zero_right] using x.property) (by simpa only [S, mem_closedBall, dist_zero_right] using y.property)
  obtain ⟨z,hz,hf,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hc
    (x := 0) (mem_closedBall_self (by positivity)) (edist_ne_top _ _)
  exact ⟨z,(show ‖z‖ ≤ r/2 by simpa [S] using hz).trans (by linarith),hf⟩

end ProofAtlas.Nirenberg.Interpolation
