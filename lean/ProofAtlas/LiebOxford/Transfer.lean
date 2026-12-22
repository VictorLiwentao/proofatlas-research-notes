import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Support reduction for Coulomb laws

The transfer step of Lemma 4.1 in the Lieb–Oxford draft. A transfer is available
even when the two input configurations share points. We use zero normalization
on a row with a cross collision and put its whole weight on a colliding column.
-/

noncomputable section

open Finset

namespace ProofAtlas.LiebOxford.Transfer

variable {E ι κ : Type*} [MetricSpace E]

private theorem row_weights (z : E) (t : Finset κ) (y : κ → E) (ht : t.Nonempty)
    (V : ℝ) (h : (∀ k ∈ t, z ≠ y k) → V ≤ ∑ k ∈ t, (dist z (y k))⁻¹) :
    ∃ (u : ℝ) (p : κ → ℝ), u * V ≤ 1 ∧ (∑ k ∈ t, p k) = 1 ∧
      ∀ k ∈ t, 0 ≤ p k ∧ p k * dist z (y k) = u := by
  classical
  by_cases hz : ∀ k ∈ t, z ≠ y k
  · let W := ∑ k ∈ t, (dist z (y k))⁻¹
    have d (k) (hk : k ∈ t) : 0 < dist z (y k) := dist_pos.mpr (hz k hk)
    have hW : 0 < W := sum_pos (fun k hk => inv_pos.mpr (d k hk)) ht
    refine ⟨W⁻¹, fun k => W⁻¹ * (dist z (y k))⁻¹, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (h hz) (inv_nonneg.mpr hW.le)).trans_eq
        (inv_mul_cancel₀ hW.ne')
    · rw [← mul_sum]
      exact inv_mul_cancel₀ hW.ne'
    · intro k hk
      refine ⟨by positivity, ?_⟩
      rw [mul_assoc, inv_mul_cancel₀ (d k hk).ne', mul_one]
  · push Not at hz
    obtain ⟨a, ha, rfl⟩ := hz
    refine ⟨0, fun k => if a = k then 1 else 0, by simp, by simp [ha], ?_⟩
    intro k _
    by_cases hk : a = k <;> simp [hk]

/-- A strictly improving, collision-free move for any pair of configurations.
The sum over the donor uses the real convention that the diagonal term is zero.
There is no assumption of disjointness from the receiving configuration. -/
theorem exists_improving_move (s : Finset ι) (t : Finset κ) (x : ι → E) (y : κ → E)
    (hs : 1 < s.card) (h : 3 * t.card < s.card) (hx : Set.InjOn x s) :
    ∃ i ∈ s, (∀ k ∈ t, x i ≠ y k) ∧
      ∑ k ∈ t, (dist (x i) (y k))⁻¹ < ∑ j ∈ s, (dist (x i) (x j))⁻¹ := by
  classical
  by_cases ht : t.Nonempty
  swap
  · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hs
    refine ⟨i, hi, by simp [not_nonempty_iff_eq_empty.mp ht], ?_⟩
    rw [not_nonempty_iff_eq_empty.mp ht, sum_empty]
    exact sum_pos' (fun _ _ => by positivity)
      ⟨j, hj, inv_pos.mpr (dist_pos.mpr (fun heq => hij (hx hi hj heq)))⟩
  by_contra! hno
  choose! u p hu hp hw using fun i hi =>
    row_weights (x i) t y ht (∑ j ∈ s, (dist (x i) (x j))⁻¹) (hno i hi)
  let A (i j : ι) := u i * (dist (x i) (x j))⁻¹
  have pair (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      ∑ k ∈ t, p i k * p j k ≤ A i j + A j i + if i = j then 1 else 0 := by
    by_cases heq : i = j
    · subst j
      simp only [A, dist_self, inv_zero, mul_zero, zero_add, ite_true]
      calc
        _ ≤ ∑ k ∈ t, p i k := sum_le_sum fun k hk => by
          have hp1 : p i k ≤ 1 :=
            (single_le_sum (fun l hl => (hw i hi l hl).1) hk).trans_eq (hp i hi)
          exact mul_le_of_le_one_right (hw i hi k hk).1 hp1
        _ = _ := hp i hi
    have d : 0 < dist (x i) (x j) := dist_pos.mpr (fun e => heq (hx hi hj e))
    simp only [A, ite_eq_right heq, add_zero, dist_comm (x j) (x i), ← div_eq_mul_inv, ← add_div]
    rw [le_div_iff₀ d, sum_mul]
    calc
      _ ≤ ∑ k ∈ t, (u i * p j k + u j * p i k) := sum_le_sum fun k hk => by
        refine (mul_le_mul_of_nonneg_left (dist_triangle_right (x i) (x j) (y k))
          (mul_nonneg (hw i hi k hk).1 (hw j hj k hk).1)).trans_eq ?_
        rw [← (hw i hi k hk).2, ← (hw j hj k hk).2]
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp j hj, hp i hi,
                       mul_one, mul_one]
  have Asum : ∑ i ∈ s, ∑ j ∈ s, A i j ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := sum_le_sum fun i hi => by
        simp only [A, ← mul_sum]
        exact hu i hi
      _ = _ := by simp
  have rows : ∑ k ∈ t, (∑ i ∈ s, p i k) ^ 2 ≤ 3 * (s.card : ℝ) := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, p i k * p j k := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, (A i j + A j i + if i = j then 1 else 0) :=
        sum_le_sum fun i hi => sum_le_sum (pair i hi)
      _ ≤ _ := by
        simp only [sum_add_distrib, sum_ite_eq]
        have ht' : ∑ i ∈ s, (if i ∈ s then (1 : ℝ) else 0) = s.card := by
          simp
        rw [ht', sum_comm (f := fun i j => A j i)]
        linarith
  have hcs := (sq_sum_le_card_mul_sum_sq (s := t) (f := fun k => ∑ i ∈ s, p i k)).trans
    (mul_le_mul_of_nonneg_left rows (Nat.cast_nonneg t.card))
  have he : ∑ k ∈ t, ∑ i ∈ s, p i k = (s.card : ℝ) := by
    rw [sum_comm, sum_congr rfl hp]
    simp
  rw [he] at hcs
  have hreal : 3 * (t.card : ℝ) < s.card := by exact_mod_cast h
  have hsreal : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  nlinarith [mul_lt_mul_of_pos_right hreal hsreal]

end ProofAtlas.LiebOxford.Transfer
