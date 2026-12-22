module

public import ProofAtlas.LiebOxford.Problem
public import Mathlib.Data.Fin.VecNotation

/-!
# The two rational kernels on three-dimensional cells
-/

@[expose] public section

noncomputable section

namespace ProofAtlas.LiebOxford.Grid

variable (g : Grid)

/-- Center of the half-open cell in the grid starting at z. -/
def center (z : Point) (i : g.Cell) : Point :=
  WithLp.toLp 2 (fun k => z k + (g.h : ℝ) *
    ((![i.1.val, i.2.1.val, i.2.2.val] k : ℝ) + 1/2))

def cube (z : Point) (i : g.Cell) : Set Point :=
  {x | ∀ k, x k ∈ Set.Ico (g.center z i k - (g.h : ℝ)/2)
                            (g.center z i k + (g.h : ℝ)/2)}

theorem h_pos : 0 < (g.h : ℝ) := by exact_mod_cast g.hh
theorem s_pos : 0 < (g.s : ℝ) := by exact_mod_cast g.hs

private theorem sq_dist_coordinate (h z : ℝ) (a b : ℕ) :
    dist (z + h * (a + 1/2)) (z + h * (b + 1/2)) ^ 2 =
    h ^ 2 * (Nat.dist a b : ℝ) ^ 2 := by
  rw [Real.dist_eq, sq_abs]
  rcases le_total a b with h₁ | h₂
  · rw [Nat.dist_eq_sub_of_le h₁, Nat.cast_sub h₁]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h₂, Nat.cast_sub h₂]
    ring

/-- The integer square root loses less than one cell width. -/
theorem center_bounds (z : Point) (i j : g.Cell) :
    (g.radius i j : ℝ) ≤ dist (g.center z i) (g.center z j) ∧
    dist (g.center z i) (g.center z j) < (g.radius i j : ℝ) + g.h := by
  let m := Nat.dist i.1 j.1 ^ 2 + Nat.dist i.2.1 j.2.1 ^ 2 + Nat.dist i.2.2 j.2.2 ^ 2
  have he : dist (g.center z i) (g.center z j) = (g.h : ℝ) * Real.sqrt m := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, ← Real.sqrt_sq g.h_pos.le,
      ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    unfold center m
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, sq_dist_coordinate]
    push_cast
    ring_nf
    rfl
  have h₁ : (m.sqrt : ℝ)^2 ≤ (m : ℝ) := by exact_mod_cast Nat.sqrt_le' m
  have h₂ : (m : ℝ) < ((m.sqrt : ℝ) + 1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' m
  have hl := Real.sqrt_le_sqrt h₁
  have hr := Real.sqrt_lt_sqrt (by positivity) h₂
  rw [Real.sqrt_sq (by positivity)] at hl hr
  rw [he, radius, Rat.cast_mul, Rat.cast_natCast]
  refine ⟨mul_le_mul_of_nonneg_left hl g.h_pos.le, ?_⟩
  simpa only [mul_add, mul_one] using mul_lt_mul_of_pos_left hr g.h_pos

variable {g} {z x y : Point} {i j : g.Cell}

theorem dist_center (hx : x ∈ g.cube z i) : dist x (g.center z i) ≤ (g.h : ℝ) := by
  have hh := g.h_pos
  have hk (k : Fin 3) : dist (x k) (g.center z i k) ^ 2 ≤ ((g.h : ℝ)/2)^2 := by
    apply pow_le_pow_left₀ dist_nonneg
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hx k).1, (hx k).2]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_le_iff]
  exact ⟨hh.le, by linarith [hk 0, hk 1, hk 2, sq_nonneg (g.h : ℝ)]⟩

/-- Equation (5.1) also holds on the diagonal and for repeated labels. -/
theorem cell_dist (hx : x ∈ g.cube z i) (hy : y ∈ g.cube z j) :
    (g.radius i j : ℝ) - 2 * g.h ≤ dist x y ∧
    dist x y ≤ (g.radius i j : ℝ) + 3 * g.h := by
  obtain ⟨hl, hr⟩ := g.center_bounds z i j
  have h₁ := dist_center hx
  have h₂ := dist_center hy
  constructor
  · linarith [dist_triangle4_left x y (g.center z i) (g.center z j)]
  · linarith [dist_triangle4_right x y (g.center z i) (g.center z j)]

/-- Two-sided direct-kernel estimates for snapping and smoothing. -/
theorem A_bounds (hx : x ∈ g.cube z i) (hy : y ∈ g.cube z j) :
    1 / (dist x y + 5 * g.h + 2 * g.s : ℝ) ≤ (g.A i j : ℝ) ∧
    (g.A i j : ℝ) ≤ 1 / (dist x y + 2 * g.s : ℝ) := by
  obtain ⟨h₁, h₂⟩ := cell_dist hx hy
  have hs := g.s_pos
  have hd : 0 < dist x y + 2 * g.s := by positivity
  unfold A
  push_cast
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact one_div_le_one_div_of_le hd (by linarith)

/-- Direct interactions including displacements, with no exception for collisions. -/
theorem A_displaced (hx : x ∈ g.cube z i) (hy : y ∈ g.cube z j)
    {x' y' : Point} (dx : dist x x' ≤ (g.s : ℝ)) (dy : dist y y' ≤ (g.s : ℝ)) :
    ENNReal.ofReal (g.A i j) ≤ coulomb x' y' := by
  have hs := g.s_pos
  refine (ENNReal.ofReal_le_ofReal (A_bounds hx hy).2).trans ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), coulomb, edist_dist]
  exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal
    (by linarith [dist_triangle4_left x y x' y']))

private theorem clipped_upper {v s r h : ℝ} (hv : 0 < v) (hs : 0 < s) (hh : 0 < h)
    (hr : v ≤ r + 5*h) :
    1 / max (s/2) r ≤ 1 / v + 20*h / s^2 := by
  let a := max (s/2) r
  have ha : s/2 ≤ a := le_max_left _ _
  have ha' : 0 < a := by linarith
  have hr' : r ≤ a := le_max_right _ _
  change 1 / a ≤ _
  rcases le_total v a with h₁ | h₂
  · exact (one_div_le_one_div_of_le hv h₁).trans (le_add_of_nonneg_right (by positivity))
  have hav : s^2 ≤ 4*a*v := by
    nlinarith [mul_le_mul ha (ha.trans h₂) (by linarith : 0 ≤ s/2) ha'.le]
  have he : (v - a) * s^2 ≤ (5*h) * (4*a*v) :=
    mul_le_mul (by linarith) hav (sq_nonneg _) (by positivity)
  field_simp
  linarith

/-- Two-sided pair-kernel estimates at every positive separation. -/
theorem B_bounds (hx : x ∈ g.cube z i) (hy : y ∈ g.cube z j) (hne : x ≠ y) :
    min (1 / dist x y) (3 / (2 * g.s : ℝ)) ≤ (g.B i j : ℝ) ∧
    (g.B i j : ℝ) ≤ 1 / dist x y + 20 * g.h / (g.s : ℝ)^2 := by
  obtain ⟨h₁, h₂⟩ := cell_dist hx hy
  have hs := g.s_pos
  have hv := dist_pos.mpr hne
  unfold B
  push_cast
  constructor
  · rcases le_total ((g.radius i j : ℝ) - 2 * g.h) ((g.s : ℝ)/2) with hl | hr
    · rw [max_eq_left hl]
      refine (min_le_right _ _).trans ?_
      field_simp
      norm_num
    · rw [max_eq_right hr]
      exact (min_le_left _ _).trans (one_div_le_one_div_of_le (by linarith) h₁)
  · exact clipped_upper hv hs g.h_pos (by linarith)

end ProofAtlas.LiebOxford.Grid
