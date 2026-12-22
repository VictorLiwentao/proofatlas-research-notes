module

public import ProofAtlas.Nirenberg.Obstructions
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Strict obstruction as a finite list of determinant inequalities

We use every principal minor. To prove sufficiency, positivity of
the minors gives positive coefficients of det(X I + A). A nonpositive
eigenvalue of A would give a nonnegative root of this polynomial.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg
open Matrix Harmonic Spectral Spectral.Series

section MatrixTest

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

/-- A finite family including the empty principal minor. -/
def PositiveMinors (A : Matrix I I ℝ) : Prop :=
  ∀ s : Finset I, 0 < (A.submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det

theorem PositiveMinors.coeff_pos (h : PositiveMinors A)
    (j : ℕ) (hj : j ≤ Fintype.card I) : 0 < (-A).charpoly.coeff j := by
  let k := Fintype.card I - j
  have hk : k ≤ Fintype.card I := Nat.sub_le _ _
  have hj' : Fintype.card I - k = j := Nat.sub_sub_self hj
  rw [← hj', charpoly_coeff_eq_sum_minors _ k hk, Finset.mul_sum]
  refine Finset.sum_pos (fun s hs => ?_) (Finset.powersetCard_nonempty.mpr hk)
  rw [submatrix_neg, Pi.neg_apply, Pi.neg_apply, det_neg, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2,
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  exact h s

theorem PositiveMinors.eval_pos (h : PositiveMinors A) {x : ℝ} (hx : 0 ≤ x) :
    0 < (-A).charpoly.eval x := by
  rw [Polynomial.eval_eq_sum_range, charpoly_natDegree_eq_dim]
  refine Finset.sum_pos' (fun j hj => mul_nonneg (h.coeff_pos j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).le (pow_nonneg hx j))
    ⟨0, by simp, ?_⟩
  rw [pow_zero, mul_one]
  exact h.coeff_pos _ (Nat.zero_le _)

theorem posDef_iff_positiveMinors (hA : A.IsHermitian) : A.PosDef ↔ PositiveMinors A := by
  refine ⟨fun h s => (h.submatrix Subtype.val_injective).det_pos, fun h => ?_⟩
  rw [hA.posDef_iff_eigenvalues_pos]
  intro i
  by_contra! hi
  have he := h.eval_pos (neg_nonneg.mpr hi)
  rw [Matrix.eval_charpoly, map_neg, neg_sub_neg, ← neg_sub, Matrix.det_neg,
    ← Matrix.eval_charpoly, hA.charpoly_eq, Polynomial.eval_prod,
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero] at he
  exact lt_irrefl _ he

theorem largest_lt_iff_posDef [Nonempty I] (hA : A.IsHermitian) (r : ℝ) :
    largest hA < r ↔ (r • (1 : Matrix I I ℝ) - A).PosDef := by
  have hm : (r • (1 : Matrix I I ℝ) - A).IsHermitian :=
    (Matrix.isHermitian_one.smul (star_trivial r)).sub hA
  have he (x : I → ℝ) (hx : x ≠ 0) :
      0 < star x ⬝ᵥ ((r • (1 : Matrix I I ℝ) - A) *ᵥ x) ↔
      x ⬝ᵥ (A *ᵥ x) / (x ⬝ᵥ x) < r := by
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_pos, div_lt_iff₀ (dot_self_pos hx)]
  constructor
  · exact fun h => Matrix.PosDef.of_dotProduct_mulVec_pos hm fun x hx =>
      (he x hx).mpr (((largest_spec hA).2 ⟨x,hx,rfl⟩).trans_lt h)
  · intro h
    obtain ⟨x,hx,hr⟩ := (largest_spec hA).1
    rw [hr]
    exact (he x hx).mp (h.dotProduct_mulVec_pos hx)

end MatrixTest

/-- The matrix shifted by the proposed test threshold and the target offset. -/
def shiftedTest (K : Sphere → ℝ) (n : ℕ) (r : ℝ) :=
  let d := table gaunt (coefficient K) n
  (r + (n : ℝ) * ∑ i ∈ modes (4*n), coefficient K i ^ 2 / (1 + eigen i)) •
    (1 : Matrix (Data.Low (Coherent.Mode n) n) (Data.Low (Coherent.Mode n) n) ℝ) -
    d.testMatrix n

theorem failed_iff_posDef (K : Sphere → ℝ) (n : ℕ) (r : ℝ) :
    spectralScore K n < r ↔ 0 < r ∧ (shiftedTest K n r).PosDef := by
  rw [spectralScore_eq, max_lt_iff, sub_lt_iff_lt_add, largest_lt_iff_posDef]
  rfl

theorem failed_iff_minors (K : Sphere → ℝ) (n : ℕ) (r : ℝ) :
    spectralScore K n < r ↔ 0 < r ∧ PositiveMinors (shiftedTest K n r) := by
  have h : (shiftedTest K n r).IsHermitian :=
    (Matrix.isHermitian_one.smul (star_trivial _)).sub
      ((table gaunt (coefficient K) n).testMatrix_hermitian n)
  rw [failed_iff_posDef, posDef_iff_positiveMinors h]

end ProofAtlas.Nirenberg
