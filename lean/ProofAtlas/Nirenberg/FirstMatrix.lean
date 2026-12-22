module

public import ProofAtlas.Nirenberg.FirstLinear
public import ProofAtlas.Nirenberg.FirstGaussian
public import ProofAtlas.Nirenberg.Dimension

/-! # Exact entries of the level-one Nirenberg matrix for the zero target -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.First

open Harmonic Matrix Data

def code (k : Fin 6) : Fin 5 → Fin 10 :=
  fun j => if k.val = j.val + 1 then 1 else 0

theorem code_short : ∀ k : Fin 6, ∑ j, (code k j).val ≤ 1 := by decide

theorem code_injective : Function.Injective code := by decide

def row (k : Fin 6) : Low Slot 1 :=
  ⟨code k ∘ order.symm, by
    rw [← Equiv.sum_comp order]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, one_pow] using code_short k⟩

theorem row_comp (k : Fin 6) : (row k).val ∘ order = code k := by
  ext j
  simp only [row, Function.comp_apply, Equiv.symm_apply_apply]

/-- Listed constant, scalar, constant harmonic, then degree-one harmonics
in the order z, x, y. -/
def firstOrder : Fin 6 ≃ Low Slot 1 := Equiv.ofBijective row <|
  (Fintype.bijective_iff_injective_and_card row).mpr ⟨by
    intro i j h
    apply code_injective
    rw [← row_comp, ← row_comp, h], by
    rw [Fintype.card_fin, hermite_dimension]
    decide⟩

private def reindex : Box Slot 1 ≃ (Fin 5 → Fin 10) where
  toFun k := k ∘ order
  invFun k := k ∘ order.symm
  left_inv k := by ext; simp
  right_inv k := by ext; simp

private theorem transform_entry (i : Fin 6) (k : Box Slot 1) :
    (transform Slot 1).val (row i).val k =
      ∏ d, (jacobi_hermitian 10).eigenvectorUnitary.val (code i d) (reindex k d) := by
  change (∏ d, (jacobi_hermitian 10).eigenvectorUnitary.val ((row i).val d) (k d)) = _
  rw [← Equiv.prod_comp order]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [← row_comp]
  rfl

private theorem spectral_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) (f : ι → ℝ) (i j : ι) :
    spectralMap U f i j = ∑ k, f k * (U.val i k * U.val j k) := by
  rw [spectralMap_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.mul_diagonal]
  ring

theorem first_entry (i j : Fin 6) :
    (Series.table gaunt 0 1).testMatrix 1 (row i) (row j) =
      if i = j then diagonalEntry (code i) else 0 := by
  have h := gaussian _ _ (code_short i) (code_short j)
  simp only [code_injective.eq_iff] at h
  rw [testMatrix_eq, submatrix_apply, spectral_entry, ← h, ← Equiv.sum_comp reindex]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [first_score, Finset.prod_mul_distrib, transform_entry, transform_entry]
  rfl


private theorem scaled_entry (i : Fin 6) :
    diagonalEntry (code i) = (-1 / 154791 : ℝ) *
      ![51543048, 280717266, 209029776, 60413776, 60413776, 60413776] i := by
  fin_cases i <;> norm_num [diagonalEntry, code]

/-- The complete first matrix displayed in §7, obtained by multiplying
in the enlarged box and restricting only at the end. -/
theorem matrix_exact :
    ((Series.table gaunt (coefficient (fun _ => 0)) 1).testMatrix 1).submatrix
      firstOrder firstOrder =
    (-1 / 154791 : ℝ) • diagonal
      ![51543048, 280717266, 209029776, 60413776, 60413776, 60413776] := by
  have hz : coefficient (fun _ => 0) = 0 := by ext; simp [coefficient_const]
  rw [hz]
  ext i j
  rw [submatrix_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  change (Series.table gaunt 0 1).testMatrix 1 (row i) (row j) = _
  rw [first_entry, scaled_entry, smul_eq_mul, mul_ite, mul_zero]

end ProofAtlas.Nirenberg.Spectral.First
