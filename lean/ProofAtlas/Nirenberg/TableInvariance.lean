module

public import ProofAtlas.Nirenberg.Rebase

/-! # Invariance of the finite test under orthogonal changes within degrees -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Data

open Matrix Rebase

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq L]
    (d : Data I J L) (U : Matrix.unitaryGroup I ℝ) (S : Matrix.unitaryGroup J ℝ)
    (T : Matrix.unitaryGroup L ℝ)

/-- Change the bases at all three cutoffs, including the coordinates of K. -/
def rebase : Data I J L where
  zeroMode := d.zeroMode
  eig₁ := d.eig₁
  eig₂ := d.eig₂
  eig₄ := d.eig₄
  triple₂ := Rebase.tensor U S d.triple₂
  triple₄ := Rebase.tensor S T d.triple₄
  target := changeBasis T d.target

/-- Each change respects the Laplacian. The basis at the intermediate
cutoff retains the constant function 1. -/
structure WithinDegrees : Prop where
  input : Block U d.eig₁
  middle : Block S d.eig₂
  output : Block T d.eig₄
  constant : ∀ j, S.val j d.zeroMode = if j = d.zeroMode then 1 else 0

namespace WithinDegrees
variable {d U S T} (h : WithinDegrees d U S T) (n : ℕ)

section Algebra
variable {A : Type*} [Ring A] [Algebra ℝ A] (X : Option I → A)

include h

theorem inputs :
    (d.rebase U S T).c n (changeBasis (Rebase.extend U) X) = changeBasis U (d.c n X) := by
  funext i
  simp only [c,rebase,changeBasis_some]
  exact h.input.smul (fun r => ((n:ℝ) * (1+r))⁻¹) _ _

theorem intermediate :
    (d.rebase U S T).V n (changeBasis (Rebase.extend U) X) = changeBasis S (d.V n X) := by
  funext i
  simp only [V,h.inputs]
  change (if i = d.zeroMode then (a n (changeBasis (Rebase.extend U) X))^2 else 0) +
    contract (Rebase.tensor U S d.triple₂) (changeBasis U (d.c n X)) i =
    changeBasis S (fun j => (if j = d.zeroMode then (a n X)^2 else 0) +
      contract d.triple₂ (d.c n X) j) i
  rw [contract_tensor]
  simp only [a, changeBasis_none]
  simp only [changeBasis, smul_add, Finset.sum_add_distrib]
  congr 1
  simp [ite_smul, smul_ite, h.constant]

theorem residual :
    (d.rebase U S T).R n (changeBasis (Rebase.extend U) X) = changeBasis T (d.R n X) := by
  let G : L → J → J → ℝ := fun a i j =>
    (1+d.eig₄ a/2-d.eig₂ i-d.eig₂ j) * Rebase.tensor S T d.triple₄ a i j
  change contract G ((d.rebase U S T).V n (changeBasis (Rebase.extend U) X)) = _
  rw [h.intermediate, show G = _ from tensor_weight S T h.middle h.output d.triple₄, contract_tensor]
  rfl

theorem polynomial :
    (d.rebase U S T).unshifted n (changeBasis (Rebase.extend U) X) = d.unshifted n X := by
  simp only [unshifted,h.residual,a,changeBasis_none,pow_two,smul_sub,Finset.sum_sub_distrib]
  simp only [rebase, weighted_dot T h.output, weighted_eval T h.output]

end Algebra

include h

theorem offset_eq : (d.rebase U S T).offset n = d.offset n := by
  simp only [offset, rebase, pow_two, div_eq_inv_mul]
  exact congrArg ((n:ℝ) * ·) (weighted_dot T h.output d.target d.target)

theorem matrix_eq :
    (d.rebase U S T).rotatedTest n (Rebase.extend U) = d.testMatrix n := by
  unfold rotatedTest testMatrix
  rw [show Ladder.rotated (Rebase.extend U) (n^3+9) =
    changeBasis (Rebase.extend U) (act (jacobi (n^3+9))) from rfl, h.polynomial]

theorem charpoly_eq :
    ((d.rebase U S T).testMatrix n).charpoly = (d.testMatrix n).charpoly := by
  rw [← rotated_charpoly _ n (Rebase.extend U), h.matrix_eq]

theorem eigenvalues_eq :
    ((d.rebase U S T).testMatrix_hermitian n).eigenvalues =
      (d.testMatrix_hermitian n).eigenvalues :=
  (((d.rebase U S T).testMatrix_hermitian n).eigenvalues_eq_eigenvalues_iff
    (d.testMatrix_hermitian n)).mpr (h.charpoly_eq n)

theorem rho_eq : (d.rebase U S T).rho n = d.rho n := by
  rw [rho,rho,h.offset_eq,largest,largest,h.eigenvalues_eq]

end WithinDegrees
end ProofAtlas.Nirenberg.Spectral.Data
