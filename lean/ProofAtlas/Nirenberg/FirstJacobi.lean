module

public import ProofAtlas.Nirenberg.Spectral

/-!
# A one-variable estimate for the first Nirenberg table

For a vector supported in degrees 0 and 1, the fourth power of the
Jacobi matrix contributes 24 c² + 120 d² to the squared norm in
degrees 4 and 5 alone. Lower even powers cannot affect these entries.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Spectral
open Matrix Coherent

private def startPair (c d : ℝ) : Fin 10 → ℝ := Pi.single 0 c + Pi.single 1 d

private theorem second_pair (c d : ℝ) :
    startPair c d ⬝ᵥ ((jacobi 10)^2 *ᵥ startPair c d) = c^2 + 3*d^2 := by
  rw [sq,← mulVec_mulVec]
  unfold startPair
  rw [add_dotProduct,single_dotProduct,single_dotProduct,jacobi_split]
  norm_num [add_mulVec,Pi.add_apply,up_apply,down_apply,Pi.single_apply,Fin.ext_iff]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private def fourthVec (c d t u : ℝ) :=
  ((jacobi 10)^4 + t • (jacobi 10)^2 + u • (1 : Matrix (Fin 10) (Fin 10) ℝ)) *ᵥ startPair c d

private theorem fourth_pair (c d t u : ℝ) :
    (fourthVec c d t u 4)^2 = 24*c^2 ∧ (fourthVec c d t u 5)^2 = 120*d^2 := by
  unfold fourthVec
  rw [show (4:ℕ) = 2+2 by decide, pow_add, sq (jacobi 10),add_mulVec,add_mulVec,
    smul_mulVec,smul_mulVec,one_mulVec]
  simp only [← mulVec_mulVec]
  simp only [jacobi_split,add_mulVec]
  norm_num [startPair,Pi.add_apply,Pi.smul_apply,up_apply,down_apply,Pi.single_apply,Fin.ext_iff]
  norm_num [mul_pow,Real.sq_sqrt]
  constructor <;> ring

private theorem fourth_lower (c d t u : ℝ) :
    24*c^2 + 120*d^2 ≤ fourthVec c d t u ⬝ᵥ fourthVec c d t u := by
  obtain ⟨h₄,h₅⟩ := fourth_pair c d t u
  rw [← h₄,← h₅,sq,sq]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun i : Fin 10 => fourthVec c d t u i * fourthVec c d t u i)
    (Finset.subset_univ ({4,5} : Finset (Fin 10))) (fun _ _ _ => mul_self_nonneg _)
  simpa only [dotProduct,Finset.sum_insert (by decide : (4:Fin 10) ∉ ({5}:Finset (Fin 10))),
    Finset.sum_singleton] using h

private theorem symmetric_square {A : Matrix (Fin 10) (Fin 10) ℝ} (hA : A.IsHermitian)
    (x : Fin 10 → ℝ) : x ⬝ᵥ (A^2 *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  have h : Aᵀ = A := (conjTranspose_eq_transpose_of_trivial A).symm.trans hA.eq
  rw [sq,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,h]

theorem first_jacobi (c d t u : ℝ) :
    let U := (jacobi_hermitian 10).eigenvectorUnitary.val
    let z := (jacobi_hermitian 10).eigenvalues
    ∑ i : Fin 10, (z i^2 - (z i^4 + t*z i^2 + u)^2) * (c * U 0 i + d * U 1 i)^2 ≤ 0 := by
  let U := (jacobi_hermitian 10).eigenvectorUnitary
  let z := (jacobi_hermitian 10).eigenvalues
  let p := z^4 + t • z^2 + u • (1 : Fin 10 → ℝ)
  have h₁ := compressed_quadratic U (z^2 - p^2) id (startPair c d)
  have hs : spectralMap U z = jacobi 10 := spectralMap_self _ _
  have h₂ := spectralMap_hermitian U p
  have hp : spectralMap U p =
      (jacobi 10)^4 + t • (jacobi 10)^2 + u • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
    rw [show p = z^4 + t • z^2 + u • (1 : Fin 10 → ℝ) from rfl,
      map_add,map_add,map_pow,map_smul,map_pow,map_smul,map_one,hs]
  rw [submatrix_id_id,map_sub,map_pow,map_pow,hs,sub_mulVec,dotProduct_sub,second_pair,
    symmetric_square h₂,hp] at h₁
  have h : ∑ i, (z^2 - p^2) i * mass U id (startPair c d) i ≤ 0 := by
    rw [← h₁]
    change c^2 + 3*d^2 - (fourthVec c d t u ⬝ᵥ fourthVec c d t u) ≤ 0
    linarith [fourth_lower c d t u,sq_nonneg c,sq_nonneg d]
  simpa only [p,mass,startPair,submatrix_id_id,add_vecMul,single_vecMul,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,Pi.one_apply,Pi.pow_apply,smul_eq_mul,mul_one,Matrix.row_apply]
    using h

end ProofAtlas.Nirenberg.Spectral
