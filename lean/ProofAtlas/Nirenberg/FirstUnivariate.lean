module

public import ProofAtlas.Nirenberg.FirstPolynomial

/-! # One-dimensional matrix entries through total degree ten -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.First

open Matrix

def moment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1:ℝ) * moment n

private theorem base_eq : Coherent.state 0 10 0 = Pi.single 0 1 := by
  ext i
  by_cases hi : i = 0
  · simp [hi, Coherent.state, Coherent.coeff]
  have hp : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  simp [hi, Coherent.state, Nat.not_le_of_gt hp]

private theorem vacuum (n : ℕ) (hn : n ≤ 10) :
    Coherent.moment 0 (Coherent.state 0 10 0) n = moment n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Coherent.moment,base_eq,moment]
  | one => norm_num [Coherent.moment,base_eq,moment,Coherent.centered,jacobi]
  | more n ih _ =>
    rw [Coherent.state_moment 0 n (by omega),moment,ih (by omega)]
    simp

private theorem row_one (i : Fin 10) (hi : i.val ≤ 1) (k : Fin 10) :
    let U := (jacobi_hermitian 10).eigenvectorUnitary.val
    let z := (jacobi_hermitian 10).eigenvalues
    U i k = z k ^ i.val * U 0 k := by
  have he : i = 0 ∨ i = 1 := by omega
  rcases he with rfl|rfl
  · simp
  have h := congrFun ((jacobi_hermitian 10).mulVec_eigenvectorBasis k) 0
  rw (occs := .pos [1]) [Coherent.jacobi_split] at h
  rw [add_mulVec, Pi.add_apply, Coherent.up_apply, Coherent.down_apply] at h
  norm_num [Matrix.IsHermitian.eigenvectorUnitary_apply] at h ⊢
  exact h

theorem univariate (i j : Fin 10) (hi : i.val ≤ 1) (hj : j.val ≤ 1) (n : ℕ) (hn : n ≤ 8) :
    let U := (jacobi_hermitian 10).eigenvectorUnitary.val
    let z := (jacobi_hermitian 10).eigenvalues
    (∑ k : Fin 10, z k^n * (U i k * U j k)) = moment (n + i.val + j.val) := by
  rw [← vacuum _ (by omega), Coherent.moment, base_eq, Coherent.centered, zero_smul, sub_zero]
  have h := compressed_quadratic (jacobi_hermitian 10).eigenvectorUnitary
    ((jacobi_hermitian 10).eigenvalues ^ (n + i.val + j.val)) id (Pi.single 0 1)
  rw [submatrix_id_id, map_pow, spectralMap_self] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [row_one i hi, row_one j hj]
  simp [mass, pow_add]
  ring

end ProofAtlas.Nirenberg.Spectral.First
