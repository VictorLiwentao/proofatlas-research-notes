module

public import ProofAtlas.Nirenberg.FirstMeasure
public import ProofAtlas.Nirenberg.Rotated

/-! # Exact fourth and eighth moments in the finite vacuum quadrature

The commutator gives the Gaussian recurrence below the truncation boundary.
No appeal to a continuous Gaussian or asymptotic quadrature is required.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Round

open Matrix Ladder

variable {I : Type*} [Fintype I] {q r : ℕ}

section Creation

variable [DecidableEq I] (a : I → ℝ)

private def above (q : ℕ) : Op I q := ∑ i, a i • create q i
private def below (q : ℕ) : Op I q := ∑ i, a i • annihilate q i
private def form (q : ℕ) : Op I q := ∑ i, a i • act (jacobi q) i

private theorem form_eq : form a q = above a q + below a q := by
  simp only [form, ← create_add, smul_add, Finset.sum_add_distrib, above, below]

private theorem above_adjoint : above a q = (below a q)ᵀ := by
  unfold above below
  rw [transpose_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [transpose_smul, create_adjoint]

private theorem short_form {v : Ladder.Vector I q} (hv : Short r v) :
    Short (r+1) (form a q *ᵥ v) := by
  intro x hx
  rw [form, sum_mulVec, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mulVec, Pi.smul_apply, ← create_add, add_mulVec, Pi.add_apply,
    hv.create i x hx, zero_add, annihilate, slice, Coherent.down_apply]
  split
  next h =>
    rw [hv _ (by have := level_update x i (⟨(x i).val+1,h⟩ : Fin q); dsimp at this; omega)]
    simp
  next => simp

private theorem commute_above {v : Ladder.Vector I q} (hv : Short r v) (hr : r+1 < q) (i : I) :
    annihilate q i *ᵥ (above a q *ᵥ v) =
      above a q *ᵥ (annihilate q i *ᵥ v) + a i • v := by
  simp only [above, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, commute hv hr,
    smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

private theorem commute_form {v : Ladder.Vector I q} (hv : Short r v) (hr : r+1 < q) :
    below a q *ᵥ (form a q *ᵥ v) =
      form a q *ᵥ (below a q *ᵥ v) + (∑ i, a i ^ 2) • v := by
  have h : below a q *ᵥ (above a q *ᵥ v) =
      above a q *ᵥ (below a q *ᵥ v) + (∑ i, a i ^ 2) • v := by
    simp only [below, sum_mulVec, smul_mulVec, commute_above a hv hr, smul_add,
      Finset.sum_add_distrib, mulVec_sum, mulVec_smul, smul_smul, ← Finset.sum_smul, sq]
  rw [form_eq, add_mulVec, mulVec_add, h, add_mulVec, add_right_comm]


variable [NeZero q]

private def sample (q : ℕ) [NeZero q] : ℕ → Ladder.Vector I q
  | 0 => basis 0
  | n + 1 => form a q *ᵥ sample q n

private theorem short_sample (n : ℕ) : Short n (sample a q n) := by
  induction n with
  | zero => simpa [sample, level] using short_basis (0 : Index I q)
  | succ n ih => exact short_form a ih

private theorem below_zero : below a q *ᵥ basis 0 = 0 := by
  rw [below, sum_mulVec]
  exact Finset.sum_eq_zero fun i _ => by
    rw [smul_mulVec, annihilate_zero (show Short 0 (basis (0 : Index I q)) from short_sample a 0) i, smul_zero]

private theorem below_sample (n : ℕ) (hn : n+1 < q) : below a q *ᵥ sample a q (n+1) =
    (((n:ℝ)+1) * (∑ i, a i^2)) • sample a q n := by
  rw [sample, commute_form a (short_sample a n) hn]
  induction n with
  | zero => simp [sample, below_zero]
  | succ n ih =>
    rw [← commute_form a (short_sample a n) (by omega), ← sample] at ih
    rw [ih (by omega), mulVec_smul, ← sample, ← add_smul]
    push_cast
    congr 1
    ring

private theorem moment_recurrence (n : ℕ) (hn : n+1 < q) :
    basis 0 ⬝ᵥ sample a q (n+2) =
      ((n:ℝ)+1) * (∑ i, a i^2) * (basis 0 ⬝ᵥ sample a q n) := by
  rw [sample, form_eq, add_mulVec, dotProduct_add, above_adjoint, ← adjoint_dot,
    transpose_transpose, below_zero, zero_dotProduct, zero_add, below_sample a n hn,
    dotProduct_smul, smul_eq_mul]


private theorem sample_quadrature (n : ℕ) :
    (∑ k : I → Fin q, μ k * (∑ i, a i * (jacobi_hermitian q).eigenvalues (k i))^n) =
      basis 0 ⬝ᵥ sample a q n := by
  let U := (jacobi_hermitian q).eigenvectorUnitary
  let w : Index I q → ℝ := fun k => ∑ i, a i * (jacobi_hermitian q).eigenvalues (k i)
  have he : form a q = spectralMap (tensorUnitary I U) w := by
    have hw : w = ∑ i, a i • (fun k : Index I q => (jacobi_hermitian q).eigenvalues (k i)) := by
      ext k
      simp [w]
    rw [hw, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, act_diagonalization _ (jacobi_hermitian q)]
  have hs : sample a q n = (form a q ^ n) *ᵥ basis 0 := by
    induction n with
    | zero => simp [sample]
    | succ n ih => rw [sample, ih, mulVec_mulVec, pow_succ']
  rw [hs, he, ← map_pow]
  have h := compressed_quadratic (tensorUnitary I U) (w^n) id (basis 0)
  rw [submatrix_id_id] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, Pi.pow_apply]
  congr 1
  simp [μ, mass, vacuum, basis, tensorUnitary, tensor, Finset.prod_pow, U]


private theorem moment_zero : basis 0 ⬝ᵥ sample a q 0 = 1 := by simp [sample, basis]

end Creation

theorem vacuum_moments [DecidableEq I] [NeZero q] (hq : 9 ≤ q) (a : I → ℝ) :
    let w (k : I → Fin q) := ∑ i, a i * (jacobi_hermitian q).eigenvalues (k i)
    (∑ k, μ k * w k ^ 4) = 3 * (∑ i, a i ^ 2) ^ 2 ∧
    (∑ k, μ k * w k ^ 8) = 105 * (∑ i, a i ^ 2) ^ 4 := by
  classical
  dsimp only
  rw [sample_quadrature, sample_quadrature, moment_recurrence a 6 (by omega),
    moment_recurrence a 4 (by omega), moment_recurrence a 2 (by omega),
    moment_recurrence a 0 (by omega), moment_zero]
  constructor <;> norm_num <;> ring

end ProofAtlas.Nirenberg.Spectral.Round
