module

public import ProofAtlas.Nirenberg.Ladder

/-! # Rotating the creation and annihilation operators -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Ladder

open Matrix

variable {D : Type*} [Fintype D] [DecidableEq D] {q r : ℕ} (U : Matrix.unitaryGroup D ℝ)

/-- Orthogonal linear combinations of the coordinate creations. -/
def raise (q : ℕ) (i : D) : Op D q := ∑ k, U.val i k • create q k

def lower (q : ℕ) (i : D) : Op D q := ∑ k, U.val i k • annihilate q k

def rotated (q : ℕ) (i : D) : Op D q := ∑ k, U.val i k • act (jacobi q) k

theorem rotated_eq (i : D) : rotated U q i = raise U q i + lower U q i := by
  simp only [rotated,← create_add,smul_add,Finset.sum_add_distrib,raise,lower]

theorem raise_adjoint (i : D) : raise U q i = (lower U q i)ᵀ := by
  unfold raise lower
  rw [transpose_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [transpose_smul, create_adjoint]

theorem Short.raise {v : Vector D q} (hv : Short r v) (i : D) :
    Short (r+1) (raise U q i *ᵥ v) := by
  intro x hx
  rw [Ladder.raise, sum_mulVec,Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => by
    rw [smul_mulVec,Pi.smul_apply,hv.create j x hx,smul_zero]

theorem lower_zero {v : Vector D q} (hv : Short 0 v) (i : D) : lower U q i *ᵥ v = 0 := by
  rw [lower,sum_mulVec]
  exact Finset.sum_eq_zero fun j _ => by rw [smul_mulVec,annihilate_zero hv j,smul_zero]

theorem commute_left {v : Vector D q} (hv : Short r v) (hr : r+1 < q) (i j : D) :
    annihilate q i *ᵥ (raise U q j *ᵥ v) =
      raise U q j *ᵥ (annihilate q i *ᵥ v) + U.val j i • v := by
  simp only [raise,sum_mulVec,smul_mulVec,mulVec_sum,mulVec_smul,commute hv hr,
    smul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

theorem orthogonal_row (i j : D) :
    ∑ k, U.val i k * U.val j k = if i = j then 1 else 0 := by
  have h := congrArg (fun M : Matrix D D ℝ => M i j) (mem_unitaryGroup_iff.mp U.property)
  simpa [Matrix.mul_apply,Matrix.one_apply] using h

theorem commute_rotated {v : Vector D q} (hv : Short r v) (hr : r+1 < q) (i j : D) :
    lower U q i *ᵥ (raise U q j *ᵥ v) =
      raise U q j *ᵥ (lower U q i *ᵥ v) + ((if i = j then 1 else 0 : ℝ) • v) := by
  simp only [lower,sum_mulVec,smul_mulVec,commute_left U hv hr,smul_add,
    Finset.sum_add_distrib,mulVec_sum,mulVec_smul,smul_smul,← Finset.sum_smul,orthogonal_row]

theorem basis_dot (x : Index D q) (v : Vector D q) : basis x ⬝ᵥ v = v x := by
  simp [basis]

theorem adjoint_dot (A : Op D q) (v w : Vector D q) :
    (Aᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

end ProofAtlas.Nirenberg.Spectral.Ladder
