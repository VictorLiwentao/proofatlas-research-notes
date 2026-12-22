module

public import ProofAtlas.Nirenberg.Correspondence

/-! # Orthogonal substitution preserves the compressed test spectrum -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral

open Matrix Ladder

namespace Data

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq I]
    (d : Data I J L) (n : ℕ) (U : Matrix.unitaryGroup (Option I) ℝ)

theorem unshifted_paired (q : ℕ) [NeZero q] :
    Paired U 8 (d.unshifted n (rotated U q)) (d.unshifted n (act (jacobi q))) := by
  have ha : Paired U 1 (a n (rotated U q)) (a n (act (jacobi q) : Option I → _)) :=
    (Paired.coordinate U none).smul _
  have hc (i : I) : Paired U 1 (d.c n (rotated U q) i) (d.c n (act (jacobi q)) i) :=
    (Paired.coordinate U (some i)).smul _
  have hv (i : J) : Paired U 2 (d.V n (rotated U q) i) (d.V n (act (jacobi q)) i) := by
    unfold V
    apply Paired.add
    · by_cases hi : i = d.zeroMode
      · simp only [ite_eq_left hi]
        exact ha.sq
      · simp only [ite_eq_right hi]
        exact Paired.zero U 2
    · exact Paired.sum fun p => Paired.sum fun w => ((hc p).mul (hc w)).smul _
  have hr (i : L) : Paired U 4 (d.R n (rotated U q) i) (d.R n (act (jacobi q)) i) :=
    Paired.sum fun p => Paired.sum fun w => ((hv p).mul (hv w)).smul _
  unfold unshifted
  exact (ha.sq.weaken (by decide : 1 + 1 ≤ 8)).add <|
    (Paired.sum fun i => ((((hr i).smul _).weaken (by decide : 4 ≤ 8)).sub
      (hr i).sq).smul _).smul _

def rotatedTest : Matrix (Low I n) (Low I n) ℝ :=
  (d.unshifted n (rotated U (n^3+9))).submatrix Subtype.val Subtype.val

theorem restrict_sum {v : Box I n → ℝ} (h : Short (n^3) v) (w : Box I n → ℝ) :
    ∑ i : Low I n, v i.val * w i.val = v ⬝ᵥ w := by
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective _ (fun i => v i * w i)
  · intro i hi
    have hx : n^3 < level i := lt_of_not_ge (fun h' => hi ⟨⟨i,h'⟩,rfl⟩)
    rw [h i hx,zero_mul]
  · intro i
    rfl

/-- One orthogonal change of basis works for all coefficient tables on
the same coordinate set. -/
theorem orthogonal_substitution (n : ℕ) (U : Matrix.unitaryGroup (Option I) ℝ) :
    ∃ Q : Matrix.unitaryGroup (Low I n) ℝ, ∀ d : Data I J L,
      d.testMatrix n = star Q.val * d.rotatedTest n U * Q.val := by
  choose v hv using fun x : Low I n => basis_partner U x.val
  have hc (x : Low I n) : Corr U (n^3) (v x) (basis x.val) := (hv x).up x.property
  have hs (x : Low I n) : Short (n^3) (v x) := (hc x).short.1
  let Q := Matrix.of (fun i j : Low I n => v j i.val)
  have hQ : Q ∈ Matrix.unitaryGroup (Low I n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x y
    simp only [Matrix.mul_apply, Q, star_eq_conjTranspose, conjTranspose_apply,
      of_apply, star_trivial]
    rw [restrict_sum n (hs x) (v y), (hc x).inner (hc y) (by omega),basis_dot]
    simp [basis,Matrix.one_apply,Pi.single_apply,Subtype.val_inj]
  refine ⟨⟨Q,hQ⟩,fun d => ?_⟩
  let A := d.unshifted n (rotated U (n^3+9))
  let B := d.unshifted n (act (jacobi (n^3+9)))
  have hAB : Paired U 8 A B := d.unshifted_paired n U _
  ext x y
  have hxy := (hc x).inner (hAB.apply (by omega) (hc y)) (by omega)
  rw [basis_dot,basis,mulVec_single_one,col_apply] at hxy
  change B x.val y.val = (star Q * A.submatrix (Subtype.val : Low I n → _) (Subtype.val : Low I n → _) * Q) x y
  rw [← hxy, ← restrict_sum n (hs x) (A *ᵥ v y),Matrix.mul_assoc,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_eq_conjTranspose,conjTranspose_apply,star_trivial,Matrix.mul_apply,
    submatrix_apply, Q,of_apply]
  congr 1
  rw [mulVec_apply,dotProduct_comm,← restrict_sum n (hs y)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem rotated_charpoly : (d.rotatedTest n U).charpoly = (d.testMatrix n).charpoly := by
  obtain ⟨Q,h⟩ := orthogonal_substitution (J := J) (L := L) n U
  rw [h d, Matrix.charpoly_mul_comm _ Q.val, ← Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff.mp Q.property, one_mul]

theorem rotated_hermitian : (d.rotatedTest n U).IsHermitian := by
  obtain ⟨Q,h⟩ := orthogonal_substitution (J := J) (L := L) n U
  have he : d.rotatedTest n U = Q.val * d.testMatrix n * star Q.val := by
    rw [h d, ← Matrix.mul_assoc, ← Matrix.mul_assoc,Matrix.mem_unitaryGroup_iff.mp Q.property,
      one_mul, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp Q.property,mul_one]
  rw [he]
  exact isHermitian_mul_mul_conjTranspose Q.val (d.testMatrix_hermitian n)

theorem rotated_eigenvalues :
    (d.rotated_hermitian n U).eigenvalues = (d.testMatrix_hermitian n).eigenvalues :=
  ((d.rotated_hermitian n U).eigenvalues_eq_eigenvalues_iff (d.testMatrix_hermitian n)).mpr
    (d.rotated_charpoly n U)

end Data
end ProofAtlas.Nirenberg.Spectral
