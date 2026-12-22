module

public import ProofAtlas.Nirenberg.Dimension

/-! # Finite creation and annihilation operators in independent coordinates -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Ladder

open Matrix Coherent Function

variable {D : Type*} [Fintype D] [DecidableEq D] {q r : ℕ}

abbrev Index (D : Type*) (q : ℕ) := D → Fin q
abbrev Vector (D : Type*) (q : ℕ) := Index D q → ℝ
abbrev Op (D : Type*) (q : ℕ) := Matrix (Index D q) (Index D q) ℝ

def level (x : Index D q) := ∑ i, (x i).val
def Short (r : ℕ) (v : Vector D q) : Prop := ∀ x, r < level x → v x = 0

omit [DecidableEq D] in
theorem level_ge (x : Index D q) (i : D) : (x i).val ≤ level x :=
  Finset.single_le_sum (f := fun j => (x j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem level_update (x : Index D q) (i : D) (j : Fin q) :
    level (update x i j) + (x i).val = level x + j.val := by
  unfold level
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (fun l => (x l).val) (Finset.mem_univ i), update_self]
  have e : ∑ l ∈ Finset.univ.erase i, (update x i j l).val =
      ∑ l ∈ Finset.univ.erase i, (x l).val :=
    Finset.sum_congr rfl fun l h => by rw [update_of_ne (Finset.mem_erase.mp h).1]
  rw [e]
  omega

theorem act_on (A : Matrix (Fin q) (Fin q) ℝ) (i : D) (x : Index D q) (j : Fin q) :
    act A i x (update x i j) = A (x i) j := by
  unfold act tensor
  rw [of_apply, Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    rw [update_of_ne hk]
    simp [Ne.symm hk]
  · simp

theorem act_off (A : Matrix (Fin q) (Fin q) ℝ) (i : D) (x y : Index D q)
    (h : ∀ j, update x i j ≠ y) : act A i x y = 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (h (y i))
  have hki : k ≠ i := by rintro rfl; simp at hk
  rw [update_of_ne hki] at hk
  unfold act tensor
  rw [of_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  simp [Ne.symm hki, hk]

theorem slice (A : Matrix (Fin q) (Fin q) ℝ) (i : D) (v : Vector D q) (x : Index D q) :
    (act A i *ᵥ v) x = (A *ᵥ (fun j => v (update x i j))) (x i) := by
  have hi : Injective (update x i) := by
    intro a b h
    simpa using congrFun h i
  rw [mulVec_apply, mulVec_apply, dotProduct, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (update x i)))
    (fun y _ hy => by
      have h : ∀ j, update x i j ≠ y :=
        fun j he => hy (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩)
      simp [Matrix.row,act_off _ _ _ _ h])]
  rw [Finset.sum_image hi.injOn]
  exact Finset.sum_congr rfl fun j _ => by simp [Matrix.row,act_on]

theorem act_mul (A B : Matrix (Fin q) (Fin q) ℝ) (i : D) :
    act A i * act B i = act (A * B) i := by
  unfold act
  rw [← tensor_mul]
  congr 1
  funext k
  by_cases h : i = k <;> simp [h]

theorem act_comm (A B : Matrix (Fin q) (Fin q) ℝ) {i j : D} (h : i ≠ j) :
    act A i * act B j = act B j * act A i := by
  unfold act
  rw [← tensor_mul, ← tensor_mul]
  congr 1
  funext k
  by_cases hk : i = k
  · subst k; simp [h.symm]
  · simp [hk]

theorem act_transpose (A : Matrix (Fin q) (Fin q) ℝ) (i : D) :
    (act A i)ᵀ = act Aᵀ i := by
  ext x y
  simp only [act, tensor, transpose_apply, of_apply]
  exact Finset.prod_congr rfl fun k _ => by split <;> simp [Matrix.one_apply, eq_comm]

def annihilate (q : ℕ) (i : D) : Op D q := act (down q) i
def create (q : ℕ) (i : D) : Op D q := act (down q)ᵀ i

theorem create_adjoint (i : D) : create q i = (annihilate q i)ᵀ := (act_transpose _ _).symm

theorem create_add (i : D) : create q i + annihilate q i = act (jacobi q) i := by
  ext x y
  by_cases he : ∃ j, update x i j = y
  · obtain ⟨j,rfl⟩ := he
    rw [Matrix.add_apply,create,annihilate,act_on,act_on,act_on,jacobi_split,Matrix.add_apply]
  push Not at he
  simp [create,annihilate,act_off _ _ _ _ he]


variable {v : Vector D q}

theorem Short.create (hv : Short r v) (i : D) : Short (r+1) (create q i *ᵥ v) := by
  intro x hx
  rw [Ladder.create,slice,up_apply]
  split
  next h =>
    rw [hv _ (by have := level_update x i (⟨(x i).val-1,by omega⟩ : Fin q); dsimp at this; omega)]
    exact mul_zero _
  next => rfl

theorem commute (hv : Short r v) (hr : r+1 < q) (i j : D) :
    annihilate q i *ᵥ (create q j *ᵥ v) =
      create q j *ᵥ (annihilate q i *ᵥ v) + ((if i = j then 1 else 0 : ℝ) • v) := by
  by_cases h : i = j
  · subst j
    rw [annihilate,create,mulVec_mulVec,mulVec_mulVec,act_mul,act_mul,ite_eq_left rfl,one_smul]
    ext x
    let w := fun t => v (update x i t)
    have hw : ∀ j : Fin q, q ≤ j.val+1 → w j = 0 := by
      intro j hj
      exact hv _ (lt_of_lt_of_le (by omega : r < j.val)
        (by simpa using level_ge (update x i j) i))
    rw [Pi.add_apply,slice,slice,← mulVec_mulVec,← mulVec_mulVec,
      down_up w hw,up_down]
    have hw' : w (x i) = v x := by simp [w]
    rw [hw',update_eq_self]
    ring
  · rw [annihilate,create,mulVec_mulVec,mulVec_mulVec,act_comm _ _ h,ite_eq_right h,zero_smul,add_zero]

theorem annihilate_zero (hv : Short 0 v) (i : D) : annihilate q i *ᵥ v = 0 := by
  ext x
  rw [annihilate,slice,down_apply]
  split
  next h =>
    let j : Fin q := ⟨(x i).val+1,h⟩
    have he : 0 < level (update x i j) := by
      have he := level_ge (update x i j) i
      rw [update_self] at he
      exact (show 0 < j.val from Nat.succ_pos _).trans_le he
    rw [hv _ he,mul_zero]
    rfl
  next => rfl

def basis (x : Index D q) : Vector D q := Pi.single x 1

omit [DecidableEq D] in
theorem short_basis (x : Index D q) : Short (level x) (basis x) := by
  intro y hy
  have hne : y ≠ x := fun h => (ne_of_gt hy) (congrArg level h)
  simp [basis,hne]

theorem create_basis (x : Index D q) (i : D) (j : Fin q) (h : j.val = (x i).val+1) :
    create q i *ᵥ basis x = Real.sqrt j.val • basis (update x i j) := by
  ext y
  rw [create,basis,mulVec_single,Pi.smul_apply,basis,Pi.smul_apply,Pi.single_apply]
  change act (down q)ᵀ i y x * 1 = Real.sqrt j.val * _
  rw [mul_one]
  by_cases hy : y = update x i j
  · subst y
    rw [← act_transpose,transpose_apply,act_on,ite_eq_left rfl]
    simp [down,h]
  rw [ite_eq_right hy,mul_zero]
  by_cases he : ∃ k, update x i k = y
  · obtain ⟨k,rfl⟩ := he
    rw [← act_transpose,transpose_apply,act_on]
    have hk : k.val ≠ (x i).val+1 := by
      intro h'
      exact hy (by rw [Fin.ext (h'.trans h.symm)])
    simp [down,hk]
  rw [← act_transpose,transpose_apply]
  exact act_off _ _ _ _ (not_exists.mp he)

end ProofAtlas.Nirenberg.Spectral.Ladder
