module

public import ProofAtlas.Nirenberg.Rotated

/-! # The orthogonal substitution on finite Hermite states

Generate corresponding vectors by simultaneous creation from the vacuum.
The commutation identities give closure under annihilation strictly below
the top coordinate. Adjointness then proves equality of all inner products.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Ladder

open Matrix

variable {D : Type*} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q]

inductive Corr (U : Matrix.unitaryGroup D ℝ) :
    ℕ → Vector D q → Vector D q → Prop where
  | vacuum : Corr U 0 (basis 0) (basis 0)
  | step {r v w} : Corr U r v w → Corr U (r+1) v w
  | add {r v w x y} : Corr U r v w → Corr U r x y → Corr U r (v+x) (w+y)
  | scale {r v w} (c : ℝ) : Corr U r v w → Corr U r (c • v) (c • w)
  | lift {r v w} (i : D) : Corr U r v w →
      Corr U (r+1) (raise U q i *ᵥ v) (create q i *ᵥ w)

variable {U : Matrix.unitaryGroup D ℝ} {v w : Vector D q} {r s : ℕ}

omit [DecidableEq D] in
theorem vacuum_short : Short 0 (basis (0 : Index D q)) := by
  simpa [level] using short_basis (0 : Index D q)

theorem Corr.up (h : Corr U r v w) (hrs : r ≤ s) : Corr U s v w := by
  induction hrs with
  | refl => exact h
  | step _ ih => exact ih.step

theorem Corr.zero (U : Matrix.unitaryGroup D ℝ) (r : ℕ) :
    Corr U r (0 : Vector D q) 0 := by
  simpa using (Corr.vacuum (q := q) (U := U)).scale 0 |>.up (Nat.zero_le r)

theorem Corr.short (h : Corr U r v w) : Short r v ∧ Short r w := by
  induction h with
  | vacuum => exact ⟨vacuum_short,vacuum_short⟩
  | step _ ih =>
    exact ⟨fun x hx => ih.1 x (by omega),fun x hx => ih.2 x (by omega)⟩
  | add _ _ ih ih' =>
    constructor
    · exact fun x hx => by rw [Pi.add_apply,ih.1 _ hx,ih'.1 _ hx,zero_add]
    · exact fun x hx => by rw [Pi.add_apply,ih.2 _ hx,ih'.2 _ hx,zero_add]
  | scale c _ ih =>
    exact ⟨fun x hx => by rw [Pi.smul_apply,ih.1 _ hx,smul_zero],
      fun x hx => by rw [Pi.smul_apply,ih.2 _ hx,smul_zero]⟩
  | lift i _ ih => exact ⟨Short.raise U ih.1 i, ih.2.create i⟩

theorem Corr.down (h : Corr U r v w) (hr : r < q) (hs : r ≤ s+1) (i : D) :
    Corr U s (lower U q i *ᵥ v) (annihilate q i *ᵥ w) := by
  induction h generalizing s with
  | vacuum =>
    rw [lower_zero U vacuum_short,annihilate_zero vacuum_short]
    exact Corr.zero _ _
  | step _ ih => exact ih (by omega) (by omega)
  | add _ _ ih ih' =>
    rw [mulVec_add,mulVec_add]
    exact (ih hr hs).add (ih' hr hs)
  | scale c _ ih =>
    rw [mulVec_smul,mulVec_smul]
    exact (ih hr hs).scale c
  | @lift r v w j h ih =>
    rw [commute_rotated U h.short.1 hr,commute h.short.2 hr]
    refine Corr.add ?_ ((h.up (by omega : r ≤ s)).scale _)
    cases r with
    | zero =>
      rw [lower_zero U h.short.1,annihilate_zero h.short.2,mulVec_zero,mulVec_zero]
      exact Corr.zero _ _
    | succ r =>
      exact ((ih (by omega) (le_refl (r+1))).lift j).up (by omega)

theorem Corr.ground (h : Corr U r v w) : basis 0 ⬝ᵥ v = basis 0 ⬝ᵥ w := by
  induction h with
  | vacuum => rfl
  | step _ ih => exact ih
  | add _ _ ih ih' => rw [dotProduct_add,dotProduct_add,ih,ih']
  | scale c _ ih => rw [dotProduct_smul,dotProduct_smul,ih]
  | lift i _ _ =>
    rw [raise_adjoint,create_adjoint,dotProduct_mulVec,vecMul_transpose,
      dotProduct_mulVec,vecMul_transpose,lower_zero U vacuum_short,
      annihilate_zero vacuum_short,zero_dotProduct,zero_dotProduct]

theorem Corr.inner {x y : Vector D q} (h : Corr U r v w) (h' : Corr U s x y) (hs : s < q) :
    v ⬝ᵥ x = w ⬝ᵥ y := by
  induction h generalizing x y with
  | vacuum => exact h'.ground
  | step _ ih => exact ih h'
  | add _ _ ih ih' => rw [add_dotProduct,add_dotProduct,ih h',ih' h']
  | scale c _ ih => rw [smul_dotProduct,smul_dotProduct,ih h']
  | lift i _ ih =>
    rw [raise_adjoint,create_adjoint,adjoint_dot,adjoint_dot]
    exact ih (h'.down hs (Nat.le_succ s) i)

theorem Corr.shift (h : Corr U r v w) (hr : r < q) (i : D) :
    Corr U (r+1) (rotated U q i *ᵥ v) (act (jacobi q) i *ᵥ w) := by
  rw [rotated_eq,← create_add,add_mulVec,add_mulVec]
  exact (h.lift i).add (h.down hr (by omega) i)


theorem basis_partner (U : Matrix.unitaryGroup D ℝ) (x : Index D q) :
    ∃ v, Corr U (level x) v (basis x) := by
  induction h : level x using Nat.strong_induction_on generalizing x with
  | h r ih =>
    by_cases hx : x = 0
    · subst x
      exact ⟨_, Corr.vacuum.up (Nat.zero_le _)⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have hp : 0 < (x i).val := Nat.pos_of_ne_zero fun he => hi (Fin.ext he)
    let j : Fin q := ⟨(x i).val-1,by omega⟩
    let y := Function.update x i j
    have hy : (x i).val = (y i).val+1 := by
      unfold y j
      rw [Function.update_self]
      exact (Nat.sub_add_cancel hp).symm
    have hr : level y + 1 = r := by
      have h₀ : level y + (x i).val = level x + j.val := level_update x i j
      unfold j at h₀
      dsimp only at h₀
      omega
    obtain ⟨v,hv⟩ := ih (level y) (by omega) y rfl
    have he : Function.update y i (x i) = x := by simp [y]
    have hc := (hv.lift i).scale (Real.sqrt (x i).val)⁻¹
    rw [create_basis y i (x i) hy, he, hr, inv_smul_smul₀ (by positivity)] at hc
    exact ⟨_,hc⟩

structure Paired (U : Matrix.unitaryGroup D ℝ) (d : ℕ) (A B : Op D q) : Prop where
  apply : ∀ {r : ℕ} {v w : Vector D q}, r+d < q → Corr U r v w → Corr U (r+d) (A *ᵥ v) (B *ᵥ w)

namespace Paired

variable {A B F G : Op D q}

theorem weaken (h : Paired U r A B) (hrs : r ≤ s) : Paired U s A B :=
  ⟨fun hs h' => (h.apply (by omega) h').up (by omega)⟩

theorem coordinate (U : Matrix.unitaryGroup D ℝ) (i : D) :
    Paired U 1 (rotated U q i) (act (jacobi q) i) :=
  ⟨fun h h' => h'.shift (by omega) i⟩

theorem zero (U : Matrix.unitaryGroup D ℝ) (r : ℕ) : Paired U r (0 : Op D q) 0 := by
  constructor
  intro t v w _ _
  rw [zero_mulVec,zero_mulVec]
  exact Corr.zero _ _

theorem add (h : Paired U r A B) (h' : Paired U r F G) : Paired U r (A+F) (B+G) := by
  constructor
  intro t v w ht hw
  rw [add_mulVec,add_mulVec]
  exact (h.apply ht hw).add (h'.apply ht hw)

theorem smul (h : Paired U r A B) (c : ℝ) : Paired U r (c • A) (c • B) := by
  constructor
  intro t v w ht hw
  rw [smul_mulVec,smul_mulVec]
  exact (h.apply ht hw).scale c

theorem sub (h : Paired U r A B) (h' : Paired U r F G) : Paired U r (A-F) (B-G) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (h'.smul (-1))

theorem mul (h : Paired U r A B) (h' : Paired U s F G) : Paired U (r+s) (A*F) (B*G) := by
  constructor
  intro t v w ht hw
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact (h.apply (by omega) (h'.apply (by omega) hw)).up (by omega)

theorem sq (h : Paired U r A B) : Paired U (r+r) (A^2) (B^2) := by
  rw [pow_two,pow_two]
  exact h.mul h

theorem sum {ι : Type*} [Fintype ι] {a b : ι → Op D q}
    (h : ∀ i, Paired U r (a i) (b i)) : Paired U r (∑ i, a i) (∑ i, b i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using (zero (q := q) U r)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

end Paired
end ProofAtlas.Nirenberg.Spectral.Ladder
