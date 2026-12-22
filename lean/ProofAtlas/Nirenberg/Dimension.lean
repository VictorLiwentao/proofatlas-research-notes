module

public import ProofAtlas.Nirenberg.Spectral
public import Mathlib.Data.Sym.Card

/-! # Exact number of retained Hermite modes -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral

open Data

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- Count one extra symbol for each unused degree. -/
def counts (x : Low I n) : Option (Option I) → ℕ
  | none => n^3 - ∑ j, (x.val j).val
  | some i => (x.val i).val

omit [DecidableEq I] in
theorem sum_counts (x : Low I n) : ∑ j, counts x j = n^3 := by
  rw [Fintype.sum_option]
  exact Nat.sub_add_cancel x.property

def record (x : Low I n) : Sym (Option (Option I)) (n^3) := by
  refine Sym.mk (∑ j, Multiset.replicate (counts x j) j) ?_
  simpa only [Multiset.card_sum, Multiset.card_replicate] using sum_counts x

theorem count_record (x : Low I n) (i : Option (Option I)) :
    (record x).val.count i = counts x i := by
  change (∑ j, Multiset.replicate (counts x j) j).count i = _
  simp only [Multiset.count_sum',Multiset.count_replicate, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

theorem sum_record (s : Sym (Option (Option I)) (n^3)) :
    s.val.count none + ∑ j, s.val.count (some j) = n^3 := by
  rw [← Fintype.sum_option (fun i => s.val.count i)]
  exact (Multiset.sum_count_eq_card (fun i _ => Finset.mem_univ i)).trans s.property

def recover (s : Sym (Option (Option I)) (n^3)) : Low I n := by
  have he := sum_record s
  refine ⟨fun j => ⟨s.val.count (some j),?_⟩, ?_⟩
  · have h := Finset.single_le_sum (f := fun j => s.val.count (some j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · dsimp only
    omega

def lowSym (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    Low I n ≃ Sym (Option (Option I)) (n^3) where
  toFun := record
  invFun := recover
  left_inv x := by
    apply Subtype.ext
    ext i
    exact count_record x (some i)
  right_inv s := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro i
    rw [count_record]
    cases i with
    | none =>
      have he := sum_record s
      change n^3 - (∑ j, s.val.count (some j)) = s.val.count none
      omega
    | some j => rfl

theorem card_low (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    Fintype.card (Low I n) = (n^3 + Fintype.card (Option I)).choose (Fintype.card (Option I)) := by
  rw [Fintype.card_congr (lowSym I n), Sym.card_sym_eq_choose, Fintype.card_option]
  rw [show Fintype.card (Option I) + 1 + n^3 - 1 = n^3 + Fintype.card (Option I) by omega]
  exact Nat.choose_symm_add

theorem hermite_dimension (n : ℕ) :
    Fintype.card (Low (Coherent.Mode n) n) = (n^3 + ((n+1)^2+1)).choose ((n+1)^2+1) := by
  rw [card_low,Fintype.card_option,Coherent.card_mode]

end ProofAtlas.Nirenberg.Spectral
