module

public import ProofAtlas.LiebOxford.Density

/-! # Exact normalization checks for the array formula, §7.3

Each occupied row may choose its own slot. A repeated letter in two
different slots of a single row incurs one pair cost.
-/

@[expose] public section
namespace ProofAtlas.LiebOxford.Grid
open Finset

variable (g : Grid)

def blank : g.Word := fun _ _ => none

theorem blank_check :
    (∀ j, g.count g.blank j = 0) ∧ g.pairSum g.blank = 0 ∧
    g.directSum g.blank = 0 ∧ g.G g.blank = 0 ∧ g.Hhat g.blank = 0 ∧
    g.score g.blank = 0 := by
  simp [score,G,Hhat,directSum,count,pairSum,blank,pair]

/-- One copy of i on each selected row, in arbitrary slots. -/
def placed (i : g.Cell) (R : Finset (Fin g.Q)) (u : Fin g.Q → Fin g.K) : g.Word :=
  fun a v => if a ∈ R ∧ v = u a then some i else none

theorem placed_count (i j : g.Cell) (R : Finset (Fin g.Q)) (u : Fin g.Q → Fin g.K) :
    g.count (g.placed i R u) j = if i = j then R.card else 0 := by
  have hrow (a : Fin g.Q) :
      (∑ v, if g.placed i R u a v = some j then 1 else 0 : ℕ) =
        if a ∈ R then if i = j then 1 else 0 else 0 := by
    rw [sum_eq_single (u a)]
    · by_cases h : a ∈ R <;> simp [placed,h]
    · intro v _ hv
      simp [placed,hv]
    · simp
  unfold count
  simp_rw [hrow]
  by_cases hij : i = j <;> simp [hij]

theorem placed_pairSum (i : g.Cell) (R : Finset (Fin g.Q)) (u : Fin g.Q → Fin g.K) :
    g.pairSum (g.placed i R u) = 0 := by
  refine sum_eq_zero fun a _ => sum_eq_zero fun v _ => sum_eq_zero fun w _ => ?_
  by_cases ha : a ∈ R
  · by_cases hv : v = u a <;> by_cases hw : w = u a <;> simp [placed,ha,hv,hw,pair]
  simp [placed,ha,pair]

theorem placed_eq_sparse (i : g.Cell) (R : Finset (Fin g.Q)) (u : Fin g.Q → Fin g.K) :
    g.G (g.placed i R u) = g.G (g.sparse i R) ∧
    g.Hhat (g.placed i R u) = g.Hhat (g.sparse i R) ∧
    g.score (g.placed i R u) = g.score (g.sparse i R) := by
  simp only [score,G,Hhat,directSum,placed_count,sparse_count,placed_pairSum,sparse_pairSum,
    and_self]

theorem all_rows_check (i : g.Cell) (u : Fin g.Q → Fin g.K) :
    let w := g.placed i univ u
    g.count w i = g.Q ∧ g.pairSum w = 0 ∧ g.G w = g.A i i / 2 ∧
      g.Hhat w = 1/g.h ∧ g.score w = g.h / (2*(3*g.h+2*g.s)) := by
  have hQ : 0 < (g.Q : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt g.hQ
  have hH := g.hh
  have hS := g.hs
  obtain ⟨h₁,h₂,h₃⟩ := g.placed_eq_sparse i univ u
  dsimp only
  rw [placed_count,ite_eq_left (rfl : i = i),card_univ,Fintype.card_fin,placed_pairSum,h₁,h₂,h₃,full_score,
    G,sparse_pairSum,sparse_directSum,sparse_Hhat,card_univ,Fintype.card_fin,← pow_succ,
    ceilCubeRoot_cube]
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
  · rw [A,radius_self,zero_add]
    field_simp

theorem rounded_two_thirds (Q : ℕ) :
    ceilCubeRoot (Q^2) = ⌈(Q:ℝ)^(2/3:ℝ)⌉₊ := by
  have h := ceilCubeRoot_bounds (Q^2)
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)] at h
  norm_num at h
  apply le_antisymm
  · have hl := Nat.le_ceil ((Q:ℝ)^(2/3:ℝ))
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h.2.trans_le (add_le_add_left hl 1))
  exact Nat.ceil_le.mpr h.1

theorem one_slot_check (i : g.Cell) (a : Fin g.Q) (v : Fin g.K) :
    let w := g.placed i {a} (fun _ => v)
    g.count w i = 1 ∧ g.pairSum w = 0 ∧ g.G w = g.A i i / (2*(g.Q:ℚ)^2) ∧
      g.Hhat w = (⌈(g.Q:ℝ)^(2/3:ℝ)⌉₊ : ℚ) / (g.h*(g.Q:ℚ)^2) ∧
      g.score w = (g.h * g.A i i / 2) / (⌈(g.Q:ℝ)^(2/3:ℝ)⌉₊ : ℚ) := by
  obtain ⟨h₁,h₂,h₃⟩ := g.placed_eq_sparse i {a} (fun _ => v)
  dsimp only
  rw [placed_count,placed_pairSum,h₁,h₂,h₃,rare_score,G,sparse_directSum,sparse_pairSum,sparse_Hhat]
  simp [rounded_two_thirds]


/-- Contribution of a repeated letter, regardless of all other entries. -/
theorem repeated_charge {w : g.Word} {a : Fin g.Q} {u v : Fin g.K} {i : g.Cell}
    (huv : u < v) (hu : w a u = some i) (hv : w a v = some i) :
    (if u < v then g.pair (w a u) (w a v) else 0) / g.Q = 2 / (g.s * g.Q) := by
  have hH := g.hh
  have hS := g.hs
  rw [ite_eq_left huv,hu,hv,pair,B,radius_self,max_eq_left (by linarith)]
  ring

def repeated (i : g.Cell) (a : Fin g.Q) (u v : Fin g.K) : g.Word :=
  fun b j => if b = a ∧ (j = u ∨ j = v) then some i else none

theorem repeated_count (i j : g.Cell) (a : Fin g.Q) {u v : Fin g.K} (huv : u < v) :
    g.count (g.repeated i a u v) j = if i = j then 2 else 0 := by
  unfold count
  rw [sum_eq_single a]
  · have he (w : Fin g.K) :
        (if g.repeated i a u v a w = some j then 1 else 0 : ℕ) =
        (if w = u then if i = j then 1 else 0 else 0) +
        (if w = v then if i = j then 1 else 0 else 0) := by
      by_cases hw : w = u
      · simp [repeated,hw,huv.ne]
      by_cases hw' : w = v <;> simp [repeated,hw,hw',huv.ne']
    simp_rw [he]
    rw [sum_add_distrib]
    by_cases hij : i = j <;> simp [hij]
  · intro b _ hb
    simp [repeated,hb]
  · simp

theorem repeated_pairSum (i : g.Cell) (a : Fin g.Q) {u v : Fin g.K} (huv : u < v) :
    g.pairSum (g.repeated i a u v) / g.Q = 2 / (g.s * g.Q) := by
  unfold pairSum
  rw [sum_eq_single a]
  · rw [sum_eq_single u]
    · rw [sum_eq_single v]
      · exact g.repeated_charge (i := i) huv (by simp [repeated]) (by simp [repeated])
      · intro w _ hw
        by_cases hw' : w = u <;> simp [repeated,hw,hw',pair]
      · simp
    · intro j _ hj
      by_cases hj' : j = v
      · subst j
        refine sum_eq_zero fun w _ => ?_
        by_cases hv : v < w
        · simp [repeated,(huv.trans hv).ne',hv.ne',pair]
        simp [hv]
      simp [repeated,hj,hj',pair]
    · simp
  · intro b _ hb
    simp [repeated,hb,pair]
  · simp

theorem repeated_check (i : g.Cell) (a : Fin g.Q) {u v : Fin g.K} (huv : u < v) :
    let w := g.repeated i a u v
    g.count w i = 2 ∧ g.pairSum w / g.Q = 2 / (g.s * g.Q) ∧
    g.G w = 2 * g.A i i / (g.Q:ℚ)^2 - 2 / (g.s * g.Q) ∧
    g.Hhat w = 2 * ceilCubeRoot (g.Q^2*2) / (g.h * (g.Q:ℚ)^2) ∧ g.score w = 0 := by
  let w := g.repeated i a u v
  have hD : g.directSum w = 4 * g.A i i := by
    unfold directSum
    rw [sum_eq_single i]
    · rw [sum_eq_single i]
      · norm_num [w,g.repeated_count _ _ _ huv]
      · intro j _ hj
        simp [w,g.repeated_count _ _ _ huv,hj.symm]
      · simp
    · intro j _ hj
      simp [w,g.repeated_count _ _ _ huv,hj.symm]
    · simp
  have hG : g.G w = 2 * g.A i i / (g.Q:ℚ)^2 - 2 / (g.s * g.Q) := by
    rw [G,hD,g.repeated_pairSum _ _ huv]
    ring
  refine ⟨by simp [g.repeated_count _ _ _ huv],g.repeated_pairSum i a huv,hG,?_,?_⟩
  · unfold Hhat
    rw [sum_eq_single i]
    · simp [g.repeated_count _ _ _ huv]
    · intro j _ hj
      simp [g.repeated_count _ _ _ huv,hj.symm]
    · simp
  have hQ : 1 < (g.Q:ℚ) := by exact_mod_cast g.hQ
  have hH := g.hh
  have hS := g.hs
  have hneg : g.G w ≤ 0 := by
    rw [hG,sub_nonpos,A,radius_self,zero_add]
    have hp : 0 < (g.Q:ℚ) := zero_lt_one.trans hQ
    field_simp
    nlinarith
  rw [score,max_eq_right hneg,zero_div]

end ProofAtlas.LiebOxford.Grid
