module

public import ProofAtlas.LiebOxford.Compression
public import ProofAtlas.LiebOxford.Density

/-!
# Equal-weight arrays in §6.3 of the Lieb–Oxford draft

Compression precedes rounding. The bound for the direct term is proportional
to the original cell mass, so it sums over arbitrary finite families of cubes.
-/

@[expose] public section

noncomputable section

open Finset

namespace ProofAtlas.LiebOxford

/-- Place the prescribed multiplicities into an actual array, filling unused
positions with the empty row. -/
private theorem realize_multiplicities {R : Type*} [Fintype R] (empty : R) (a : R → ℕ)
    (Q : ℕ) (h : ∑ i, a i ≤ Q) :
    ∃ w : Fin Q → R, ∀ f : R → ℝ, f empty = 0 → ∑ j, f (w j) = ∑ i, (a i : ℝ) * f i := by
  classical
  let b := fun i => a i + if i = empty then Q - ∑ j, a j else 0
  have hb : ∑ i, b i = Q := by
    simp only [b, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    omega
  let e : Fin Q ≃ Σ i, Fin (b i) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, hb])
  refine ⟨fun j => (e j).1, fun f hf => ?_⟩
  have he := e.sum_comp (fun z => f z.1)
  rw [Fintype.sum_sigma] at he
  refine he.trans (sum_congr rfl fun i _ => ?_)
  by_cases hi : i = empty <;> simp [b, hi, hf]

/-- Rounding decreases each nonnegative statistic vanishing at the empty row.
The loss for a statistic bounded by K is at most K times the support size
divided by the array length. -/
private theorem round_distribution {R : Type*} [Fintype R] (empty : R) (p : R → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hprob : (∑ i, p i) = 1) (Q : ℕ) (hQ : 0 < Q) :
    ∃ w : Fin Q → R, ∀ f : R → ℝ, f empty = 0 → (∀ i, 0 ≤ f i) →
      (∑ j, f (w j)) / Q ≤ ∑ i, p i * f i ∧
      ∀ K : ℝ, (∀ i, f i ≤ K) →
        (∑ i, p i * f i) - (∑ j, f (w j)) / Q ≤
          K * (univ.filter fun i => 0 < p i).card / Q := by
  let a := fun i => ⌊p i * Q⌋₊
  have ha (i) : (a i : ℝ) ≤ p i * Q :=
    Nat.floor_le (mul_nonneg (hp i) (Nat.cast_nonneg _))
  have hsum : ∑ i, a i ≤ Q := by
    have h := sum_le_sum (s := univ) (fun i _ => ha i)
    rw [← Nat.cast_sum, ← sum_mul, hprob, one_mul] at h
    exact_mod_cast h
  obtain ⟨w, hw⟩ := realize_multiplicities empty a Q hsum
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  refine ⟨w, ?_⟩
  intro f he hf
  rw [hw f he]
  constructor
  · rw [div_le_iff₀ hQ', sum_mul]
    exact sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_right (ha i) (hf i)).trans_eq (mul_right_comm _ _ _)
  intro K hbound
  rw [sub_div' hQ'.ne', div_le_div_iff_of_pos_right hQ', sum_mul, ← sum_sub_distrib]
  let S := univ.filter fun i => 0 < p i
  let v (i) := p i * f i * Q - (a i : ℝ) * f i
  have hS : ∑ i ∈ S, v i = ∑ i, v i := by
    refine sum_filter_of_ne fun i _ hi => ?_
    exact (hp i).lt_of_ne fun h => hi (by simp [v, a, ← h])
  rw [← hS]
  have hle (i) (_ : i ∈ S) : v i ≤ K := by
    rw [show v i = (p i * Q - a i) * f i from by unfold v; ring]
    have h1 : p i * Q - a i ≤ 1 := sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
    exact (mul_le_of_le_one_left (hf i) h1).trans (hbound i)
  simpa only [nsmul_eq_mul, mul_comm K] using sum_le_card_nsmul S v K hle

namespace Grid

variable (g : Grid)

abbrev Row := Fin g.K → Option g.Cell

def rowCount (r : g.Row) (i : g.Cell) : ℝ :=
  ∑ u, if r u = some i then 1 else 0

def rowPairs (r : g.Row) : ℝ :=
  ∑ u, ∑ v, if u < v then (g.pair (r u) (r v) : ℝ) else 0

def meanCount (p : g.Row → ℝ) (i : g.Cell) : ℝ :=
  ∑ r, p r * g.rowCount r i

def rowG (p : g.Row → ℝ) : ℝ :=
  (∑ i, ∑ j, g.meanCount p i * g.meanCount p j * (g.A i j : ℝ)) / 2 -
  ∑ r, p r * g.rowPairs r

def rowH (p : g.Row → ℝ) : ℝ :=
  (∑ i, (g.meanCount p i) ^ (4/3 : ℝ)) / g.h

theorem rowCount_nonneg (r : g.Row) (i : g.Cell) : 0 ≤ g.rowCount r i :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem rowCount_total (r : g.Row) : ∑ i, g.rowCount r i ≤ g.K := by
  unfold rowCount
  rw [sum_comm]
  have h (u : Fin g.K) (_ : u ∈ univ) : (∑ i, if r u = some i then (1:ℝ) else 0) ≤ 1 := by
    cases r u <;> simp
  simpa using sum_le_sum h

theorem rowPairs_nonneg (r : g.Row) : 0 ≤ g.rowPairs r := by
  have hs := g.s_pos
  refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
  split
  · cases r u <;> cases r v <;> simp only [pair, B] <;> push_cast <;> positivity
  · exact le_rfl

theorem count_sum (w : g.Word) (i : g.Cell) :
    (g.count w i : ℝ) = ∑ a, g.rowCount (w a) i := by
  simp only [count, rowCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem pairSum_sum (w : g.Word) :
    (g.pairSum w : ℝ) = ∑ a, g.rowPairs (w a) := by
  simp only [pairSum, rowPairs, Rat.cast_sum, apply_ite Rat.cast, Rat.cast_zero]

theorem cell_card : Fintype.card g.Cell = g.side ^ 3 := by
  simp only [Cell, Fintype.card_prod, Fintype.card_fin]
  ring

/-- An array of exactly Q equally weighted rows with no increase in any cell
mean or expected pair cost. The third bound is on total lost mass. -/
theorem equal_weight_array (p : g.Row → ℝ) (hp : ∀ i, 0 ≤ p i) (hprob : (∑ i, p i) = 1) :
    ∃ w : g.Word, (∀ i, (g.count w i : ℝ) / g.Q ≤ g.meanCount p i) ∧
      (g.pairSum w : ℝ) / g.Q ≤ ∑ i, p i * g.rowPairs i ∧
      ∑ i, (g.meanCount p i - (g.count w i : ℝ) / g.Q) ≤
        (g.K : ℝ) * ((g.side : ℝ)^3 + 1) / g.Q := by
  obtain ⟨q, hq, hmass, hc, hle, hcard, _⟩ := compress_rows p g.rowCount g.rowPairs hp hprob
  let e : g.Row := fun _ => none
  obtain ⟨w, hw⟩ := round_distribution e q hq hmass g.Q (Nat.zero_lt_of_lt g.hQ)
  have hz (i) : g.rowCount e i = 0 := by simp [e, rowCount]
  refine ⟨w, fun i => ?_, ?_, ?_⟩
  · rw [g.count_sum, meanCount, ← hc i]
    exact (hw _ (hz i) (fun r => g.rowCount_nonneg r i)).1
  · rw [g.pairSum_sum]
    exact (hw g.rowPairs (by simp [e, rowPairs, pair]) g.rowPairs_nonneg).1.trans hle
  · let mass := fun r => ∑ i, g.rowCount r i
    have h := (hw mass (by simp [mass, hz]) (fun r =>
      sum_nonneg (fun i _ => g.rowCount_nonneg r i))).2 g.K g.rowCount_total
    have htot : ∑ i, g.meanCount p i = ∑ r, q r * mass r := by
      simp only [meanCount, ← hc, mass, mul_sum]
      rw [sum_comm]
    have he : ∑ i, (g.count w i : ℝ) / g.Q = (∑ a, mass (w a)) / g.Q := by
      rw [← sum_div]
      simp only [count_sum, mass]
      rw [sum_comm]
    rw [sum_sub_distrib, htot, he]
    refine h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    rw [cell_card] at hcard
    exact_mod_cast hcard


private theorem row_direct_loss (x y : g.Cell → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hle : ∀ i, y i ≤ x i) :
    (∑ i, ∑ j, x i * x j * (g.A i j : ℝ)) / 2 -
    (∑ i, ∑ j, y i * y j * (g.A i j : ℝ)) / 2 ≤
      (∑ i, x i) * (∑ i, (x i - y i)) / (2 * (g.s : ℝ)) := by
  have hs := g.s_pos
  have hA (i j : g.Cell) : (g.A i j : ℝ) ≤ 1 / (2 * (g.s : ℝ)) := by
    have hh := g.h_pos
    unfold A radius
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left (by positivity))
  rw [← sub_div, sum_sub_distrib]
  calc
    _ ≤ (((∑ i, x i)^2 - (∑ i, y i)^2) * (1 / (2 * (g.s : ℝ)))) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simp only [sq, ← sum_sub_distrib, sum_mul, mul_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← sub_mul, mul_comm (x j) (x i), mul_comm (y j) (y i)]
      exact mul_le_mul_of_nonneg_left (hA i j) (sub_nonneg.mpr
        (mul_le_mul (hle i) (hle j) (hy j) ((hy i).trans (hle i))))
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg ((∑ i, x i) - (∑ i, y i))]

private theorem array_G (w : g.Word) :
    (g.G w : ℝ) =
      (∑ i, ∑ j, ((g.count w i : ℝ) / g.Q) * ((g.count w j : ℝ) / g.Q) *
        (g.A i j : ℝ)) / 2 - (g.pairSum w : ℝ) / g.Q := by
  simp only [G, directSum, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_sum,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, sum_div]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- The full discrete rounding inequality at one cube, with a loss proportional
to the mass in that cube. It applies to arbitrary row laws, with repeated
letters and a possible empty row. -/
theorem round_row_law (p : g.Row → ℝ) (hp : ∀ i, 0 ≤ p i) (hprob : (∑ i, p i) = 1) :
    ∃ w : g.Word, g.H w ≤ g.rowH p ∧
      g.rowG p ≤ (g.G w : ℝ) + (∑ i, g.meanCount p i) *
        ((g.K : ℝ) * ((g.side : ℝ)^3 + 1)) / (2 * g.s * g.Q) := by
  obtain ⟨w, hc, hpair, hmass⟩ := g.equal_weight_array p hp hprob
  refine ⟨w, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      Real.rpow_le_rpow (by positivity) (hc i) (by norm_num)) g.h_pos.le
  · have hnonneg : 0 ≤ ∑ i, g.meanCount p i :=
      sum_nonneg fun i _ => le_trans (by positivity) (hc i)
    have h := g.row_direct_loss (g.meanCount p) (fun i => (g.count w i : ℝ) / g.Q)
      (fun _ => by positivity) hc
    have hs := g.s_pos
    have h' := h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass hnonneg) (by positivity))
    rw [← mul_div_assoc, ← div_mul_eq_div_div_swap] at h'
    rw [g.array_G, rowG]
    linarith

/-- All cubes can be rounded simultaneously. -/
theorem round_family {C : Type*} [Fintype C] (p : C → g.Row → ℝ)
    (hp : ∀ c i, 0 ≤ p c i) (hprob : ∀ c, (∑ i, p c i) = 1) :
    ∃ w : C → g.Word, (∑ c, g.H (w c)) ≤ ∑ c, g.rowH (p c) ∧
      (∑ c, g.rowG (p c)) ≤ (∑ c, (g.G (w c) : ℝ)) +
        (∑ c, ∑ i, g.meanCount (p c) i) * ((g.K : ℝ) * ((g.side : ℝ)^3 + 1)) /
          (2 * g.s * g.Q) := by
  choose w hH hG using fun c => g.round_row_law (p c) (hp c) (hprob c)
  refine ⟨w, sum_le_sum fun c _ => hH c, ?_⟩
  simpa only [sum_add_distrib, ← sum_div, ← sum_mul] using sum_le_sum (s := univ) (fun c _ => hG c)

end Grid

/-- The rounding loss in §6.3 is at most 1/(2t) on the entire family. -/
theorem round_level_family (n : ℕ) {C : Type*} [Fintype C] (p : C → (level n).Row → ℝ)
    (hp : ∀ c i, 0 ≤ p c i) (hprob : ∀ c, (∑ i, p c i) = 1)
    (hm : (∑ c, ∑ i, (level n).meanCount (p c) i) ≤ ((level n).t : ℝ)^3) :
    ∃ w : C → (level n).Word,
      (∑ c, (level n).H (w c)) ≤ ∑ c, (level n).rowH (p c) ∧
      (∑ c, (level n).rowG (p c)) ≤ (∑ c, ((level n).G (w c) : ℝ)) + 1 / (2 * (level n).t) := by
  let g := level n
  obtain ⟨w, hw, hbound⟩ := g.round_family p hp hprob
  refine ⟨w, hw, hbound.trans (add_le_add le_rfl ?_)⟩
  have hq := Nat.zero_lt_of_lt g.hQ
  have hs := g.s_pos
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
    (by positivity)).trans_eq ?_
  have heQ : (g.Q : ℝ) = (g.K : ℝ) * ((g.side : ℝ)^3 + 1) * (g.t : ℝ)^6 := by
    simp [g, level]
  have hes : (g.s : ℝ) = 1 / (g.t : ℝ)^2 := by simp [g, level]
  have hk := g.hK
  have ht := g.ht
  rw [heQ, hes]
  change (g.t : ℝ)^3 * _ / _ = 1 / (2 * g.t)
  field_simp

end ProofAtlas.LiebOxford
