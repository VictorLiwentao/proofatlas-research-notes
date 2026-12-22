module

public import ProofAtlas.LiebOxford.Cells
public import ProofAtlas.LiebOxford.Rounding
public import ProofAtlas.LiebOxford.Transfer
public import Mathlib.Data.Finset.Sort

/-!
# Encoding a bounded-count law in one cube

Active labels are placed in increasing order. The empty symbol contributes
neither an intensity nor a pair cost.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace ProofAtlas.LiebOxford.Grid

variable (g : Grid) {n : ℕ}

def slots (s : Finset (Fin n)) (hs : s.card ≤ g.K) : s ↪o Fin g.K :=
  (s.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb hs)

def pack (s : Finset (Fin n)) (hs : s.card ≤ g.K) (v : Fin n → Option g.Cell) :
    g.Row := Function.extend (g.slots s hs) (fun a => v a.1) (fun _ => none)

private theorem pack_sum (s : Finset (Fin n)) (hs : s.card ≤ g.K) (v : Fin n → Option g.Cell)
    (f : Fin g.K → Option g.Cell → ℝ) (hf : ∀ u, f u none = 0) :
    ∑ u, f u (g.pack s hs v u) = ∑ a : s, f (g.slots s hs a) (v a.1) := by
  let e := g.slots s hs
  have hnot (u) (_ : u ∈ univ) (hu : u ∉ univ.image e) : f u (g.pack s hs v u) = 0 := by
    have h : ¬∃ a, e a = u := by simpa using hu
    unfold pack
    rw [Function.extend_apply' _ _ _ h, hf]
  rw [← sum_subset (subset_univ (univ.image e)) hnot, sum_image e.injective.injOn]
  exact sum_congr rfl fun a _ => by
    change f (e a) (Function.extend e _ _ (e a)) = _
    rw [e.injective.extend_apply]

theorem pack_count (s : Finset (Fin n)) (hs : s.card ≤ g.K) (v : Fin n → Option g.Cell)
    (i : g.Cell) :
    g.rowCount (g.pack s hs v) i = ∑ j ∈ s, if v j = some i then (1 : ℝ) else 0 := by
  rw [rowCount, g.pack_sum s hs v (fun _ a => if a = some i then 1 else 0) (by simp)]
  exact s.sum_attach (fun j => if v j = some i then 1 else 0)

theorem pack_pairs (s : Finset (Fin n)) (hs : s.card ≤ g.K) (v : Fin n → Option g.Cell) :
    g.rowPairs (g.pack s hs v) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then (g.pair (v i) (v j) : ℝ) else 0 := by
  let w := g.pack s hs v
  let e := g.slots s hs
  have hz (i : Option g.Cell) : g.pair i none = 0 := by cases i <;> rfl
  rw [rowPairs, g.pack_sum s hs v (fun u a =>
    ∑ k, if u < k then (g.pair a (w k) : ℝ) else 0) (by simp [pair])]
  rw [← s.sum_attach]
  refine sum_congr rfl fun a _ => ?_
  rw [g.pack_sum s hs v (fun k b => if e a < k then (g.pair (v a) b : ℝ) else 0)
    (by simp [hz]), ← s.sum_attach]
  exact sum_congr rfl fun b _ => by simp [e]


/-- The half-open box consisting of all cells. -/
def box (z : Point) : Set Point :=
  {x | ∀ k, x k ∈ Set.Ico (z k) (z k + (g.h : ℝ) * g.side)}

theorem box_eq (z : Point) : g.box z = ⋃ i, g.cube z i := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    let q := fun k => (x k - z k) / (g.h : ℝ)
    have hq (k) : 0 ≤ q k := div_nonneg (sub_nonneg.mpr (hx k).1) g.h_pos.le
    have ht (k) : ⌊q k⌋₊ < g.side := by
      rw [Nat.floor_lt (hq k), show q k = _ from rfl, div_lt_iff₀ g.h_pos]
      linarith [(hx k).2]
    let i := fun k : Fin 3 => (⟨⌊q k⌋₊, ht k⟩ : Fin g.side)
    refine ⟨(i 0, i 1, i 2), (g.mem_cube z x _).mpr ?_⟩
    intro k
    have he : g.index (i 0, i 1, i 2) k = ⌊q k⌋₊ := by fin_cases k <;> rfl
    rw [he]
    have hl := (le_div_iff₀ g.h_pos).mp (Nat.floor_le (hq k))
    have hr := (div_lt_iff₀ g.h_pos).mp (Nat.lt_floor_add_one (q k))
    constructor <;> linarith
  · rintro ⟨i, hi⟩ k
    obtain ⟨hl, hr⟩ := (g.mem_cube z x i).mp hi k
    have ht : g.index i k + 1 ≤ g.side := by
      fin_cases k
      · exact i.1.isLt
      · exact i.2.1.isLt
      · exact i.2.2.isLt
    have ht' : (g.index i k : ℝ) + 1 ≤ g.side := by exact_mod_cast ht
    exact ⟨(le_add_of_nonneg_right (mul_nonneg g.h_pos.le (Nat.cast_nonneg _))).trans hl,
      hr.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht' g.h_pos.le))⟩

theorem measurableSet_box (z : Point) : MeasurableSet (g.box z) := by
  rw [box_eq]
  exact MeasurableSet.iUnion (g.measurableSet_cube z)

def cellLabel (z x : Point) : Option g.Cell := by
  classical
  exact if h : ∃ i, x ∈ g.cube z i then some h.choose else none

theorem cellLabel_eq_some (z x : Point) (i : g.Cell) :
    g.cellLabel z x = some i ↔ x ∈ g.cube z i := by
  classical
  unfold cellLabel
  split
  next h =>
    rw [Option.some.injEq]
    refine ⟨fun e => e ▸ h.choose_spec, fun hi => ?_⟩
    by_contra he
    exact Set.disjoint_left.mp (g.cubes_disjoint z he) h.choose_spec hi
  next h => exact ⟨by simp, fun hi => (h ⟨i, hi⟩).elim⟩

theorem cellLabel_eq_none (z x : Point) : g.cellLabel z x = none ↔ x ∉ g.box z := by
  classical
  rw [box_eq, Set.mem_iUnion]
  unfold cellLabel
  split <;> simp_all

local instance : MeasurableSpace (Option g.Cell) := ⊤

theorem measurable_cellLabel (z : Point) : Measurable (g.cellLabel z) := by
  apply measurable_to_countable
  intro x
  cases g.cellLabel z x with
  | none =>
    simp only [Set.preimage, Set.mem_singleton_iff, cellLabel_eq_none]
    exact
      (g.measurableSet_box z).compl
  | some i =>
    simp only [Set.preimage, Set.mem_singleton_iff, cellLabel_eq_some]
    exact
      g.measurableSet_cube z i

/-- On configurations with at most K active labels, pack the labels into the
first slots of a length-K row. The value on other configurations is unused. -/
def encode (z : Point) (c : Transfer.Config Point n) : g.Row :=
  if h : c.1.card ≤ g.K then g.pack c.1 h (g.cellLabel z ∘ c.2) else fun _ => none

theorem measurable_encode (z : Point) : Measurable (g.encode (n := n) z) := by
  apply measurable_from_prod_countable_right
  intro s
  unfold encode
  dsimp only
  by_cases hs : s.card ≤ g.K
  swap
  · simp only [hs, dite_false]
    exact measurable_const
  simp only [hs, dite_true]
  rw [measurable_pi_iff]
  intro u
  by_cases h : ∃ a, g.slots s hs a = u
  · obtain ⟨a, rfl⟩ := h
    simp only [pack, (g.slots s hs).injective.extend_apply]
    exact (g.measurable_cellLabel z).comp (measurable_pi_apply a.val)
  · simp only [pack, Function.extend_apply' _ _ _ h]
    exact measurable_const

open Transfer

theorem encode_count (z : Point) (c : Config Point n) (hc : c.1.card ≤ g.K) (i : g.Cell) :
    ENNReal.ofReal (g.rowCount (g.encode z c) i) =
      test ((g.cube z i).indicator 1) c := by
  rw [encode, dite_eq_left hc, pack_count, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => by split <;> norm_num)]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : c.2 j ∈ g.cube z i <;> simp [cellLabel_eq_some, hj]


/-- Half the error per unordered pair. -/
def halfLoss : ℝ≥0∞ := ENNReal.ofReal (10 * (g.h : ℝ) / g.s^2)

private theorem snapped_pair (z x y : Point) :
    ENNReal.ofReal (g.pair (g.cellLabel z x) (g.cellLabel z y)) ≤
    coulomb x y + (g.halfLoss + g.halfLoss) := by
  by_cases h : x = y
  · simp [h]
  cases hx : g.cellLabel z x with
  | none => simp [pair]
  | some i =>
    cases hy : g.cellLabel z y with
    | none => simp [pair]
    | some j =>
      have hv := dist_pos.mpr h
      have hh := g.h_pos
      have hs := g.s_pos
      have hle := (B_bounds ((g.cellLabel_eq_some z x i).mp hx)
        ((g.cellLabel_eq_some z y j).mp hy) h).2
      refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
      rw [show 20 * (g.h : ℝ) / g.s ^ 2 = 10 * (g.h : ℝ) / g.s ^ 2 +
          10 * (g.h : ℝ) / g.s ^ 2 by ring, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), one_div, ENNReal.ofReal_inv_of_pos hv,
          coulomb, edist_dist]
      rfl

private theorem total_loss (a : ℝ≥0∞) (s : Finset (Fin n)) :
    (∑ i ∈ s, ∑ j ∈ s, if i < j then a + a else 0) ≤
      (s.card : ℝ≥0∞) * (s.card * a) := by
  let w (i j : Fin n) := if i < j then a else 0
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, (w i j + w j i) := by
      rw [show (∑ i ∈ s, ∑ j ∈ s, (w i j + w j i)) =
          (∑ i ∈ s, ∑ j ∈ s, (w i j + w i j)) by
            simp only [sum_add_distrib]
            rw [sum_comm (f := fun i j => w j i)]]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        by_cases h : i < j <;> simp [w, h]
    _ ≤ ∑ _i ∈ s, ∑ _j ∈ s, a := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : i < j
      · simp [w, h, h.not_gt]
      · by_cases h' : j < i <;> simp [w, h, h']
    _ = _ := by simp [nsmul_eq_mul]

/-- The per-configuration snapping estimate. The second factor in the error
uses the actual count in the cube, so the bound also works on empty cubes. -/
theorem encode_pairs (z : Point) (c : Config Point n) (hc : c.1.card ≤ g.K) :
    ENNReal.ofReal (g.rowPairs (g.encode z c)) ≤
      pairEnergyAt c + (g.K * g.halfLoss) * c.1.card := by
  rw [encode, dite_eq_left hc, pack_pairs]
  simp only [Function.comp_apply]
  have hnn (i j) : 0 ≤ (g.pair (g.cellLabel z (c.2 i)) (g.cellLabel z (c.2 j)) : ℝ) := by
    have hs := g.s_pos
    cases g.cellLabel z (c.2 i) <;> cases g.cellLabel z (c.2 j) <;>
      simp only [pair, B] <;> push_cast <;> positivity
  have h0 (i j : Fin n) :
      0 ≤ (if i < j then (g.pair (g.cellLabel z (c.2 i)) (g.cellLabel z (c.2 j)) : ℝ) else 0) := by
    split
    · exact hnn i j
    · exact le_rfl
  have hle := (total_loss g.halfLoss c.1).trans
    (show (c.1.card : ℝ≥0∞) * (c.1.card * g.halfLoss) ≤ (g.K * g.halfLoss) * c.1.card from by
      rw [mul_comm _ (c.1.card : ℝ≥0∞)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hc) zero_le) zero_le)
  refine le_trans ?_ (add_le_add le_rfl hle)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg (fun j _ => h0 i j)),
    pairEnergyAt, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => h0 i j), ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases h : i < j
  · simpa only [h, ite_true, coulomb] using g.snapped_pair z (c.2 i) (c.2 j)
  · simp [h]


/-- The row law of any bounded-count configuration. -/
def rowLaw (z : Point) (P : Measure (Config Point n)) (r : g.Row) : ℝ :=
  (P.map (g.encode z)).real {r}

variable (z : Point) (P : Measure (Config Point n)) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem rowLaw_nonneg (r) : 0 ≤ g.rowLaw z P r := ENNReal.toReal_nonneg

private theorem rowLaw_average (f : g.Row → ℝ) (hf : ∀ r, 0 ≤ f r) :
    ENNReal.ofReal (∑ r, g.rowLaw z P r * f r) =
      ∫⁻ c, ENNReal.ofReal (f (g.encode z c)) ∂P := by
  have hμ : IsProbabilityMeasure (P.map (g.encode z)) :=
    (Measure.isProbabilityMeasure_map_iff (g.measurable_encode z).aemeasurable).mpr inferInstance
  rw [← lintegral_map (measurable_of_finite (fun r => ENNReal.ofReal (f r)))
      (g.measurable_encode z), lintegral_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (g.rowLaw_nonneg z P r) (hf r))]
  refine sum_congr rfl fun r _ => ?_
  rw [ENNReal.ofReal_mul (g.rowLaw_nonneg z P r), rowLaw, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]

theorem rowLaw_sum : ∑ r, g.rowLaw z P r = 1 := by
  have h := g.rowLaw_average z P (fun _ => 1) (fun _ => zero_le_one)
  have h0 : 0 ≤ ∑ r, g.rowLaw z P r := sum_nonneg fun r _ => g.rowLaw_nonneg z P r
  simpa [ENNReal.toReal_ofReal h0] using congrArg ENNReal.toReal h

theorem rowLaw_intensity (hc : ∀ᵐ c ∂P, c.1.card ≤ g.K) (i : g.Cell) :
    ENNReal.ofReal (g.meanCount (g.rowLaw z P) i) =
      ∫⁻ c, test ((g.cube z i).indicator 1) c ∂P := by
  rw [meanCount, g.rowLaw_average z P (fun r => g.rowCount r i) (fun r => g.rowCount_nonneg r i)]
  exact lintegral_congr_ae (hc.mono fun c h => g.encode_count z c h i)

/-- The expected snapped pair cost has the same first-moment error as the
pointwise transfer. This includes arbitrary correlations and repeated letters. -/
theorem rowLaw_cost (hc : ∀ᵐ c ∂P, c.1.card ≤ g.K) :
    ENNReal.ofReal (∑ r, g.rowLaw z P r * g.rowPairs r) ≤
      (∫⁻ c, pairEnergyAt c ∂P) + (g.K * g.halfLoss) * ∫⁻ c, (c.1.card : ℝ≥0∞) ∂P := by
  have hcard : Measurable (fun c : Config Point n => (c.1.card : ℝ≥0∞)) :=
    (measurable_of_countable (fun s : Finset (Fin n) => (s.card : ℝ≥0∞))).comp measurable_fst
  rw [g.rowLaw_average z P g.rowPairs g.rowPairs_nonneg, ← lintegral_const_mul _ hcard,
    ← lintegral_add_left measurable_pairEnergyAt]
  exact lintegral_mono_ae (hc.mono fun c h => g.encode_pairs z c h)


theorem cube_subset_box (i : g.Cell) : g.cube z i ⊆ g.box z := by
  rw [g.box_eq z]
  exact Set.subset_iUnion (g.cube z) i

theorem meanCount_nonneg (p : g.Row → ℝ) (hp : ∀ r, 0 ≤ p r) (i : g.Cell) :
    0 ≤ g.meanCount p i :=
  sum_nonneg fun r _ => mul_nonneg (hp r) (g.rowCount_nonneg r i)

/-- For small fixed particle number the original restriction already fits.
Only the other case needs a transfer. -/
private theorem reduce_for_encoding (L : Law n) {A : Set Point} (hA : MeasurableSet A)
    (M : ℕ) (hM : 0 < M) (hK : min (3 * M) n ≤ g.K)
    (hmass : (volume.withDensity L.ρ) A ≤ M) :
    ∃ ν : Measure (Config Point n), IsProbabilityMeasure ν ∧
      (∀ᵐ c ∂ν, c.1.card ≤ g.K) ∧
      (∀ B, MeasurableSet B →
        (∫⁻ c, test (B.indicator 1) c ∂ν) = (volume.withDensity L.ρ) (A ∩ B)) ∧
      (∫⁻ c, pairEnergyAt c ∂ν) ≤ ∫⁻ c, pairEnergyAt c ∂restrictLaw L A := by
  by_cases hn : n ≤ g.K
  · have hP : IsProbabilityMeasure (restrictLaw L A) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_restrictConfig hA).aemeasurable).mpr L.prob
    refine ⟨restrictLaw L A, hP, ?_, fun _ hB => restrictLaw_intensity L hA hB, le_rfl⟩
    exact Filter.Eventually.of_forall fun c => (card_le_univ c.1).trans (by simpa using hn)
  have h : 3 * M ≤ g.K := (min_le_iff.mp hK).resolve_right hn
  obtain ⟨ν, hν, hc, hi, he⟩ := support_reduction_on L hA M hM hmass
  exact ⟨ν, hν, hc.mono (fun _ h' => h'.1.trans h), hi, he⟩

/-- Encode the restriction of the original law to a measurable piece of a
box. Support reduction can be performed separately in each box. -/
theorem encode_restriction_of_cap (L : Law n) {A : Set Point} (hA : MeasurableSet A)
    (M : ℕ) (hM : 0 < M) (hK : min (3 * M) n ≤ g.K)
    (hmass : (volume.withDensity L.ρ) (A ∩ g.box z) ≤ M) :
    ∃ p : g.Row → ℝ, (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
      (∀ i, ENNReal.ofReal (g.meanCount p i) = (volume.withDensity L.ρ) (A ∩ g.cube z i)) ∧
      ENNReal.ofReal (∑ i, g.meanCount p i) = (volume.withDensity L.ρ) (A ∩ g.box z) ∧
      ENNReal.ofReal (∑ r, p r * g.rowPairs r) ≤
        (∫⁻ c, pairEnergyAt c ∂restrictLaw L (A ∩ g.box z)) +
          (g.K * g.halfLoss) * (volume.withDensity L.ρ) (A ∩ g.box z) := by
  obtain ⟨ν, hν, hcard, hi, he⟩ :=
    g.reduce_for_encoding L (hA.inter (g.measurableSet_box z)) M hM hK hmass
  let p := g.rowLaw z ν
  have hp := g.rowLaw_nonneg z ν
  have hm (i) : ENNReal.ofReal (g.meanCount p i) = (volume.withDensity L.ρ) (A ∩ g.cube z i) := by
    rw [show p = g.rowLaw z ν from rfl, g.rowLaw_intensity z ν hcard, hi _ (g.measurableSet_cube z i),
      Set.inter_assoc, Set.inter_eq_self_of_subset_right (g.cube_subset_box z i)]
  refine ⟨p, hp, g.rowLaw_sum z ν, hm, ?_, ?_⟩
  · have hdis : Pairwise (Function.onFun Disjoint fun i => A ∩ g.cube z i) := by
      intro i j h
      exact (g.cubes_disjoint z h).mono Set.inter_subset_right Set.inter_subset_right
    rw [g.box_eq z, Set.inter_iUnion, measure_iUnion hdis (fun i => hA.inter (g.measurableSet_cube z i)),
      tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun i _ => g.meanCount_nonneg p hp i)]
    exact sum_congr rfl fun i _ => hm i
  · have hmean := hi Set.univ MeasurableSet.univ
    simp [test] at hmean
    refine (g.rowLaw_cost z ν hcard).trans ?_
    rw [hmean]
    exact add_le_add he le_rfl

theorem encode_restriction (L : Law n) {A : Set Point} (hA : MeasurableSet A)
    (M : ℕ) (hM : 0 < M) (hK : 3 * M ≤ g.K)
    (hmass : (volume.withDensity L.ρ) (A ∩ g.box z) ≤ M) :
    ∃ p : g.Row → ℝ, (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
      (∀ i, ENNReal.ofReal (g.meanCount p i) = (volume.withDensity L.ρ) (A ∩ g.cube z i)) ∧
      ENNReal.ofReal (∑ i, g.meanCount p i) = (volume.withDensity L.ρ) (A ∩ g.box z) ∧
      ENNReal.ofReal (∑ r, p r * g.rowPairs r) ≤
        (∫⁻ c, pairEnergyAt c ∂restrictLaw L (A ∩ g.box z)) +
          (g.K * g.halfLoss) * (volume.withDensity L.ρ) (A ∩ g.box z) :=
  g.encode_restriction_of_cap z L hA M hM (min_le_of_left_le hK) hmass

end ProofAtlas.LiebOxford.Grid
