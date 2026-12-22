module

public import ProofAtlas.LiebOxford.Problem
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Support reduction for Coulomb laws

The transfer step of Lemma 4.1 in the Lieb–Oxford draft. A transfer is available
even when the two input configurations share points. We use zero normalization
on a row with a cross collision and put its whole weight on a colliding column.
-/

@[expose] public section

noncomputable section

open Finset

namespace ProofAtlas.LiebOxford.Transfer

variable {E ι κ : Type*} [MetricSpace E]

private theorem row_weights (z : E) (t : Finset κ) (y : κ → E) (ht : t.Nonempty)
    (V : ℝ) (h : (∀ k ∈ t, z ≠ y k) → V ≤ ∑ k ∈ t, (dist z (y k))⁻¹) :
    ∃ (u : ℝ) (p : κ → ℝ), u * V ≤ 1 ∧ (∑ k ∈ t, p k) = 1 ∧
      ∀ k ∈ t, 0 ≤ p k ∧ p k * dist z (y k) = u := by
  classical
  by_cases hz : ∀ k ∈ t, z ≠ y k
  · let W := ∑ k ∈ t, (dist z (y k))⁻¹
    have d (k) (hk : k ∈ t) : 0 < dist z (y k) := dist_pos.mpr (hz k hk)
    have hW : 0 < W := sum_pos (fun k hk => inv_pos.mpr (d k hk)) ht
    refine ⟨W⁻¹, fun k => W⁻¹ * (dist z (y k))⁻¹, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (h hz) (inv_nonneg.mpr hW.le)).trans_eq
        (inv_mul_cancel₀ hW.ne')
    · rw [← mul_sum]
      exact inv_mul_cancel₀ hW.ne'
    · intro k hk
      refine ⟨by positivity, ?_⟩
      rw [mul_assoc, inv_mul_cancel₀ (d k hk).ne', mul_one]
  · push Not at hz
    obtain ⟨a, ha, rfl⟩ := hz
    refine ⟨0, fun k => if a = k then 1 else 0, by simp, by simp [ha], ?_⟩
    intro k _
    by_cases hk : a = k <;> simp [hk]

/-- A strictly improving, collision-free move for any pair of configurations.
The sum over the donor uses the real convention that the diagonal term is zero.
There is no assumption of disjointness from the receiving configuration. -/
theorem exists_improving_move (s : Finset ι) (t : Finset κ) (x : ι → E) (y : κ → E)
    (hs : 1 < s.card) (h : 3 * t.card < s.card) (hx : Set.InjOn x s) :
    ∃ i ∈ s, (∀ k ∈ t, x i ≠ y k) ∧
      ∑ k ∈ t, (dist (x i) (y k))⁻¹ < ∑ j ∈ s, (dist (x i) (x j))⁻¹ := by
  classical
  by_cases ht : t.Nonempty
  swap
  · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hs
    refine ⟨i, hi, by simp [not_nonempty_iff_eq_empty.mp ht], ?_⟩
    rw [not_nonempty_iff_eq_empty.mp ht, sum_empty]
    exact sum_pos' (fun _ _ => by positivity)
      ⟨j, hj, inv_pos.mpr (dist_pos.mpr (fun heq => hij (hx hi hj heq)))⟩
  by_contra! hno
  choose! u p hu hp hw using fun i hi =>
    row_weights (x i) t y ht (∑ j ∈ s, (dist (x i) (x j))⁻¹) (hno i hi)
  let A (i j : ι) := u i * (dist (x i) (x j))⁻¹
  have pair (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      ∑ k ∈ t, p i k * p j k ≤ A i j + A j i + if i = j then 1 else 0 := by
    by_cases heq : i = j
    · subst j
      simp only [A, dist_self, inv_zero, mul_zero, zero_add, ite_true]
      calc
        _ ≤ ∑ k ∈ t, p i k := sum_le_sum fun k hk => by
          have hp1 : p i k ≤ 1 :=
            (single_le_sum (fun l hl => (hw i hi l hl).1) hk).trans_eq (hp i hi)
          exact mul_le_of_le_one_right (hw i hi k hk).1 hp1
        _ = _ := hp i hi
    have d : 0 < dist (x i) (x j) := dist_pos.mpr (fun e => heq (hx hi hj e))
    simp only [A, ite_eq_right heq, add_zero, dist_comm (x j) (x i), ← div_eq_mul_inv, ← add_div]
    rw [le_div_iff₀ d, sum_mul]
    calc
      _ ≤ ∑ k ∈ t, (u i * p j k + u j * p i k) := sum_le_sum fun k hk => by
        refine (mul_le_mul_of_nonneg_left (dist_triangle_right (x i) (x j) (y k))
          (mul_nonneg (hw i hi k hk).1 (hw j hj k hk).1)).trans_eq ?_
        rw [← (hw i hi k hk).2, ← (hw j hj k hk).2]
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp j hj, hp i hi,
                       mul_one, mul_one]
  have Asum : ∑ i ∈ s, ∑ j ∈ s, A i j ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := sum_le_sum fun i hi => by
        simp only [A, ← mul_sum]
        exact hu i hi
      _ = _ := by simp
  have rows : ∑ k ∈ t, (∑ i ∈ s, p i k) ^ 2 ≤ 3 * (s.card : ℝ) := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, p i k * p j k := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, (A i j + A j i + if i = j then 1 else 0) :=
        sum_le_sum fun i hi => sum_le_sum (pair i hi)
      _ ≤ _ := by
        simp only [sum_add_distrib, sum_ite_eq]
        have ht' : ∑ i ∈ s, (if i ∈ s then (1 : ℝ) else 0) = s.card := by
          simp
        rw [ht', sum_comm (f := fun i j => A j i)]
        linarith
  have hcs := (sq_sum_le_card_mul_sum_sq (s := t) (f := fun k => ∑ i ∈ s, p i k)).trans
    (mul_le_mul_of_nonneg_left rows (Nat.cast_nonneg t.card))
  have he : ∑ k ∈ t, ∑ i ∈ s, p i k = (s.card : ℝ) := by
    rw [sum_comm, sum_congr rfl hp]
    simp
  rw [he] at hcs
  have hreal : 3 * (t.card : ℝ) < s.card := by exact_mod_cast h
  have hsreal : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  nlinarith [mul_lt_mul_of_pos_right hreal hsreal]

open MeasureTheory
open scoped ENNReal

/-- A finite set of active labels, and positions. Inactive entries are ignored. -/
abbrev Config (E : Type*) (n : ℕ) := Finset (Fin n) × (Fin n → E)

variable {n : ℕ}

/-- Test a configuration's counting measure against a nonnegative function. -/
def test (f : E → ℝ≥0∞) (z : Config E n) := ∑ i ∈ z.1, f (z.2 i)

/-- Real expression for twice the unordered Coulomb pair sum away from collisions. -/
def pairSum (s : Finset ι) (x : ι → E) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, (dist (x i) (x j))⁻¹

/-- Twice the unordered Coulomb pair cost, with a collision assigned infinite cost. -/
def cost (z : Config E n) : ℝ≥0∞ := by
  classical
  exact if Set.InjOn z.2 z.1 then ENNReal.ofReal (pairSum z.1 z.2) else ∞

private theorem pairSum_nonneg (s : Finset ι) (x : ι → E) : 0 ≤ pairSum s x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

private theorem pairSum_insert [DecidableEq ι] (s : Finset ι) (x : ι → E)
    {i : ι} (hi : i ∉ s) : pairSum (insert i s) x =
      pairSum s x + 2 * ∑ j ∈ s, (dist (x i) (x j))⁻¹ := by
  unfold pairSum
  simp only [sum_insert hi, dist_self, inv_zero, zero_add, sum_add_distrib,
    dist_comm _ (x i)]
  ring

private theorem pairSum_congr (s : Finset ι) (x y : ι → E) (h : Set.EqOn x y s) :
    pairSum s x = pairSum s y := by
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [h hi, h hj]

/-- Remove one active label and place its position at a free label of the second configuration. -/
def move (ik : Fin n × Fin n) (z : Config E n × Config E n) : Config E n × Config E n :=
  ((z.1.1.erase ik.1, z.1.2),
    (insert ik.2 z.2.1, Function.update z.2.2 ik.2 (z.1.2 ik.1)))

omit [MetricSpace E] in
private theorem test_move (f : E → ℝ≥0∞) (z : Config E n × Config E n) (ik : Fin n × Fin n)
    (hi : ik.1 ∈ z.1.1) (hk : ik.2 ∉ z.2.1) :
    test f (move ik z).1 + test f (move ik z).2 = test f z.1 + test f z.2 := by
  simp only [test, move, sum_insert hk, Function.update_self]
  rw [← add_assoc, sum_erase_add _ _ hi]
  exact congrArg _ (sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ ik.2 from fun e => hk (e ▸ hj))])

private theorem exists_good_move (z : Config E n × Config E n) (hs : 1 < z.1.1.card)
    (h : 3 * z.2.1.card < z.1.1.card) :
    ∃ ik : Fin n × Fin n, ik.1 ∈ z.1.1 ∧ ik.2 ∉ z.2.1 ∧
      cost (move ik z).1 + cost (move ik z).2 ≤ cost z.1 + cost z.2 := by
  classical
  rcases z with ⟨⟨s,x⟩,t,y⟩
  change 1 < s.card at hs
  change 3 * t.card < s.card at h
  obtain ⟨k, hk', hk⟩ := exists_mem_notMem_of_card_lt_card
    (show t.card < s.card by omega)
  by_cases hx : Set.InjOn x s
  swap
  · exact ⟨(k,k), hk', hk, by simp [cost, hx]⟩
  by_cases hy : Set.InjOn y t
  swap
  · exact ⟨(k,k), hk', hk, by simp [cost, hy]⟩
  obtain ⟨i, hi, hfree, hdrop⟩ := exists_improving_move s t x y hs h hx
  refine ⟨(i,k), hi, hk, ?_⟩
  let v := Function.update y k (x i)
  have hv : Set.EqOn y v t := fun j hj =>
    (Function.update_of_ne (show j ≠ k from fun e => hk (e ▸ hj)) _ _).symm
  have hinj : Set.InjOn v (insert k t : Finset _) := by
    rw [coe_insert, Set.injOn_insert (show k ∉ (t : Set _) from hk)]
    refine ⟨hy.congr hv, ?_⟩
    rintro ⟨j, hj, he⟩
    rw [← hv hj, show v k = x i from Function.update_self ..] at he
    exact hfree j hj he.symm
  have hsub : Set.InjOn x (s.erase i) := hx.mono (coe_subset.mpr (erase_subset i s))
  change cost (s.erase i, x) + cost (insert k t, v) ≤ cost (s, x) + cost (t, y)
  simp only [cost, hx, hy, hsub, hinj, ite_true]
  rw [← ENNReal.ofReal_add (pairSum_nonneg ..) (pairSum_nonneg ..),
    ← ENNReal.ofReal_add (pairSum_nonneg ..) (pairSum_nonneg ..)]
  apply ENNReal.ofReal_le_ofReal
  have hs' := pairSum_insert (s.erase i) x (notMem_erase i s)
  rw [insert_erase hi] at hs'
  have hfix : ∑ j ∈ t, (dist (v k) (v j))⁻¹ = ∑ j ∈ t, (dist (x i) (y j))⁻¹ :=
    sum_congr rfl fun j hj => by rw [← hv hj, show v k = x i from Function.update_self ..]
  rw [pairSum_insert t v hk, ← pairSum_congr t y v hv, hfix]
  rw [← sum_erase_add s _ hi, dist_self, inv_zero, add_zero] at hdrop
  linarith

section Measurability

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

omit [MetricSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] in
theorem measurable_test {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (test (n := n) f) :=
  measurable_from_prod_countable_right fun s =>
    s.measurable_fun_sum fun i _ => hf.comp (measurable_pi_apply i)

theorem measurable_cost : Measurable (cost (n := n) (E := E)) := by
  classical
  apply measurable_from_prod_countable_right
  intro s
  have h : MeasurableSet {x : Fin n → E | Set.InjOn x s} := by
    simp only [Set.InjOn, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).imp
      (measurableSet_setOfPred.mpr measurable_const)
  unfold cost
  apply Measurable.ite h _ measurable_const
  exact ENNReal.measurable_ofReal.comp (s.measurable_fun_sum fun i _ =>
    s.measurable_fun_sum fun j _ =>
      ((measurable_pi_apply i).dist (measurable_pi_apply j)).inv)

omit [MetricSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] in
private theorem measurable_move (ik : Fin n × Fin n) :
    Measurable (move (E := E) ik) := by
  unfold move
  refine Measurable.prodMk (Measurable.prodMk ?_ measurable_fst.snd)
    (Measurable.prodMk ?_ (measurable_pi_iff.mpr ?_))
  · exact (measurable_of_countable (fun s : Finset (Fin n) => s.erase ik.1)).comp measurable_fst.fst
  · exact (measurable_of_countable (fun s : Finset (Fin n) => insert ik.2 s)).comp measurable_snd.fst
  intro j
  by_cases e : j = ik.2
  · subst j
    simp only [Function.update_self]
    exact (measurable_pi_apply _).comp measurable_fst.snd
  · simp only [Function.update_of_ne e]
    exact (measurable_pi_apply _).comp measurable_snd.snd

private theorem select_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (c : ι → α → β) (p : ι → α → Prop) (d : α → β)
    (hc : ∀ i, Measurable (c i)) (hp : ∀ i, MeasurableSet {x | p i x}) (hd : Measurable d) :
    ∃ F : α → β, Measurable F ∧
      ∀ x, (∃ i ∈ s, p i x) → ∃ i, p i x ∧ F x = c i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨d, hd, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨F, hF, h⟩ := ih
    refine ⟨fun x => if p a x then c a x else F x,
      Measurable.ite (hp a) (hc a) hF, ?_⟩
    intro x hx
    by_cases he : p a x
    · exact ⟨a, he, by simp [he]⟩
    · simp only [ite_eq_right he]
      refine h x ?_
      obtain ⟨i, hi, hi'⟩ := hx
      rcases mem_insert.mp hi with rfl | hmem
      · exact (he hi').elim
      · exact ⟨i, hmem, hi'⟩

/-- The pointwise transfer can be made simultaneously and measurably for all
pairs. The test identity holds pointwise for every function. -/
theorem exists_measurable_transfer :
    ∃ F : Config E n × Config E n → Config E n × Config E n, Measurable F ∧
      ∀ z, 1 < z.1.1.card → 3 * z.2.1.card < z.1.1.card →
        (F z).1.1.card = z.1.1.card - 1 ∧ (F z).2.1.card = z.2.1.card + 1 ∧
        cost (F z).1 + cost (F z).2 ≤ cost z.1 + cost z.2 ∧
        ∀ f : E → ℝ≥0∞, test f (F z).1 + test f (F z).2 = test f z.1 + test f z.2 := by
  let p := fun (ik : Fin n × Fin n) (z : Config E n × Config E n) =>
    ik.1 ∈ z.1.1 ∧ ik.2 ∉ z.2.1 ∧ cost (move ik z).1 + cost (move ik z).2 ≤ cost z.1 + cost z.2
  have hp (ik) : MeasurableSet {z | p ik z} := by
    refine (measurable_fst.fst (measurableSet_mem_finset ik.1)).inter
      ((measurable_snd.fst (measurableSet_notMem_finset ik.2)).inter ?_)
    have hm := measurable_move (E := E) ik
    exact measurableSet_le ((measurable_cost.comp hm.fst).add (measurable_cost.comp hm.snd))
      ((measurable_cost.comp measurable_fst).add (measurable_cost.comp measurable_snd))
  obtain ⟨F, hF, he⟩ := select_finite univ move p id measurable_move hp measurable_id
  refine ⟨F, hF, ?_⟩
  intro z hz h
  obtain ⟨ik, hik⟩ := exists_good_move z hz h
  obtain ⟨a, ⟨hi, hk, hcost⟩, hmove⟩ := he z ⟨ik, mem_univ _, hik⟩
  rw [hmove]
  exact ⟨card_erase_of_mem hi, card_insert_of_notMem hk, hcost, fun f => test_move f z a hi hk⟩

end Measurability

section Coupling

variable {α : Type*} [MeasurableSpace α]

/-- The part at count `m + 1` can be serviced by the part below `M`. -/
private theorem high_le_low (μ : Measure α) [IsProbabilityMeasure μ] (c : α → ℕ)
    (hc : Measurable c) (M m : ℕ) (hM : 0 < M) (hm : 3 * M ≤ m)
    (hmean : (∫⁻ x, (c x : ℝ≥0∞) ∂μ) ≤ M) :
    μ {x | c x = m + 1} ≤ μ {x | c x < M} := by
  let H := {x | c x = m + 1}
  let L := {x | c x < M}
  have hH : MeasurableSet H := hc (measurableSet_singleton _)
  have hL : MeasurableSet L := hc (t := {i | i < M}) .of_discrete
  let a := fun _ : α => (M : ℝ≥0∞)
  have hsum : (∫⁻ x, H.indicator a x + Lᶜ.indicator a x ∂μ) ≤ M := by
    apply le_trans _ hmean
    apply lintegral_mono
    intro x
    simp only [Set.indicator, H, L, a, Set.mem_compl_iff, Set.mem_ofPred_eq]
    split_ifs <;> norm_cast <;> omega
  rw [lintegral_add_left (measurable_const.indicator hH), lintegral_indicator hH,
    lintegral_indicator hL.compl, lintegral_const, lintegral_const,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, ← mul_add] at hsum
  have hle : μ H + μ Lᶜ ≤ μ L + μ Lᶜ := by
    apply (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)).mp
    rw [measure_add_measure_compl hL, measure_univ, mul_one]
    exact hsum
  exact (ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp hle

/-- Pair the whole high-count restriction with part of the low-count
restriction. The unmatched measure is dominated by the restriction to the
complement of the donor event. -/
private theorem couple_parts (μ : Measure α) [IsProbabilityMeasure μ] {H L : Set α}
    (hH : MeasurableSet H) (hL : MeasurableSet L)
    (hsub : L ⊆ Hᶜ) (hle : μ H ≤ μ L) :
    ∃ (ρ : Measure α) (ν : Measure (α × α)),
      μ = ρ + (ν.map Prod.fst + ν.map Prod.snd) ∧ ρ ≤ μ.restrict Hᶜ ∧
      ∀ᵐ z ∂ν, z.1 ∈ H ∧ z.2 ∈ L := by
  by_cases h0 : μ L = 0
  · have hz : μ.restrict H = 0 := Measure.restrict_eq_zero.mpr (le_zero_iff.mp (hle.trans_eq h0))
    have he := Measure.restrict_add_restrict_compl (μ := μ) hH
    rw [hz, zero_add] at he
    exact ⟨μ, 0, by simp, he.symm.le, by simp⟩
  let δ := (μ L)⁻¹ • μ.restrict L
  have hδ : IsProbabilityMeasure δ := by
    constructor
    unfold δ
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top μ _)
  let ν := (μ.restrict H).prod δ
  have hfst : ν.map Prod.fst = μ.restrict H := by
    unfold ν
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : ν.map Prod.snd ≤ μ.restrict Hᶜ := by
    refine le_trans ?_ (Measure.restrict_mono hsub le_rfl)
    unfold ν
    rw [Measure.map_snd_prod, Measure.restrict_apply_univ]
    unfold δ
    rw [smul_smul]
    have hs : μ H * (μ L)⁻¹ ≤ 1 :=
      (mul_le_mul_left hle _).trans (ENNReal.mul_inv_le_one _)
    exact Measure.le_iff.mpr fun s _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left zero_le hs
  refine ⟨μ.restrict Hᶜ - ν.map Prod.snd, ν, ?_, Measure.sub_le, ?_⟩
  · rw [hfst, add_comm (μ.restrict H), ← add_assoc, Measure.sub_add_cancel_of_le hsnd, add_comm]
    exact (Measure.restrict_add_restrict_compl hH).symm
  · apply (Measure.ae_prod_iff_ae_ae (hH.prod hL)).mpr
    refine (ae_restrict_mem hH).mono fun x hx => ?_
    exact (Measure.ae_smul_measure (μ := μ.restrict L) (ae_restrict_mem hL) (μ L)⁻¹).mono
      fun _ hy => ⟨hx, hy⟩

private theorem pair_integral (ρ : Measure α) (ν : Measure (α × α))
    {f : α → ℝ≥0∞} (hf : Measurable f) {u v : α × α → α}
    (hu : Measurable u) (hv : Measurable v) :
    (∫⁻ x, f x ∂(ρ + (ν.map u + ν.map v))) =
      (∫⁻ x, f x ∂ρ) + ∫⁻ z, f (u z) + f (v z) ∂ν := by
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_map hf hu, lintegral_map hf hv,
    lintegral_add_left (f := fun z => f (u z)) (hf.comp hu)]

end Coupling

section Laws

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- The output is a law on the same space, with count at most `m`, preserving the
expected counting measure on all nonnegative measurable tests. -/
def Reduction (m : ℕ) (μ ν : Measure (Config E n)) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ z ∂ν, z.1.card ≤ m) ∧
  (∀ f : E → ℝ≥0∞, Measurable f →
    (∫⁻ z, test f z ∂ν) = ∫⁻ z, test f z ∂μ) ∧
  (∫⁻ z, cost z ∂ν) ≤ ∫⁻ z, cost z ∂μ

private theorem lower_maximum (μ : Measure (Config E n)) [IsProbabilityMeasure μ]
    (M m : ℕ) (hM : 0 < M) (hm : 3 * M ≤ m)
    (hmean : (∫⁻ z, (z.1.card : ℝ≥0∞) ∂μ) ≤ M)
    (hbound : ∀ᵐ z ∂μ, z.1.card ≤ m + 1) :
    ∃ μ', Reduction m μ μ' := by
  let H := {x : Config E n | x.1.card = m + 1}
  let L := {x : Config E n | x.1.card < M}
  have hc : Measurable (fun x : Config E n => x.1.card) :=
    (measurable_of_countable card).comp measurable_fst
  have hH : MeasurableSet H := hc (measurableSet_singleton _)
  have hL : MeasurableSet L := hc (t := {i | i < M}) .of_discrete
  have hsub : L ⊆ Hᶜ := by
    intro x hx he
    change x.1.card < M at hx
    change x.1.card = m + 1 at he
    omega
  obtain ⟨ρ, ν, hμ, hρ, hν⟩ := couple_parts μ hH hL hsub
    (high_le_low μ _ hc M m hM hm hmean)
  obtain ⟨F, hF, hsel⟩ := exists_measurable_transfer (n := n) (E := E)
  let u := fun x => (F x).1
  let v := fun x => (F x).2
  have hu : Measurable u := hF.fst
  have hv : Measurable v := hF.snd
  have hs : ∀ᵐ z ∂ν,
      (u z).1.card ≤ m ∧ (v z).1.card ≤ m ∧
      cost (u z) + cost (v z) ≤ cost z.1 + cost z.2 ∧
      ∀ f : E → ℝ≥0∞, test f (u z) + test f (v z) = test f z.1 + test f z.2 := by
    apply hν.mono
    intro z hz
    change z.1.1.card = m + 1 ∧ z.2.1.card < M at hz
    obtain ⟨hx, hy, he⟩ := hsel z (by omega) (by omega)
    exact ⟨hx.trans_le (by omega), hy.trans_le (by omega), he⟩
  refine ⟨ρ + (ν.map u + ν.map v), ?_, ?_, ?_, ?_⟩
  · constructor
    have hone : μ Set.univ = 1 := measure_univ
    rw [hμ] at hone
    simpa only [Measure.add_apply, Measure.map_apply hu .univ,
      Measure.map_apply hv .univ, Measure.map_apply measurable_fst .univ,
      Measure.map_apply measurable_snd .univ, Set.preimage_univ] using hone
  · have hmeas : MeasurableSet {z : Config E n | z.1.card ≤ m} := hc (t := {i | i ≤ m}) .of_discrete
    rw [ae_add_measure_iff, ae_add_measure_iff, ae_map_iff hu.aemeasurable hmeas,
      ae_map_iff hv.aemeasurable hmeas]
    refine ⟨?_, hs.mono fun _ hz => hz.1, hs.mono fun _ hz => hz.2.1⟩
    have hh := (ae_restrict_mem hH.compl).filter_mono (ae_mono hρ)
    have hb := hbound.filter_mono (ae_mono (hρ.trans Measure.restrict_le_self))
    exact (hh.and hb).mono fun _ h => Nat.le_of_lt_succ (lt_of_le_of_ne h.2 h.1)
  · intro f hf
    rw [hμ, pair_integral ρ ν (measurable_test hf) hu hv,
      pair_integral ρ ν (measurable_test hf) measurable_fst measurable_snd]
    exact congrArg _ (lintegral_congr_ae <| hs.mono fun _ hz => hz.2.2.2 f)
  · rw [hμ, pair_integral ρ ν measurable_cost hu hv,
      pair_integral ρ ν measurable_cost measurable_fst measurable_snd]
    exact add_le_add le_rfl (lintegral_mono_ae (hs.mono fun _ hz => hz.2.2.1))

/-- Lemma 4.1, for arbitrary bounded-count laws on second countable metric spaces.
In particular this applies to positions in Euclidean three-space or a closed
ball, at any finite cap `n`. No optimizer or regularity of the intensity is
required. -/
theorem support_reduction (μ : Measure (Config E n)) [IsProbabilityMeasure μ]
    (M : ℕ) (hM : 0 < M) (hmean : (∫⁻ z, (z.1.card : ℝ≥0∞) ∂μ) ≤ M) :
    ∃ ν, Reduction (3 * M) μ ν := by
  suffices h : ∀ m ≥ 3 * M, ∀ μ : Measure (Config E n), IsProbabilityMeasure μ →
      (∫⁻ z, (z.1.card : ℝ≥0∞) ∂μ) ≤ M → (∀ᵐ z ∂μ, z.1.card ≤ m) →
      ∃ ν, Reduction (3 * M) μ ν by
    refine h (max (3 * M) n) (le_max_left _ _) μ inferInstance hmean ?_
    exact Filter.Eventually.of_forall fun z => le_trans
      (by simpa using z.1.card_le_univ : z.1.card ≤ n) (le_max_right _ _)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro P hP _ hb
    exact ⟨P, hP, hb, fun _ _ => rfl, le_rfl⟩
  | succ m hm ih =>
    intro P hP he hb
    obtain ⟨Q, hQ, hbQ, htest, hcost⟩ := lower_maximum P M m hM hm he hb
    have hmQ : (∫⁻ z, (z.1.card : ℝ≥0∞) ∂Q) ≤ M := by
      have hcount := htest (fun _ => 1) measurable_const
      simp only [test, sum_const, nsmul_eq_mul, mul_one] at hcount
      exact hcount.trans_le he
    obtain ⟨R, hR, hbR, htestR, hcostR⟩ := ih Q hQ hmQ hbQ
    exact ⟨R, hR, hbR, fun f hf => (htestR f hf).trans (htest f hf), hcostR.trans hcost⟩

end Laws

/-- The unordered pair sum, agreeing with the paper's energy per configuration. -/
def pairEnergyAt (z : Config E n) : ℝ≥0∞ :=
  ∑ i ∈ z.1, ∑ j ∈ z.1, if i < j then (edist (z.2 i) (z.2 j))⁻¹ else 0

theorem cost_eq_twice_pairEnergyAt (z : Config E n) : cost z = 2 * pairEnergyAt z := by
  classical
  let w := fun i j => if i < j then (edist (z.2 i) (z.2 j))⁻¹ else 0
  have hsum : 2 * pairEnergyAt z = ∑ i ∈ z.1, ∑ j ∈ z.1, (w i j + w j i) := by
    simp only [sum_add_distrib, two_mul]
    rw [sum_comm (f := fun i j => w j i)]
    rfl
  rw [hsum]
  unfold cost
  split
  next hx =>
    unfold pairSum
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => by positivity)]
    refine sum_congr rfl fun i hi => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine sum_congr rfl fun j hj => ?_
    rcases lt_trichotomy i j with h | h | h
    · have d := dist_pos.mpr (fun e => h.ne (hx hi hj e))
      simp [w, h, h.not_gt, ENNReal.ofReal_inv_of_pos d, edist_dist]
    · subst j
      simp [w]
    · have d := dist_pos.mpr (fun e => h.ne' (hx hi hj e))
      simp [w, h, h.not_gt, ENNReal.ofReal_inv_of_pos d, dist_comm (z.2 j) (z.2 i), edist_dist]
  next hx =>
    unfold Set.InjOn at hx
    push Not at hx
    obtain ⟨i, hi, j, hj, he, hne⟩ := hx
    symm
    refine ENNReal.sum_eq_top.mpr ⟨i, hi, ENNReal.sum_eq_top.mpr ⟨j, hj, ?_⟩⟩
    rcases lt_or_gt_of_ne hne with h | h <;> simp [w, h, he]

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

theorem measurable_pairEnergyAt : Measurable (pairEnergyAt (E := E) (n := n)) := by
  apply measurable_from_prod_countable_right
  intro s
  refine s.measurable_fun_sum fun i _ => s.measurable_fun_sum fun j _ => ?_
  by_cases h : i < j
  · simp only [h, ite_true]
    exact ((measurable_pi_apply i).edist (measurable_pi_apply j)).inv
  · simp only [h, ite_false]
    exact measurable_const

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
theorem Reduction.pairEnergy_le {μ ν : Measure (Config E n)} {m : ℕ} (h : Reduction m μ ν) :
    (∫⁻ z, pairEnergyAt z ∂ν) ≤ ∫⁻ z, pairEnergyAt z ∂μ := by
  have hh := h.2.2.2
  have h2 : (2 : ℝ≥0∞) ≠ ∞ := by simp
  simp_rw [cost_eq_twice_pairEnergyAt, lintegral_const_mul' 2 _ h2] at hh
  exact (ENNReal.mul_le_mul_iff_right (by simp) h2).mp hh


/-- Restriction retains exactly those active particles whose positions belong to `A`. -/
def restrictConfig (A : Set Point) (x : Configuration n) : Config Point n := by
  classical
  exact (univ.filter fun i => x i ∈ A, x)

theorem measurable_restrictConfig {A : Set Point} (hA : MeasurableSet A) :
    Measurable (restrictConfig (n := n) A) := by
  classical
  unfold restrictConfig
  refine Measurable.prodMk (measurable_finset_iff.mpr ?_) measurable_id
  intro i
  simp only [mem_filter, mem_univ, true_and]
  exact measurableSet_setOfPred.mp (hA.preimage (measurable_pi_apply i))

/-- Restricting a fixed-size law gives a bounded-count law. -/
def restrictLaw (L : Law n) (A : Set Point) : Measure (Config Point n) :=
  L.P.map (restrictConfig A)

theorem restrictLaw_intensity (L : Law n) {A B : Set Point}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ z, test (B.indicator 1) z ∂restrictLaw L A) = (volume.withDensity L.ρ) (A ∩ B) := by
  classical
  let T := fun i : Fin n => {x : Configuration n | x i ∈ A ∩ B}
  have hT (i) : MeasurableSet (T i) := (hA.inter hB).preimage (measurable_pi_apply i)
  rw [restrictLaw, lintegral_map (measurable_test (f := B.indicator 1) (measurable_const.indicator hB))
    (measurable_restrictConfig hA), L.intensity _ (hA.inter hB)]
  have ht (x : Configuration n) :
      test (B.indicator 1) (restrictConfig A x) = ∑ i, (T i).indicator (1 : Configuration n → ℝ≥0∞) x := by
    simp only [test, restrictConfig, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x i ∈ A <;> simp [T, h, Set.indicator]
  simp_rw [ht]
  rw [lintegral_finsetSum univ (f := fun i => (T i).indicator 1) (fun i _ => measurable_const.indicator (hT i))]
  exact sum_congr rfl fun i _ => lintegral_indicator_one (hT i)

theorem restrictLaw_pairEnergy_le (L : Law n) {A : Set Point} (hA : MeasurableSet A) :
    (∫⁻ z, pairEnergyAt z ∂restrictLaw L A) ≤ pairEnergy L.P := by
  rw [restrictLaw, lintegral_map measurable_pairEnergyAt (measurable_restrictConfig hA), pairEnergy]
  apply lintegral_mono
  intro x
  classical
  simp only [pairEnergyAt, restrictConfig, pairCost, coulomb]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => x i ∈ A) univ) (fun _ _ _ => zero_le))
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => x i ∈ A) univ)
    (fun _ _ _ => zero_le)

/-- Support reduction for any measurable restriction of an admissible law
in three dimensions. This preserves the restricted density, bounds the
actual count, and controls the expected *unordered* pair sum. -/
theorem support_reduction_on (L : Law n) {A : Set Point} (hA : MeasurableSet A)
    (M : ℕ) (hM : 0 < M) (hmass : (volume.withDensity L.ρ) A ≤ M) :
    ∃ ν : Measure (Config Point n), IsProbabilityMeasure ν ∧
      (∀ᵐ z ∂ν, z.1.card ≤ 3 * M ∧ ∀ i ∈ z.1, z.2 i ∈ A) ∧
      (∀ B, MeasurableSet B →
        (∫⁻ z, test (B.indicator 1) z ∂ν) = (volume.withDensity L.ρ) (A ∩ B)) ∧
      (∫⁻ z, pairEnergyAt z ∂ν) ≤ ∫⁻ z, pairEnergyAt z ∂restrictLaw L A := by
  have hp := L.prob
  have hP : IsProbabilityMeasure (restrictLaw L A) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrictConfig hA).aemeasurable).mpr hp
  have hmean : (∫⁻ z, (z.1.card : ℝ≥0∞) ∂restrictLaw L A) ≤ M := by
    have he := restrictLaw_intensity L hA MeasurableSet.univ
    simp [test] at he
    exact he.trans_le hmass
  obtain ⟨ν, hr⟩ := support_reduction _ M hM hmean
  have hi (B : Set Point) (hB : MeasurableSet B) :=
    (hr.2.2.1 (B.indicator 1) (measurable_const.indicator hB)).trans
      (restrictLaw_intensity L hA hB)
  refine ⟨ν, hr.1, ?_, hi, hr.pairEnergy_le⟩
  have hz := hi Aᶜ hA.compl
  rw [Set.inter_compl_self, measure_empty] at hz
  have hae := (lintegral_eq_zero_iff (measurable_test (f := Aᶜ.indicator 1)
    (measurable_const.indicator hA.compl))).mp hz
  filter_upwards [hr.2.1, hae] with z hcard htest
  refine ⟨hcard, ?_⟩
  intro i hi'
  by_contra hnot
  have hsingle : Aᶜ.indicator (1 : Point → ℝ≥0∞) (z.2 i) ≤ test (Aᶜ.indicator 1) z :=
    single_le_sum (f := fun j => Aᶜ.indicator (1 : Point → ℝ≥0∞) (z.2 j)) (fun _ _ => zero_le) hi'
  rw [htest, Set.indicator_of_mem (show z.2 i ∈ Aᶜ from hnot)] at hsingle
  simp at hsingle

end ProofAtlas.LiebOxford.Transfer
