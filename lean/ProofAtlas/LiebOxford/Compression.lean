module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith

/-!
# Row compression in §6.3 of the Lieb–Oxford draft

A dependence between the occupied columns determines a direction preserving
mass and each expected count. Choose its sign before moving, so the expected
pair cost cannot increase. This avoids a separate minimizer existence proof.
-/

@[expose] public section

open Finset

namespace ProofAtlas.LiebOxford

variable {Row Cell : Type*} [Fintype Row] [Fintype Cell]

private theorem row_direction (s : Finset Row) (counts : Row → Cell → ℝ) (cost : Row → ℝ)
    (hs : Fintype.card Cell + 1 < s.card) :
    ∃ d : Row → ℝ, (∑ i, d i) = 0 ∧ (∀ c, ∑ i, d i * counts i c = 0) ∧
      (0 ≤ ∑ i, d i * cost i) ∧ (∀ i, i ∉ s → d i = 0) ∧ (∃ i, 0 < d i) := by
  classical
  let v : Row → Option Cell → ℝ := fun i c => c.elim 1 (counts i)
  have hdep : ¬LinearIndepOn ℝ v s := by
    intro h
    unfold LinearIndepOn at h
    have hl := h.fintype_card_le_finrank
    change Fintype.card ↥s ≤ Module.finrank ℝ (Option Cell → ℝ) at hl
    rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_option] at hl
    exact hs.not_ge hl
  obtain ⟨g, hg, a, ha, hga⟩ := not_linearIndepOn_finset_iff.mp hdep
  have hb : ∃ b : Row → ℝ, (∑ i ∈ s, b i • v i) = 0 ∧ b a ≠ 0 ∧
      (0 ≤ ∑ i ∈ s, b i * cost i) := by
    rcases le_total 0 (∑ i ∈ s, g i * cost i) with h | h
    · exact ⟨g, hg, hga, h⟩
    · exact ⟨fun i => -g i, by simp [neg_smul, sum_neg_distrib, hg], neg_ne_zero.mpr hga,
        by simpa only [neg_mul, sum_neg_distrib, neg_nonneg] using h⟩
  obtain ⟨b, hv, hba, hc⟩ := hb
  let d (i) := if i ∈ s then b i else 0
  have hsum (w : Row → ℝ) : ∑ i, d i * w i = ∑ i ∈ s, b i * w i := by
    simp only [d, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  have hd : ∑ i, d i = 0 := by
    simpa [d, sum_ite_mem, sum_apply, v] using congrFun hv none
  refine ⟨d, hd, fun c => ?_, ?_, fun i hi => by simp [d, hi], ?_⟩
  · rw [hsum]
    simpa [sum_apply, v] using congrFun hv (some c)
  · rwa [hsum]
  · by_contra! h
    have ha' := (sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hd a (mem_univ _)
    exact hba (by simpa [d, ha] using ha')

private theorem eliminate_row (p : Row → ℝ) (counts : Row → Cell → ℝ) (cost : Row → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsize : Fintype.card Cell + 1 < (univ.filter fun i => 0 < p i).card) :
    ∃ q : Row → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = ∑ i, p i ∧
      (∀ c, ∑ i, q i * counts i c = ∑ i, p i * counts i c) ∧
      (∑ i, q i * cost i) ≤ ∑ i, p i * cost i ∧
      (univ.filter fun i => 0 < q i) ⊂ (univ.filter fun i => 0 < p i) := by
  classical
  obtain ⟨d, hd, hcounts, hcost, hout, i₀, hi₀⟩ := row_direction _ counts cost hsize
  let S := univ.filter fun i => 0 < d i
  obtain ⟨a, ha, hmin⟩ := exists_min_image S (fun i => p i / d i)
    ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
  have hda := (mem_filter.mp ha).2
  let t := p a / d a
  have ht : 0 ≤ t := div_nonneg (hp a) hda.le
  let q := fun i => p i - t * d i
  have hsum (w : Row → ℝ) :
      ∑ i, q i * w i = (∑ i, p i * w i) - t * ∑ i, d i * w i := by
    simp only [q, sub_mul, sum_sub_distrib, mul_assoc, mul_sum]
  refine ⟨q, ?_, ?_, fun c => ?_, ?_, ?_⟩
  · intro i
    apply sub_nonneg.mpr
    rcases le_or_gt (d i) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos ht h).trans (hp i)
    · exact (le_div_iff₀ h).mp (hmin i (mem_filter.mpr ⟨mem_univ _, h⟩))
  · simp only [q, sum_sub_distrib, ← mul_sum, hd, mul_zero, sub_zero]
  · rw [hsum (fun i => counts i c), hcounts c, mul_zero, sub_zero]
  · rw [hsum]
    exact sub_le_self _ (mul_nonneg ht hcost)
  · have hsub : (univ.filter fun i => 0 < q i) ⊆ univ.filter fun i => 0 < p i := by
      intro i hi
      by_contra h
      have hdi := hout i h
      have hqi := (mem_filter.mp hi).2
      simp only [q, hdi, mul_zero, sub_zero] at hqi
      exact h (mem_filter.mpr ⟨mem_univ i, hqi⟩)
    refine (ssubset_iff_of_subset hsub).mpr ⟨a, ?_, ?_⟩
    · by_contra h
      exact hda.ne' (hout a h)
    · simp [q, t, div_mul_cancel₀ _ hda.ne']

/-- Preserve the expected cell counts with at most `d+1` rows and no larger
mean pair cost. The new law uses only rows already present in the input. -/
theorem compress_rows (p : Row → ℝ) (counts : Row → Cell → ℝ) (cost : Row → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hprob : (∑ i, p i) = 1) :
    ∃ q : Row → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      (∀ c, ∑ i, q i * counts i c = ∑ i, p i * counts i c) ∧
      (∑ i, q i * cost i) ≤ ∑ i, p i * cost i ∧
      (univ.filter fun i => 0 < q i).card ≤ Fintype.card Cell + 1 ∧
      ∀ i, 0 < q i → 0 < p i := by
  classical
  generalize h : (univ.filter fun i => 0 < p i).card = m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases hs : (univ.filter fun i => 0 < p i).card ≤ Fintype.card Cell + 1
    · exact ⟨p, hp, hprob, fun _ => rfl, le_rfl, hs, fun _ => id⟩
    obtain ⟨q, hq, hmass, hcount, hcost, hsub⟩ := eliminate_row p counts cost hp (lt_of_not_ge hs)
    obtain ⟨r, hr, hm, hc, hle, hsize, hsupp⟩ :=
      ih _ ((card_lt_card hsub).trans_eq h) q hq (hmass.trans hprob) rfl
    refine ⟨r, hr, hm, fun c => (hc c).trans (hcount c), hle.trans hcost, hsize, ?_⟩
    intro i hi
    exact (mem_filter.mp (hsub.1 (mem_filter.mpr ⟨mem_univ _, hsupp i hi⟩))).2

end ProofAtlas.LiebOxford
