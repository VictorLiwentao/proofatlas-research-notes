module

public import ProofAtlas.LiebOxford.Enumeration
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Size

/-!
# Enumerating Lieb–Oxford arrays (§7.2)

One integer encodes the whole array. Decode a requested entry by reading a
row digit and then a slot digit. The scan counts down from the array count
and passes a running maximum to the next step.
-/

@[expose] public section

namespace ProofAtlas.LiebOxford

open Finset

namespace Grid

variable (g : Grid)

/-- Exact size of the search, computed without constructing a set of words. -/
def wordCount : ℕ := (g.side ^ 3 + 1) ^ (g.K * g.Q)

theorem wordCount_eq : g.wordCount = Fintype.card g.Word := g.card_word.symm

/-- The digit zero is empty, and positive digits give the three coordinates. -/
def letter : Fin (g.side ^ 3 + 1) ≃ Option g.Cell :=
  (finSuccEquiv (g.side ^ 3)).trans (Equiv.optionCongr
    (((finCongr (show g.side^3 = g.side * (g.side * g.side) by ring)).trans
      finProdFinEquiv.symm).trans
      (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)))

/-- Each word occurs at exactly one index. Row and slot zero use the
least significant digits at their respective levels. -/
def decode : Fin g.wordCount ≃ g.Word :=
  ((finCongr (pow_mul (g.side^3+1) g.K g.Q)).trans finFunctionFinEquiv.symm).trans
    (Equiv.arrowCongr (Equiv.refl _) (finFunctionFinEquiv.symm.trans
      (Equiv.arrowCongr (Equiv.refl _) g.letter)))

/-- Count down through the indices below m. The bound proof is erased. -/
def scan : (m : ℕ) → m ≤ g.wordCount → ℚ → ℚ
  | 0, _, best => best
  | m+1, h, best => scan m (Nat.le_of_succ_le h)
      (max best (g.score (g.decode ⟨m,h⟩)))

/-- The largest score, computed using the index and a running maximum. -/
def enumerate : ℚ := g.scan g.wordCount le_rfl 0

/-- All scores from indices strictly below m, together with the initial
accumulator, are included in the maximum. -/
theorem scan_le_iff (m : ℕ) (h : m ≤ g.wordCount) (best bound : ℚ) :
    g.scan m h best ≤ bound ↔ best ≤ bound ∧
      ∀ i : Fin g.wordCount, i.val < m → g.score (g.decode i) ≤ bound := by
  induction m generalizing best with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan,ih,max_le_iff]
    constructor
    · rintro ⟨⟨hb,hm⟩,hs⟩
      refine ⟨hb,fun i hi ↦ ?_⟩
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he | ht
      · have hei : i = ⟨m,h⟩ := Fin.ext he
        rwa [hei]
      · exact hs i ht
    · rintro ⟨hb,hs⟩
      exact ⟨⟨hb,hs ⟨m,h⟩ (Nat.lt_succ_self _)⟩,fun i hi ↦ hs i (Nat.lt_succ_of_lt hi)⟩

theorem enumerate_eq_maxScore : g.enumerate = g.maxScore := by
  refine le_antisymm ?_ ?_
  · rw [enumerate,scan_le_iff]
    obtain ⟨w,hw⟩ := g.maxScore_attained
    exact ⟨(g.score_nonneg w).trans_eq hw.symm,
      fun i _ ↦ le_sup' g.score (mem_univ (g.decode i))⟩
  · refine sup'_le _ _ (fun w _ ↦ ?_)
    have h := ((g.scan_le_iff _ le_rfl 0 g.enumerate).mp le_rfl).2
    simpa using h (g.decode.symm w) (g.decode.symm w).isLt

/-- States visited by the downward scan, including the terminal state.
The first argument is the number of indices still to process. -/
inductive Running : ℕ → ℚ → Prop where
  | start : Running g.wordCount 0
  | step {m : ℕ} {best : ℚ} (h : m < g.wordCount) (hr : Running (m+1) best) :
      Running m (max best (g.score (g.decode ⟨m,h⟩)))

theorem running_le {m : ℕ} {best : ℚ} (hr : g.Running m best) : m ≤ g.wordCount := by
  cases hr with
  | start => exact le_rfl
  | step h _ => exact h.le

/-- Every partial maximum inherits any bound that holds for zero and
for every individual score. -/
theorem running_invariant {P : ℚ → Prop} (hz : P 0) (hs : ∀ w : g.Word, P (g.score w))
    {m : ℕ} {best : ℚ} (hr : g.Running m best) : P best := by
  induction hr with
  | start => exact hz
  | @step m best h _ ih =>
    rcases le_total best (g.score (g.decode ⟨m,h⟩)) with hle | hle
    · rw [max_eq_right hle]
      exact hs _
    · rw [max_eq_left hle]
      exact ih

theorem running_eq {m : ℕ} {best : ℚ} (hr : g.Running m best) :
    g.scan m (g.running_le hr) best = g.enumerate := by
  induction hr with
  | start => rfl
  | step _ _ ih => rw [scan] at ih; exact ih

/-- The scan visits a state at each intermediate count. -/
theorem running_exists {m : ℕ} (hm : m ≤ g.wordCount) : ∃ best, g.Running m best := by
  induction hm using Nat.decreasingInduction with
  | self => exact ⟨_,.start⟩
  | of_succ m h ih =>
    obtain ⟨best,hr⟩ := ih
    exact ⟨_,.step h hr⟩

/-- Each actual array index uses at most `bits` binary digits. -/
theorem index_bits (i : Fin g.wordCount) : i.val.size ≤ g.bits := by
  rw [Nat.size_le]
  exact i.isLt.trans_le ((g.wordCount_eq).le.trans g.card_word_le)

/-- The counter at initialization can require one extra bit if the
array count itself is a power of two. -/
theorem counter_bits {m : ℕ} {best : ℚ} (hr : g.Running m best) :
    m.size ≤ g.bits + 1 := by
  have hm := (g.running_le hr).trans (g.wordCount_eq.le.trans g.card_word_le)
  rw [Nat.size_le,pow_succ]
  have hp : 0 < 2^g.bits := by positivity
  omega

end Grid

/-- An explicit polynomial bound in t and log₂ t for all word indices. -/
theorem level_index_bits (n : ℕ) (hn : 1 ≤ n) (i : Fin (level n).wordCount) :
    i.val.size ≤ 70 * 9 * 2^16 * n * (level n).t^66 :=
  ((level n).index_bits i).trans (level_slots_bits n hn)

/-- At every step, the count has a polynomial bit bound and the running
score satisfies every common bound for zero and the individual scores. -/
theorem level_running_bound (n : ℕ) (hn : 1 ≤ n)
    {P : ℚ → Prop} (hz : P 0) (hs : ∀ w : (level n).Word, P ((level n).score w))
    {m : ℕ} {best : ℚ} (hr : (level n).Running m best) :
    m.size ≤ 70 * 9 * 2^16 * n * (level n).t^66 + 1 ∧ P best :=
  ⟨((level n).counter_bits hr).trans (Nat.add_le_add_right (level_slots_bits n hn) _),
    (level n).running_invariant hz hs hr⟩

/-- The interval produced by the scan is certified for the sharp constant. -/
theorem enumerate_interval (n : ℕ) (hn : 1 ≤ n) :
    ((level n).enumerate : ℝ) ≤ sharp ∧ sharp ≤ ((level n).enumerate : ℝ) + 12 / 2^n := by
  rw [Grid.enumerate_eq_maxScore]
  exact maxScore_interval _ hn

/-- Requested p-bit accuracy via the scan at level p + 4. -/
theorem enumerate_error (p : ℕ) :
    0 ≤ sharp - ((level (p+4)).enumerate : ℝ) ∧
      sharp - ((level (p+4)).enumerate : ℝ) < 1 / (2 : ℝ)^p := by
  rw [Grid.enumerate_eq_maxScore]
  exact maxScore_error p

end ProofAtlas.LiebOxford
