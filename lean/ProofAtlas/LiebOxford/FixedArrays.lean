module

public import ProofAtlas.LiebOxford.Encoding
public import ProofAtlas.LiebOxford.Witness

/-!
# The restricted moment quotient for fixed particle number

The finite summation includes every word of the original length with
at most N occupied slots per row. Reindexing by occupied slots is used
only to prove that its set of scores equals that for shorter rows. The
summation itself retains all multiplicities and the original exponent.
-/

@[expose] public section

namespace ProofAtlas.LiebOxford

open Finset

namespace Grid

variable (g : Grid) {N : ℕ}

def occupied (r : g.Row) : Finset (Fin g.K) := univ.filter fun i => r i ≠ none

abbrev Restricted (N : ℕ) :=
  {w : g.Word // ∀ a, (g.occupied (w a)).card ≤ N}

def restrictedScore (w : g.Restricted N) : ℚ := g.score w.1

def restrictedQuotient (N : ℕ) : ℚ :=
  moment (fun w : g.Restricted N => g.restrictedScore w) g.exponent

/-- A grid with exactly N slots, used only in the proof. -/
abbrev resize (hN : 0 < N) : Grid := {g with K := N, hK := hN}

theorem restrictedScore_nonneg (w : g.Restricted N) : 0 ≤ g.restrictedScore w :=
  g.score_nonneg w.1

private theorem sparse_fits (hN : 0 < N) (i : g.Cell) (s : Finset (Fin g.Q)) (a : Fin g.Q) :
    (g.occupied (g.sparse i s a)).card ≤ N := by
  have hs : g.occupied (g.sparse i s a) ⊆ {⟨0, g.hK⟩} := by
    intro j hj
    have h := (mem_filter.mp hj).2
    by_contra hne
    simp only [mem_singleton] at hne
    simp [sparse, hne] at h
  exact (card_le_card hs).trans (by rw [card_singleton]; exact hN)

theorem restricted_two_scores (hN : 0 < N) :
    ∃ u v : g.Restricted N, 0 < g.restrictedScore u ∧ g.restrictedScore u < g.restrictedScore v := by
  let j : Fin g.side := ⟨0, g.hside⟩
  let i : g.Cell := (j,j,j)
  let a : Fin g.Q := ⟨0, Nat.zero_lt_of_lt g.hQ⟩
  have hroot : 1 < ceilCubeRoot (g.Q ^ 2) := by
    rw [← not_le, ceilCubeRoot_le_iff, one_pow]
    exact not_le.mpr (g.hQ.trans_le (Nat.le_self_pow (by decide) _))
  have hroot' : (1 : ℚ) < ceilCubeRoot (g.Q ^ 2) := by exact_mod_cast hroot
  have hx : 0 < g.h * g.A i i / 2 := div_pos (mul_pos g.hh (g.A_pos i i)) (by decide)
  refine ⟨⟨g.sparse i {a}, g.sparse_fits hN i _⟩, ⟨g.sparse i univ, g.sparse_fits hN i _⟩, ?_⟩
  simp only [restrictedScore, rare_score, full_score]
  exact ⟨div_pos hx (zero_lt_one.trans hroot'), div_lt_self hx hroot'⟩

theorem restricted_denominator_pos (hN : 0 < N) :
    0 < ∑ w : g.Restricted N, g.restrictedScore w ^ g.exponent := by
  obtain ⟨_, _, hu, _⟩ := g.restricted_two_scores hN
  exact powerSum_pos g.restrictedScore_nonneg hu _

theorem restrictedQuotient_pos (hN : 0 < N) : 0 < g.restrictedQuotient N := by
  obtain ⟨_, _, hu, _⟩ := g.restricted_two_scores hN
  exact moment_pos g.restrictedScore_nonneg hu _

theorem restricted_strict (hN : 0 < N) :
    ∃ w : g.Restricted N, g.restrictedQuotient N < g.restrictedScore w := by
  obtain ⟨_, _, hu, huv⟩ := g.restricted_two_scores hN
  exact exists_score_gt g.restrictedScore_nonneg hu _ huv

theorem restricted_lower (hN : 0 < N) (w : g.Restricted N) :
    g.restrictedScore w * (1 - 1 / (16 * (g.t : ℚ))) ≤ g.restrictedQuotient N := by
  have ht := g.ht
  obtain ⟨_, _, hu, _⟩ := g.restricted_two_scores hN
  have hcard : Fintype.card (g.Restricted N) ≤ 2 ^ g.bits :=
    (Fintype.card_le_of_injective _ Subtype.val_injective).trans g.card_word_le
  simpa only [restrictedQuotient, exponent, Nat.cast_mul, Nat.cast_ofNat] using
    (score_loss g.restrictedScore_nonneg hu (by omega : 1 < 16 * g.t) g.bits_pos hcard w)

noncomputable section

/-- Delete vacant slots, preserve the order of occupied slots and fill the
remaining slots with the empty symbol. -/
def repack (hN : 0 < N) (w : g.Restricted N) : (g.resize hN).Word :=
  fun a => (g.resize hN).pack (g.occupied (w.1 a)) (w.2 a) (w.1 a)

theorem repack_count (hN : 0 < N) (w : g.Restricted N) (i : g.Cell) :
    (g.resize hN).count (g.repack hN w) i = g.count w.1 i := by
  apply Nat.cast_injective (R := ℝ)
  rw [count_sum, count_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [repack, pack_count]
  exact sum_subset (subset_univ _) fun j _ hj => by
    have he : w.1 a j = none := by simpa [occupied] using hj
    simp [he]

theorem repack_pairs (hN : 0 < N) (w : g.Restricted N) :
    (g.resize hN).pairSum (g.repack hN w) = g.pairSum w.1 := by
  apply Rat.cast_injective (α := ℝ)
  rw [pairSum_sum, pairSum_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [repack, pack_pairs]
  let s := g.occupied (w.1 a)
  have he (i) (hi : i ∉ s) : w.1 a i = none := by simpa [s, occupied] using hi
  have hpair (x y : Option g.Cell) : (g.resize hN).pair x y = g.pair x y := by
    cases x <;> cases y <;> rfl
  simp_rw [hpair]
  unfold rowPairs
  refine Eq.trans ?_ (sum_subset (subset_univ s) (fun i _ hi => ?_))
  · exact sum_congr rfl fun i _ => sum_subset (subset_univ s) fun j _ hj => by
      cases w.1 a i <;> simp [he j hj, pair]
  · simp [he i hi, pair]

theorem repack_score (hN : 0 < N) (w : g.Restricted N) :
    (g.resize hN).score (g.repack hN w) = g.restrictedScore w := by
  unfold restrictedScore score G Hhat directSum
  simp_rw [repack_count, repack_pairs]
  rfl

theorem repack_occupied (hN : 0 < N) (w : g.Restricted N) (a : Fin g.Q) :
    ((g.resize hN).occupied (g.repack hN w a)).card ≤ (g.occupied (w.1 a)).card := by
  let s := g.occupied (w.1 a)
  let e := (g.resize hN).slots s (w.2 a)
  have h : (g.resize hN).occupied (g.repack hN w a) ⊆ univ.image e := by
    intro j hj
    by_contra hj'
    have hnot : ¬∃ i, e i = j := by simpa using hj'
    exact (mem_filter.mp hj).2 (Function.extend_apply' (fun i : s => w.1 a i.1) (fun _ => none) _ hnot)
  exact (card_le_card h).trans (by rw [card_image_of_injective _ e.injective]; simp [s])

/-- Restricted words can have many locations of the vacant slots. For
estimating one score at a time these multiplicities are irrelevant. -/
theorem exists_restricted_score (hN : 0 < N) (hK : N ≤ g.K) (w : (g.resize hN).Word) :
    ∃ v : g.Restricted N, g.restrictedScore v = (g.resize hN).score w := by
  let f := g.resize hN
  have hc (a) : (f.occupied (w a)).card ≤ N :=
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  let u : f.Restricted g.K := ⟨w, fun a => (hc a).trans hK⟩
  refine ⟨⟨f.repack g.hK u, fun a => (f.repack_occupied g.hK u a).trans (hc a)⟩, ?_⟩
  exact f.repack_score g.hK u

end

end Grid

/-- Corollary 7.1. The original exponent and denominator Q are unchanged
in the second branch. -/
def bFixed (n N : ℕ) : ℚ :=
  if (level n).K ≤ N then b n else (level (n+1)).restrictedQuotient N

end ProofAtlas.LiebOxford
