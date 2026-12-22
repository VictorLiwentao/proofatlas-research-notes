module

public import ProofAtlas.LiebOxford.Formula
public import Mathlib.Data.Rat.Floor

/-!
# Strict finite-array witness at every level

Sections 2, 5 and 7 of the Lieb–Oxford manuscript. This file gives a
strictly better array than the moment ratio and verifies the arithmetic of
the padding radius. Constructing a Coulomb law from that array is separate.
-/

@[expose] public section

namespace ProofAtlas.LiebOxford

open Finset

namespace Grid

variable (g : Grid)

/-- A single fixed cell in slot zero on a chosen subset of rows. -/
def sparse (i : g.Cell) (R : Finset (Fin g.Q)) : g.Word :=
  fun a u => if a ∈ R then if u = ⟨0, g.hK⟩ then some i else none else none

theorem sparse_count (i j : g.Cell) (R : Finset (Fin g.Q)) :
    g.count (g.sparse i R) j = if i = j then R.card else 0 := by
  have hrow (a : Fin g.Q) :
      (∑ u, if g.sparse i R a u = some j then 1 else 0 : ℕ) =
        if a ∈ R then if i = j then 1 else 0 else 0 := by
    rw [sum_eq_single (⟨0, g.hK⟩ : Fin g.K)]
    · by_cases h : a ∈ R <;> simp [sparse, h]
    · intro u _ hu
      simp [sparse, hu]
    · simp
  unfold count
  simp_rw [hrow]
  by_cases hij : i = j <;> simp [hij]

theorem sparse_pairSum (i : g.Cell) (R : Finset (Fin g.Q)) :
    g.pairSum (g.sparse i R) = 0 := by
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro u _
  apply sum_eq_zero
  intro v _
  by_cases h : u < v
  · have hv : v ≠ ⟨0, g.hK⟩ := by
      intro he
      subst v
      exact Nat.not_lt_zero _ h
    by_cases ha : a ∈ R <;> by_cases hu : u = ⟨0, g.hK⟩ <;>
      simp [sparse, ha, hu, hv, pair]
  · simp [h]

theorem sparse_directSum (i : g.Cell) (R : Finset (Fin g.Q)) :
    g.directSum (g.sparse i R) = (R.card : ℚ)^2 * g.A i i := by
  unfold directSum
  rw [sum_eq_single i]
  · rw [sum_eq_single i]
    · simp [sparse_count, sq]
    · intro j _ hj
      simp [sparse_count, Ne.symm hj]
    · simp
  · intro j _ hj
    simp [sparse_count, Ne.symm hj]
  · simp

theorem sparse_Hhat (i : g.Cell) (R : Finset (Fin g.Q)) :
    g.Hhat (g.sparse i R) =
      (R.card : ℚ) * ceilCubeRoot (g.Q ^ 2 * R.card) / (g.h * (g.Q : ℚ)^2) := by
  unfold Hhat
  rw [sum_eq_single i]
  · simp [sparse_count]
  · intro j _ hj
    simp [sparse_count, Ne.symm hj]
  · simp

theorem sparse_score (i : g.Cell) (R : Finset (Fin g.Q)) :
    g.score (g.sparse i R) = ((R.card : ℚ)^2 * g.A i i / (2 * (g.Q : ℚ)^2)) /
      ((R.card : ℚ) * ceilCubeRoot (g.Q ^ 2 * R.card) / (g.h * (g.Q : ℚ)^2)) := by
  have ha := g.A_pos i i
  rw [score, G, sparse_directSum, sparse_pairSum, zero_div, sub_zero, sparse_Hhat,
    max_eq_left (by positivity)]

theorem full_score (i : g.Cell) :
    g.score (g.sparse i univ) = g.h * g.A i i / 2 := by
  have hq : (0 : ℚ) < g.Q := by exact_mod_cast (Nat.zero_lt_of_lt g.hQ)
  have hh := g.hh
  rw [sparse_score, card_univ, Fintype.card_fin, ← pow_succ, ceilCubeRoot_cube]
  field_simp

theorem rare_score (i : g.Cell) (a : Fin g.Q) :
    g.score (g.sparse i {a}) = (g.h * g.A i i / 2) / ceilCubeRoot (g.Q ^ 2) := by
  have hq : (0 : ℚ) < g.Q := by exact_mod_cast (Nat.zero_lt_of_lt g.hQ)
  have hh := g.hh
  rw [sparse_score, card_singleton, mul_one, Nat.cast_one, one_pow, one_mul, one_mul]
  rw [div_div_eq_mul_div]
  congr 1
  field_simp

theorem two_positive_scores :
    ∃ u v : g.Word, 0 < g.score u ∧ g.score u < g.score v := by
  let j : Fin g.side := ⟨0, g.hside⟩
  let i : g.Cell := (j, j, j)
  let a : Fin g.Q := ⟨0, Nat.zero_lt_of_lt g.hQ⟩
  have hroot : 1 < ceilCubeRoot (g.Q ^ 2) := by
    rw [← not_le, ceilCubeRoot_le_iff, one_pow]
    exact not_le.mpr (g.hQ.trans_le (Nat.le_self_pow (by decide) _))
  have hroot' : (1 : ℚ) < ceilCubeRoot (g.Q ^ 2) := by exact_mod_cast hroot
  have hx : 0 < g.h * g.A i i / 2 := div_pos (mul_pos g.hh (g.A_pos i i)) (by decide)
  refine ⟨g.sparse i {a}, g.sparse i univ, ?_⟩
  rw [rare_score, full_score]
  exact ⟨div_pos hx (zero_lt_one.trans hroot'), div_lt_self hx hroot'⟩

theorem denominator_pos : 0 < ∑ w, g.score w ^ g.exponent := by
  obtain ⟨_, _, hu, _⟩ := g.two_positive_scores
  exact powerSum_pos g.score_nonneg hu _

theorem quotient_pos : 0 < g.quotient := by
  obtain ⟨_, _, hu, _⟩ := g.two_positive_scores
  exact moment_pos g.score_nonneg hu _

theorem strict_witness : ∃ w, g.quotient < g.score w := by
  obtain ⟨_, _, hu, huv⟩ := g.two_positive_scores
  exact exists_score_gt g.score_nonneg hu _ huv

theorem quotient_lower (w : g.Word) :
    g.score w * (1 - 1 / (16 * (g.t : ℚ))) ≤ g.quotient := by
  have ht := g.ht
  obtain ⟨_, _, hu, _⟩ := g.two_positive_scores
  simpa only [quotient, exponent, Nat.cast_mul, Nat.cast_ofNat] using
    (score_loss g.score_nonneg hu (by omega : 1 < 16 * g.t) g.bits_pos g.card_word_le w)

/-- Radius in Proposition 5.2. It is applied to words with score above the quotient. -/
def paddingRadius (w : g.Word) : ℕ :=
  1 + ⌈(2 + g.quotient) * (g.K : ℚ)^2 /
    ((g.score w - g.quotient) * g.Hhat w)⌉₊

theorem padding_margin (w : g.Word) (hw : g.quotient < g.score w) :
    (2 + g.quotient) * (g.K : ℚ)^2 / g.paddingRadius w <
      g.G w - g.quotient * g.Hhat w := by
  have hs := g.quotient_pos.trans hw
  have hd : 0 < g.Hhat w := by
    refine (g.Hhat_nonneg w).lt_of_ne ?_
    intro he
    simp [score, ← he] at hs
  have hG : 0 < g.G w := by
    by_contra! h
    simp [score, max_eq_right h] at hs
  have hgap : 0 < (g.score w - g.quotient) * g.Hhat w :=
    mul_pos (sub_pos.mpr hw) hd
  have hmul : (g.score w - g.quotient) * g.Hhat w = g.G w - g.quotient * g.Hhat w := by
    rw [sub_mul, score, max_eq_left hG.le, div_mul_cancel₀ _ hd.ne']
  have hrad : (0 : ℚ) < g.paddingRadius w := by
    unfold paddingRadius
    positivity
  rw [← hmul, div_lt_iff₀ hrad, mul_comm _ (g.paddingRadius w : ℚ), ← div_lt_iff₀ hgap]
  unfold paddingRadius
  rw [Nat.cast_add, Nat.cast_one]
  exact (Nat.le_ceil _).trans_lt (lt_add_of_pos_left _ zero_lt_one)

end Grid

theorem b_pos (n : ℕ) : 0 < b n := (level n).quotient_pos

theorem b_strict (n : ℕ) : ∃ w, b n < (level n).score w :=
  (level n).strict_witness

theorem b_lower (n : ℕ) (w : (level n).Word) :
    (level n).score w * (1 - 1 / (16 * (2 : ℚ)^n)) ≤ b n := by
  simpa only [b, show (level n).t = 2 ^ n from rfl, Nat.cast_pow, Nat.cast_ofNat]
    using (level n).quotient_lower w

/-- The finite score and strictly positive surplus after the proposed padding costs. -/
theorem b_witness (n : ℕ) : ∃ w, b n < (level n).score w ∧
    (2 + b n) * ((level n).K : ℚ)^2 / (level n).paddingRadius w <
      (level n).G w - b n * (level n).Hhat w := by
  obtain ⟨w, hw⟩ := b_strict n
  exact ⟨w, hw, (level n).padding_margin w hw⟩

end ProofAtlas.LiebOxford
