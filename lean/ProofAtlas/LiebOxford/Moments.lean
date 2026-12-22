module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite rational moment inequalities for the Lieb–Oxford formula

The estimate uses Bernoulli's inequality twice. It needs neither a real
logarithm nor a real root, even in the proof.
-/

@[expose] public section

namespace ProofAtlas.LiebOxford

open Finset

variable {ι : Type*} [Fintype ι]

/-- Consecutive power sums of the scores. -/
def moment (f : ι → ℚ) (p : ℕ) : ℚ :=
  (∑ i, f i ^ (p + 1)) / ∑ i, f i ^ p

variable {f : ι → ℚ} (hf : ∀ i, 0 ≤ f i) {u : ι} (hu : 0 < f u)
include hf hu

theorem powerSum_pos (p : ℕ) : 0 < ∑ i, f i ^ p :=
  sum_pos' (fun i _ => pow_nonneg (hf i) _) ⟨u, mem_univ _, pow_pos hu _⟩

theorem moment_pos (p : ℕ) : 0 < moment f p :=
  div_pos (powerSum_pos hf hu _) (powerSum_pos hf hu _)

theorem moment_mul (p : ℕ) :
    moment f p * (∑ i, f i ^ p) = ∑ i, f i ^ (p + 1) :=
  div_mul_cancel₀ _ (powerSum_pos hf hu p).ne'

/-- A positive score below another score suffices for strictness. -/
theorem exists_score_gt (p : ℕ) {v : ι} (huv : f u < f v) :
    ∃ i, moment f p < f i := by
  by_contra! h
  have hlt : ∑ i, f i ^ (p + 1) < moment f p * (∑ i, f i ^ p) := by
    rw [mul_sum]
    simp_rw [pow_succ']
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (pow_nonneg (hf i) _))
      ⟨u, mem_univ _, mul_lt_mul_of_pos_right (huv.trans_le (h v)) (pow_pos hu _)⟩
  exact (moment_mul hf hu p).symm.not_lt hlt

omit hf hu in
private theorem bernoulli_score {x b : ℚ} (hx : 0 ≤ x) (hb : 0 < b) {p : ℕ} (hp : p ≠ 0) :
    (p + 1 : ℚ) * b * x ^ p - p * x ^ (p + 1) ≤ b ^ (p + 1) := by
  rcases hx.eq_or_lt with rfl | h
  · simp [zero_pow hp, pow_nonneg hb.le]
  have ha : -2 ≤ b / x - 1 := by linarith [div_pos hb h]
  have hs := one_add_mul_le_pow ha (p + 1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos h _)] at hs
  convert hs using 1
  push_cast
  rw [pow_succ]
  field_simp
  ring

/-- An algebraic power-mean estimate for the moment quotient. -/
theorem sum_le_card_mul_moment_pow {p : ℕ} (hp : p ≠ 0) :
    (∑ i, f i ^ p) ≤ Fintype.card ι * moment f p ^ p := by
  have hb := moment_pos hf hu p
  apply le_of_mul_le_mul_left _ hb
  have hs := sum_le_sum (s := univ) fun i _ => bernoulli_score (hf i) hb hp
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    ← moment_mul hf hu p, pow_succ (moment f p)] at hs
  linarith

/-- Loss bound when there are at most 2^q terms and p = a q. -/
theorem score_loss {a q : ℕ} (ha : 1 < a) (hq : 0 < q)
    (hcard : Fintype.card ι ≤ 2 ^ q) (i : ι) :
    f i * (1 - 1 / a) ≤ moment f (a * q) := by
  have ha' : (1 : ℚ) < a := by exact_mod_cast ha
  have ha0 : 0 < (a : ℚ) := by linarith
  have hε : 0 < 1 - 1 / (a : ℚ) := sub_pos.mpr ((div_lt_one ha0).mpr ha')
  have hstep : 2 * (1 - 1 / (a : ℚ)) ^ a ≤ 1 := by
    have he : (2 : ℚ) ≤ (1 + 1 / (a : ℚ)) ^ a := by
      have he₀ : -2 ≤ 1 / (a : ℚ) := by linarith [one_div_pos.mpr ha0]
      refine le_trans ?_ (one_add_mul_le_pow he₀ a)
      field_simp
      norm_num
    calc
      _ ≤ (1 + 1 / (a : ℚ)) ^ a * (1 - 1 / (a : ℚ)) ^ a :=
        mul_le_mul_of_nonneg_right he (pow_nonneg hε.le _)
      _ ≤ 1 := by
        rw [← mul_pow]
        apply pow_le_one₀ (by positivity)
        nlinarith [sq_nonneg (1 / (a : ℚ))]
  have hcount : (Fintype.card ι : ℚ) * (1 - 1 / (a : ℚ)) ^ (a*q) ≤ 1 := by
    have hc : (Fintype.card ι : ℚ) ≤ 2 ^ q := by exact_mod_cast hcard
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hε.le _)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) hstep
  have hp : a*q ≠ 0 := by positivity
  have hb := moment_pos hf hu (a*q)
  apply le_of_pow_le_pow_left₀ hp hb.le
  have hi := single_le_sum (f := fun j => f j ^ (a*q))
    (fun j _ => pow_nonneg (hf j) _) (mem_univ i)
  rw [mul_pow]
  calc
    _ ≤ (Fintype.card ι * moment f (a*q) ^ (a*q)) * (1 - 1 / (a : ℚ)) ^ (a*q) :=
      mul_le_mul_of_nonneg_right (hi.trans (sum_le_card_mul_moment_pow hf hu hp))
        (pow_nonneg hε.le _)
    _ = ((Fintype.card ι : ℚ) * (1 - 1 / (a : ℚ)) ^ (a*q)) * moment f (a*q) ^ (a*q) :=
      by ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hb.le _) hcount

end ProofAtlas.LiebOxford
