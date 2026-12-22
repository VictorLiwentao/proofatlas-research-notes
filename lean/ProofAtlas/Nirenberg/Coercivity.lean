module

public import ProofAtlas.Nirenberg.Duality

/-!
# Numerical implications of the energy tests

These inequalities are for coefficient arrays. The two pairings in §2 and
the cubic test estimate are explicit inputs to `tested_estimates`. Establishing
those identities for a sphere metric needs the harmonic transform and the
geometric integration by parts formula.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic
open Filter Topology

theorem pair_sq {F p : Coeff} {B C : ℝ} (hF : DualBound F B) (hp : H1Bound p C) :
    pair F p ^ 2 ≤ dualSq F * h1Sq p := by
  have h := abs_pair_le hF.sharp hp.sharp
  simpa only [sq_abs, Real.sq_sqrt (mul_nonneg hF.sharp.nonneg hp.sharp.nonneg)]
    using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The two estimates of Lemma 2.1 in squared form after testing against
1 and p². Here p and q refer to the coefficient arrays of p and p³. -/
theorem tested_estimates {F p q : Coeff} {B C D b : ℝ}
    (hF : DualBound F B) (hp : H1Bound p C) (hq : H1Bound q D)
    (hm : pair F p = 1) (he : pair F q = h1Sq p)
    (hc : b ^ 8 * h1Sq q ≤ 9 * h1Sq p) :
    b ^ 4 ≤ 3 * dualSq F ∧ b ^ 8 * h1Sq p ≤ 9 * dualSq F := by
  have h1 := pair_sq hF hp
  have h2 := pair_sq hF hq
  rw [hm, one_pow] at h1
  rw [he] at h2
  have hpos : 0 < h1Sq p := lt_of_le_of_ne hp.sharp.nonneg (by
    intro h
    rw [← h, mul_zero] at h1
    linarith)
  have hb : b ^ 8 * h1Sq p ≤ 9 * dualSq F := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ = b ^ 8 * (h1Sq p) ^ 2 := by ring
      _ ≤ b ^ 8 * (dualSq F * h1Sq q) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = dualSq F * (b ^ 8 * h1Sq q) := by ring
      _ ≤ dualSq F * (9 * h1Sq p) := mul_le_mul_of_nonneg_left hc hF.sharp.nonneg
      _ = _ := by ring
  refine ⟨?_, hb⟩
  apply (sq_le_sq₀ (by positivity : 0 ≤ b^4)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hF.sharp.nonneg)).mp

  have hb' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b^8 by positivity)
  have hd := mul_le_mul_of_nonneg_left hb hF.sharp.nonneg
  nlinarith

theorem dualSq_le {f : Coeff} {C : ℝ} (h : DualBound f C) : dualSq f ≤ C :=
  h.summable.tsum_le_of_sum_le h

/-- Explicit version of the escape estimate in Proposition 3.2.
The energy bound for the floor is needed only for the particular F in the
positive score. The residual is measured against the exact projection. -/
theorem score_control {F K : Coeff} {B C r : ℝ} {n : ℕ}
    (hK : DualBound K B) (hF : DualBound F C) (hn : 0 < n)
    (hfloor : r ^ 4 ≤ 3 * dualSq F)
    (hpos : (n : ℝ) * dualSq (F - proj (4*n) K) < r) :
    r < 7 + 6 * B ∧ dualSq (F - proj (4*n) K) < (7 + 6 * B) / n := by
  have hd : DualBound (F - proj (4*n) K) (2*C+2*B) := by
    rw [sub_eq_add_neg]
    exact hF.add (hK.proj _).neg
  have hsum := hd.sharp.add (hK.proj (4*n))
  rw [sub_add_cancel] at hsum
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr := (le_mul_of_one_le_left hd.sharp.nonneg hn').trans_lt hpos
  have hr' : r < 7 + 6 * B := by
    by_contra! h
    have hr1 : 1 ≤ r := by linarith [hK.nonneg]
    have hr2 : r ^ 2 ≤ r ^ 4 := by
      nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ r ^ 2 - 1 by nlinarith)]
    have hb' := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ r)
    nlinarith [dualSq_le hsum, mul_nonneg hK.nonneg (sub_nonneg.mpr hr1)]
  refine ⟨hr', (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr ?_⟩
  rw [mul_comm]
  exact hpos.trans hr'

end ProofAtlas.Nirenberg.Harmonic
