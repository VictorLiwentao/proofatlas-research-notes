module

public import ProofAtlas.Nirenberg.ProfileChain

/-!
# A solution size determined by the floor and the target bound

We retain the constants D, E and C of Theorem 5.1. In the proof, S
denotes the quantity in parentheses in the formula for C.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg

open Surface Harmonic

def testD (b B : ℝ) := B / b^2

def testE (b B : ℝ) := B * 4^⌈2 * testD b B⌉₊

def testS (b B t : ℝ) := 1 + B + b + testE b B + testD b B + (b-t)⁻¹

def testC (b B t : ℝ) := 200 * testS b B t ^ 6

private theorem size_arithmetic {E D S t : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) (hS : 2 ≤ S)
    (h : E+D ≤ S) (ht : t ≤ S) :
    let A := E*S/2
    3 * (E + A^2 * D^2 + (A*(A+1))^2 * (350000 * D^4)) ≤ (200*S^6)^2 - t := by
  intro A
  have hs : 1 ≤ S := by linarith
  have hs' : 0 ≤ S := by linarith
  have ha : 0 ≤ A := by unfold A; positivity
  have h₁ : E*D ≤ S^2/4 := by
    linarith [pow_le_pow_left₀ (add_nonneg hE hD) h 2, sq_nonneg (E-D)]
  have h₂ : A*D ≤ S^3/8 := by
    unfold A
    linarith [mul_le_mul_of_nonneg_right h₁ hs']
  have h₃ : A+1 ≤ S^2 := by
    unfold A
    have he : E ≤ S := by linarith
    linarith [mul_le_mul_of_nonneg_right he hs',pow_le_pow_left₀ (by norm_num) hS 2]
  have h₄ : A*(A+1)*D^2 ≤ S^6/8 := calc
    _ = A*D*(A+1)*D := by ring
    _ ≤ S^3/8 * S^2 * S := mul_le_mul (mul_le_mul h₂ h₃ (by positivity) (by positivity))
      (by linarith) hD (by positivity)
    _ = _ := by ring
  have h₅ : A^2 * D^2 ≤ S^12 := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg ha hD) (h₂.trans (by
      linarith [pow_nonneg hs' 3] : S^3/8 ≤ S^3)) 2).trans (by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hs (by decide))
  have h₆ := pow_le_pow_left₀ (show 0 ≤ A*(A+1)*D^2 by positivity) h₄ 2
  have h₇ : S ≤ S^12 := le_self_pow₀ hs (by decide)
  linarith

variable {K u w : Sphere → ℝ} {t b B : ℝ}

theorem testS_lower (hb : 0 < b) (hB : 1 ≤ B) (ht : t < b) :
    2 ≤ testS b B t ∧ testE b B + testD b B ≤ testS b B t ∧
    b + (b-t)⁻¹ ≤ testS b B t := by
  have hB' := zero_lt_one.trans_le hB
  have he : 0 < testE b B := by unfold testE; positivity
  have hd : 0 < testD b B := by unfold testD; positivity
  have hh := inv_pos.mpr (sub_pos.mpr ht)
  unfold testS
  constructor
  · linarith
  constructor <;> linarith

theorem testC_ge_one (hb : 0 < b) (hB : 1 ≤ B) (ht : t < b) : 1 ≤ testC b B t := by
  have h : 1 ≤ testS b B t := le_trans (by norm_num) (testS_lower hb hB ht).1
  unfold testC
  linarith [one_le_pow₀ (n := 6) h]

theorem profile_size (hK : Smooth K) (hu : Realizes K u) (hb : 0 < b)
    (hf : ∀ s, b ≤ reciprocal u s) (hB : pairing K K ≤ B^2) (hB1 : 1 ≤ B)
    (ht : 0 ≤ t) (htb : t < b)
    (hw : Smooth w) (hp : ∀ s, 0 < w s) (he : profile (Real.sqrt t) w = reciprocal u) :
    H2Bound (coefficient w) (testC b B t ^ 2 - (Real.sqrt t)^2) := by
  let S := testS b B t
  let E := testE b B
  let D := testD b B
  obtain ⟨hs,hs₁,hs₂⟩ := testS_lower hb hB1 htb
  have hB' := zero_lt_one.trans_le hB1
  have hd : 0 ≤ D := by unfold D testD; positivity
  have hen : 0 ≤ E := by unfold E testE; positivity
  have hl : pairing (lapSphere u) (lapSphere u) ≤ D^2 := lap_bound_of_floor hK hu hb hf hB
  have hE (s) : reciprocal u s ≤ E := reciprocal_bound hK hu hb hf hB hB1 s
  have hdiv (s) : 1/(w s)^2 ≤ S := by
    have h := hf s
    rw [← he, profile, Real.sq_sqrt ht] at h
    refine (one_div_le_one_div_of_le (sub_pos.mpr htb)
      (by linarith : b-t ≤ (w s)^2)).trans ?_
    rw [one_div]
    unfold S
    linarith
  have hinv (s) : (w s)⁻¹ ≤ S := by
    have h := hdiv s
    rw [one_div, ← inv_pow] at h
    rcases le_total ((w s)⁻¹) 1 with h' | h'
    · exact h'.trans (le_trans (by norm_num) hs)
    exact (le_self_pow₀ h' (by decide : 2 ≠ 0)).trans h
  have hn := profile_norm_bound hu.1 hw he hp hE hinv hdiv
  have hd' := gradient_fourth hu.1 hl
  have hs' : t ≤ S := by
    have := inv_pos.mpr (sub_pos.mpr htb)
    unfold S
    linarith
  rw [Real.sq_sqrt ht]
  intro s
  refine ((h2_bound hw s).trans hn).trans ?_
  apply le_trans _ (size_arithmetic hen hd hs hs₁ hs')
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left hd' (sq_nonneg _))) (by norm_num)

end ProofAtlas.Nirenberg
