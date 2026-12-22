module

public import ProofAtlas.Nirenberg.Gaunt

/-! # Geometric energy and the two integrated tests of Lemma 2.1 -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Surface
open MeasureTheory

def energy (p : Sphere → ℝ) : ℝ :=
  pairing p p + (∫ q, G p p true q * area q)/total

theorem G_nonneg (p : Sphere → ℝ) (c : Bool) (q : Plane) : 0 ≤ G p p c q := by
  unfold G gradPair
  exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem energy_nonneg (p : Sphere → ℝ) : 0 ≤ energy p := by
  unfold energy pairing average
  refine add_nonneg (div_nonneg (integral_nonneg ?_) total_pos.le)
    (div_nonneg (integral_nonneg ?_) total_pos.le)
  · exact fun q => mul_nonneg (mul_self_nonneg _) (area_pos q).le
  · exact fun q => mul_nonneg (G_nonneg _ _ _) (area_pos q).le

def areaRatio (u : Sphere → ℝ) (s : Sphere) := Real.exp (2 * u s)

variable {K u : Sphere → ℝ}

theorem smooth_areaRatio (hu : Smooth u) : Smooth (areaRatio u) := (hu.scale 2).exp

theorem areaRatio_pos (u : Sphere → ℝ) (s : Sphere) : 0 < areaRatio u s := Real.exp_pos _

theorem areaRatio_eq (u : Sphere → ℝ) (s : Sphere) :
    areaRatio u s * reciprocal u s ^ 2 = 1 := by
  rw [areaRatio, reciprocal, sq, ← Real.exp_add, ← Real.exp_add]
  ring_nf
  exact Real.exp_zero

theorem areaRatio_lap (h : Realizes K u) (c : Bool) (p : Plane) :
    L u c p = 1 - K (chart c p) * areaRatio u (chart c p) := by
  rw [← h.2 c p, gauss_density h.1, Real.exp_neg, areaRatio, L]
  have hp := Real.exp_pos (2 * u (chart c p))
  field_simp
  ring

theorem D_areaRatio (hu : Smooth u) (c a : Bool) (p : Plane) :
    D a (areaRatio u ∘ chart c) p = areaRatio u (chart c p) * (2 * D a (u ∘ chart c) p) := by
  have h := (((hu.reg c 0).diff a p).const_mul 2).exp.deriv
  rw [step_zero] at h
  exact h

theorem G_areaRatio (hu : Smooth u) (c : Bool) (p : Plane) :
    G (areaRatio u * areaRatio u) u c p = G (areaRatio u) (areaRatio u) c p := by
  have hs := smooth_areaRatio hu
  rw [G_comm]
  change G u (fun s => areaRatio u s * areaRatio u s) c p = _
  rw [G_mul u hs hs]
  simp only [G, gradPair, D_areaRatio hu]
  ring

theorem mean_test (hK : Smooth K) (h : Realizes K u) :
    pairing K (areaRatio u) = 1 := by
  have hp := smooth_areaRatio h.1
  have hKp : Smooth (K * areaRatio u) := hK.mul hp
  have hF : Smooth (1 - K * areaRatio u) := (smooth_const 1).sub hKp
  have hg := green (smooth_const 1) h.1 hF (areaRatio_lap h true)
  rw [pairing_sub (smooth_const _) (show Smooth 1 from smooth_const 1) hKp] at hg
  have e : pairing (fun _ => 1) 1 = 1 := by simp [pairing, average_one]
  have e' : pairing (fun _ => 1) (K * areaRatio u) = pairing K (areaRatio u) := by simp [pairing]
  rw [e,e'] at hg
  simp only [G_const_left, zero_mul, integral_zero, neg_zero, zero_div] at hg
  exact (sub_eq_zero.mp hg).symm

theorem energy_test (hK : Smooth K) (h : Realizes K u) :
    pairing K (areaRatio u * areaRatio u * areaRatio u) = energy (areaRatio u) := by
  let p := areaRatio u
  have hp : Smooth p := smooth_areaRatio h.1
  have hp2 : Smooth (p*p) := hp.mul hp
  have hKp : Smooth (K*p) := hK.mul hp
  have hF : Smooth (1 - K*p) := (smooth_const 1).sub hKp
  have hg := green hp2 h.1 hF (areaRatio_lap h true)
  rw [pairing_sub hp2 (show Smooth 1 from smooth_const 1) hKp] at hg
  have e : pairing (p*p) 1 = pairing p p := by simp [pairing]
  have e' : pairing (p*p) (K*p) = pairing K (p*p*p) := by
    unfold pairing
    congr 1
    ext
    simp only [Pi.mul_apply]
    ring
  rw [e,e'] at hg
  unfold p at hg
  simp only [G_areaRatio h.1, neg_div] at hg
  unfold energy
  linarith

theorem G_cube {p : Sphere → ℝ} (hp : Smooth p) (q : Plane) :
    G (p*p*p) (p*p*p) true q = 9 * (p (chart true q))^4 * G p p true q := by
  have hg (f : Sphere → ℝ) :
      G f (p*p*p) true q = 3 * (p (chart true q))^2 * G f p true q := by
    change G f (fun s => p s * p s * p s) true q = _
    rw [G_mul f (hp.mul hp) hp, G_mul f hp hp]
    ring
  rw [hg, G_comm (p*p*p) p, hg]
  ring

/-- Homogeneous form of the cubic estimate, avoiding division by b. -/
theorem cubic_estimate {p : Sphere → ℝ} {b : ℝ} (hp : Smooth p)
    (h0 : ∀ s, 0 ≤ p s) (hb : ∀ s, b^2 * p s ≤ 1) :
    b^8 * energy (p*p*p) ≤ 9 * energy p := by
  have h4 (s : Sphere) : b^8 * (p s)^4 ≤ 1 := by
    have h := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (h0 s)) (hb s) 4
    rwa [mul_pow, ← pow_mul, one_pow] at h
  have hp3 : Smooth (p*p*p) := (hp.mul hp).mul hp
  have he : b^8 * pairing (p*p*p) (p*p*p) ≤ 9 * pairing p p := by
    unfold pairing average
    rw [← mul_div_assoc, ← mul_div_assoc, ← integral_const_mul, ← integral_const_mul]
    apply div_le_div_of_nonneg_right _ total_pos.le
    refine integral_mono ((surface_integrable (hp3.mul hp3)).const_mul _)
      ((surface_integrable (hp.mul hp)).const_mul _) ?_
    intro q
    let s := chart true q
    change b^8 * (p s * p s * p s * (p s * p s * p s) * area q) ≤ 9 * (p s * p s * area q)
    have hm := mul_le_mul_of_nonneg_right (h4 s)
      (mul_nonneg (mul_self_nonneg (p s)) (area_pos q).le)
    nlinarith [mul_nonneg (mul_self_nonneg (p s)) (area_pos q).le]
  have hg : b^8 * ((∫ q, G (p*p*p) (p*p*p) true q * area q) / total) ≤
      9 * ((∫ q, G p p true q * area q) / total) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← integral_const_mul, ← integral_const_mul]
    apply div_le_div_of_nonneg_right _ total_pos.le
    refine integral_mono ((integrable_gradPair hp3 hp3).const_mul _)
      ((integrable_gradPair hp hp).const_mul _) ?_
    intro q
    dsimp only
    rw [G_cube hp]
    have hm := mul_le_mul_of_nonneg_right (h4 (chart true q))
      (mul_nonneg (G_nonneg p true q) (area_pos q).le)
    linarith
  rw [energy, energy, mul_add, mul_add]
  exact add_le_add he hg

theorem cubic_areaRatio (hu : Smooth u) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ s, b ≤ reciprocal u s) :
    b^8 * energy (areaRatio u * areaRatio u * areaRatio u) ≤ 9 * energy (areaRatio u) := by
  refine cubic_estimate (smooth_areaRatio hu) (fun s => (areaRatio_pos u s).le) ?_
  intro s
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (hf s) 2) (areaRatio_pos u s).le).trans
    (areaRatio_eq u s).le

end ProofAtlas.Nirenberg.Surface
