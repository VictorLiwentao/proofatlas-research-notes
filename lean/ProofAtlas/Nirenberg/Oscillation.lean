module

public import ProofAtlas.Nirenberg.MeanLimits
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Oscillation from the Laplacian

The sum of squared evaluations of the inverse Laplacian is bounded by
one. The exact bound follows from the diagonal addition formula and
telescoping, with the constant harmonic omitted.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic

open Surface Sobolev Filter Topology

variable {u : Sphere → ℝ} {D : ℝ}

theorem truncation_uniform_smooth (hu : Smooth u) :
    TendstoUniformly (truncation u) u atTop := by
  obtain ⟨v,hv,ht⟩ := uniform_limit (h2_bound hu)
  have h₁ := mean_of_uniform (fun n => (smooth_synth n _).continuous) hv ht
  have h₂ := (truncation_approximates hu).meanSq
  have h₃ := (h₁.const_mul 2).add (h₂.const_mul 2)
  simp only [mul_zero,add_zero] at h₃
  have he : pairing (v-u) (v-u) ≤ 0 := by
    refine ge_of_tendsto h₃ (Eventually.of_forall fun n => ?_)
    have hv' := pairing_triangle hv (smooth_synth n (coefficient u)).continuous hu.continuous
    have e : pairing (v-synth n (coefficient u)) (v-synth n (coefficient u)) =
        pairing (synth n (coefficient u)-v) (synth n (coefficient u)-v) := by
      unfold pairing
      congr 1
      ext
      simp only [Pi.sub_apply]
      ring
    rw [e] at hv'
    exact hv'
  have hvu := sub_eq_zero.mp (pairing_zero (hv.sub hu.continuous)
    (le_antisymm he (pairing_nonneg _)))
  exact hvu ▸ ht

theorem inverse_eigen_sq (n : ℕ) (s : Sphere) :
    (∑ i ∈ modes n, (Yhat i s / eigen i)^2) ≤ 1 := by
  rw [modes, Finset.sum_sigma, Finset.sum_range_succ']
  have he (l : ℕ) :
      (∑ j : Fin (2*(l+1)+1), (Yhat ⟨l+1,j⟩ s / eigen ⟨l+1,j⟩)^2) =
        1 / ((l:ℝ)+1)^2 - 1 / ((l:ℝ)+1+1)^2 := by
    simp only [eigen, div_pow, ← Finset.sum_div, addition_diagonal, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hsum := Finset.sum_range_sub' (fun l : ℕ => 1 / ((l:ℝ)+1)^2) n
  simp only [Nat.cast_add, Nat.cast_one] at hsum
  simp_rw [he]
  rw [hsum]
  simp [eigen]
  exact sq_nonneg _

def centered (u : Sphere → ℝ) := u - fun _ : Sphere => average u

theorem centered_smooth (hu : Smooth u) : Smooth (centered u) := hu.sub (smooth_const _)

theorem centered_const_mode (hu : Smooth u) (i : Mode) (hi : i.1 = 0) :
    coefficient (centered u) i = 0 := by
  rw [centered, coefficient_sub hu (smooth_const _), Pi.sub_apply, coefficient_const, ite_eq_left hi]
  obtain ⟨l,m⟩ := i
  change l = 0 at hi
  subst l
  have he : m = 0 := by ext; omega
  subst m
  simp [coefficient, Yhat_zero, pairing]

theorem centered_lap (hu : Smooth u) : lapSphere (centered u) = lapSphere u := by
  refine (isLap (centered_smooth hu)).unique (fun c p => ?_)
  rw [← isLap hu c p]
  have he : centered u = fun s => u s + -average u := by
    ext; simp [centered, sub_eq_add_neg]
  rw [he, L_add hu (smooth_const _), L_const, add_zero]

theorem centered_sq_le (hu : Smooth u) (s : Sphere) :
    (centered u s)^2 ≤ pairing (lapSphere u) (lapSphere u) := by
  have hc := centered_smooth hu
  apply le_of_tendsto (((truncation_uniform_smooth hc).tendsto_at s).pow 2)
  refine Eventually.of_forall fun n => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (modes n)
    (fun i => Yhat i s / eigen i) (fun i => -coefficient (lapSphere u) i)
  have he : (∑ i ∈ modes n, Yhat i s / eigen i * -coefficient (lapSphere u) i) =
      truncation (centered u) n s := by
    simp only [truncation, synth, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← centered_lap hu, coefficient_lap hc (smooth_lapSphere hc) (isLap hc)]
    by_cases hi : i.1 = 0
    · simp [centered_const_mode hu i hi]
    · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi
      have hp : 0 < eigen i := by unfold eigen; positivity
      field_simp
  rw [he] at h
  simp only [neg_sq] at h
  exact h.trans ((mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (inverse_eigen_sq n s)).trans (bessel_l2 (smooth_lapSphere hu) _))

theorem centered_h2 (hu : Smooth u) (h : pairing (lapSphere u) (lapSphere u) ≤ D^2) :
    H2Bound (coefficient (centered u)) (4*D^2) := by
  have hc := centered_smooth hu
  have hb := h2_bound hc
  rw [centered_lap hu] at hb
  have hv := pairing_add_bound hc (show Smooth (-lapSphere u) from (smooth_lapSphere hu).neg)
  have hn : pairing (-lapSphere u) (-lapSphere u) = pairing (lapSphere u) (lapSphere u) := by
    simp [pairing]
  rw [hn, ← sub_eq_add_neg] at hv
  have he := pairing_upper hc (P := |D|) fun s => sq_le_sq.mp ((centered_sq_le hu s).trans h)
  rw [sq_abs] at he
  exact fun t => (hb t).trans (by linarith)


variable {K : Sphere → ℝ} {b B : ℝ}

theorem lap_bound_of_floor (hK : Smooth K) (h : Realizes K u) (hb : 0 < b)
    (hf : ∀ s, b ≤ reciprocal u s) (hB : pairing K K ≤ B^2) :
    pairing (lapSphere u) (lapSphere u) ≤ (B / b^2)^2 := by
  have hp := smooth_areaRatio h.1
  have hq : Smooth (K * areaRatio u) := hK.mul hp
  have he : lapSphere u = 1 - K * areaRatio u :=
    (isLap h.1).unique (fun c p => areaRatio_lap h c p)
  have h₁ : pairing (K * areaRatio u) 1 = 1 := by
    simpa [pairing] using mean_test hK h
  have h₂ : pairing 1 1 = 1 := by simp [pairing, average_one]
  have h₃ := pairing_mul_bound hp hK (C := (1/b^2)^2)
    (fun s => pow_le_pow_left₀ (areaRatio_pos u s).le (areaRatio_le hb hf s) 2)
  rw [mul_comm (areaRatio u) K] at h₃
  rw [he, pairing_difference (show Smooth 1 from smooth_const 1) hq, h₁, h₂]
  have hh := h₃.trans (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul] at hh
  rw [div_pow]
  linarith

theorem minimum_le_size (hK : Smooth K) (h : Realizes K u)
    (hB : pairing K K ≤ B^2) (hB1 : 1 ≤ B) :
    minimum (reciprocal u) ≤ B := by
  let m := minimum (reciprocal u)
  have hs := h.1.reciprocal
  obtain ⟨x,hx⟩ := hs.minimum_attained
  have hm : 0 < m := by unfold m; rw [← hx]; exact Real.exp_pos _
  have h₁ := pairing_cauchy hK (smooth_areaRatio h.1)
  rw [mean_test hK h, one_pow] at h₁
  have h₂ := pairing_upper (smooth_areaRatio h.1) (P := 1/m^2)
    (fun s => by rw [abs_of_pos (areaRatio_pos u s)]; exact areaRatio_le hm hs.minimum_le s)
  have h₃ := h₁.trans (mul_le_mul hB h₂ (pairing_nonneg _) (sq_nonneg _))
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul] at h₃
  exact le_of_not_gt fun e => h₃.not_gt
    (pow_lt_pow_left₀ (e.trans_le (le_self_pow₀ (by linarith) (by decide : 2 ≠ 0)))
      (by linarith) (by decide))

theorem reciprocal_bound (hK : Smooth K) (h : Realizes K u) (hb : 0 < b)
    (hf : ∀ s, b ≤ reciprocal u s) (hB : pairing K K ≤ B^2) (hB1 : 1 ≤ B) (s : Sphere) :
    reciprocal u s ≤ B * 4^⌈2 * (B / b^2)⌉₊ := by
  let D := B / b^2
  let j := ⌈2*D⌉₊
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨x,hx⟩ := h.1.reciprocal.minimum_attained
  have hm := hx.trans_le (minimum_le_size hK h hB hB1)
  have hl := lap_bound_of_floor hK h hb hf hB
  have hc (y) : |u y - average u| ≤ D :=
    abs_le_of_sq_le_sq ((centered_sq_le h.1 y).trans hl) hD.le
  have ho : u x - u s ≤ (j:ℝ) * 1 := by
    have he : 2*D ≤ (j:ℝ) := Nat.le_ceil _
    linarith [(abs_le.mp (hc x)).2, (abs_le.mp (hc s)).1]
  have he : Real.exp (u x-u s) ≤ (4:ℝ)^j := by
    refine (Real.exp_le_exp.mpr ho).trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.trans_le (by norm_num)).le _
  have hr : reciprocal u s = reciprocal u x * Real.exp (u x-u s) := by
    rw [reciprocal, reciprocal, ← Real.exp_add]
    ring_nf
  rw [hr]
  exact mul_le_mul hm he (Real.exp_pos _).le hB0.le

end ProofAtlas.Nirenberg.Harmonic
