module

public import ProofAtlas.Nirenberg.Noncollapse

/-!
# Harmonic testing and H² regularity of the coefficient limit

For each eigenfunction Y the sequence pⱼY is bounded in H¹.
Consequently the difference between Fⱼpⱼ and Kpⱼ tends to zero in
each mode. The latter functions are bounded in L², hence the limit
coefficients of the logarithms have two square-integrable derivatives.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg
open Surface Harmonic MeasureTheory Filter Topology

namespace Surface

theorem grad_product {f g : Sphere → ℝ} (hf : Smooth f) (hg : Smooth g) (c : Bool) (q : Plane) :
    G (f*g) (f*g) c q ≤ 2*(f (chart c q))^2 * G g g c q + 2*(g (chart c q))^2 * G f f c q := by
  have hd (a : Bool) : D a ((f*g) ∘ chart c) q =
      D a (f ∘ chart c) q * g (chart c q) + f (chart c q) * D a (g ∘ chart c) q :=
    congrFun ((hf.reg c 0).D_mul (hg.reg c 0) a) q
  have h (a : Bool) : D a ((f*g) ∘ chart c) q * D a ((f*g) ∘ chart c) q ≤
      2*(f (chart c q))^2 * (D a (g ∘ chart c) q * D a (g ∘ chart c) q) +
      2*(g (chart c q))^2 * (D a (f ∘ chart c) q * D a (f ∘ chart c) q) := by
    rw [hd]
    linarith [sq_nonneg (D a (f ∘ chart c) q * g (chart c q) -
      f (chart c q) * D a (g ∘ chart c) q)]
  unfold G gradPair
  linarith [mul_le_mul_of_nonneg_left (add_le_add (h true) (h false))
    (by positivity : 0 ≤ den q ^ 2 / 4)]

theorem product_energy {f g : Sphere → ℝ} {A B : ℝ} (hf : Smooth f) (hg : Smooth g)
    (ha : ∀ s, f s ^ 2 ≤ A^2) (hb : ∀ s, g s ^ 2 ≤ B^2) :
    energy (f*g) ≤ 2*A^2 * energy g + 2*B^2 * energy f := by
  have hp : pairing (f*g) (f*g) ≤ 2*A^2 * pairing g g + 2*B^2 * pairing f f := by
    linarith [pairing_mul_bound hf hg ha, mul_nonneg (sq_nonneg A) (pairing_nonneg g),
      mul_nonneg (sq_nonneg B) (pairing_nonneg f)]
  have hs : Smooth (f*g) := hf.mul hg
  unfold energy
  rw [mul_add, mul_add (2*B^2), add_add_add_comm (2*A^2 * pairing g g)]
  refine add_le_add hp ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_gradPair hg hg).const_mul _) ((integrable_gradPair hf hf).const_mul _)]
  apply div_le_div_of_nonneg_right _ total_pos.le
  refine integral_mono (integrable_gradPair hs hs)
    (((integrable_gradPair hg hg).const_mul _).add ((integrable_gradPair hf hf).const_mul _)) ?_
  intro q
  have ht : G (f*g) (f*g) true q ≤ 2*A^2 * G g g true q + 2*B^2 * G f f true q := by
    refine (grad_product hf hg true q).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [ha (chart true q)])
      (G_nonneg _ _ _)) (mul_le_mul_of_nonneg_right (by linarith [hb (chart true q)])
      (G_nonneg _ _ _))
  dsimp only
  linarith [mul_le_mul_of_nonneg_right ht (area_pos q).le]

end Surface

namespace Family
variable {K : Sphere → ℝ} {F u : ℕ → Sphere → ℝ} {b : ℝ}

theorem tested_error (h : Family K F u b) {v : ℕ → Sphere → ℝ} {E : ℝ}
    (hv : ∀ n, Smooth (v n)) (he : ∀ n, energy (v n) ≤ E) :
    Tendsto (fun n => pairing (F n - K) (v n)) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (h.residual.mul_const E).sqrt
  rw [zero_mul, Real.sqrt_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => dist_nonneg) ?_
  intro n
  dsimp only
  rw [Real.dist_eq, sub_zero]
  have hh := pairing_energy_all (show Smooth (F n - K) from (h.smooth n).sub h.target) (hv n)
  rw [coefficient_sub (h.smooth n) h.target] at hh
  exact abs_le_of_sq_le_sq (by
    rw [Real.sq_sqrt (mul_nonneg (h.residual_bound n).nonneg ((energy_nonneg _).trans (he n)))]
    exact hh.trans (mul_le_mul_of_nonneg_left (he n) (h.residual_bound n).nonneg))
    (Real.sqrt_nonneg _)

theorem mode_error (h : Family K F u b) (i : Mode) :
    Tendsto (fun n => pairing (F n - K) (Yhat i * areaRatio (u n))) atTop (𝓝 0) := by
  obtain ⟨E,_,he⟩ := h.ratio_energy
  obtain ⟨A,_,ha⟩ := bound_function (smooth_Yhat i)
  refine h.tested_error (E := 2*A^2*E + 2*(1/b^2)^2*energy (Yhat i))
    (fun n => (smooth_Yhat i).mul (h.ratio_smooth n)) (fun n => ?_)
  refine (product_energy (A := A) (B := 1/b^2) (smooth_Yhat i) (h.ratio_smooth n)
    (fun s => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha s) 2)
    (fun s => pow_le_pow_left₀ (areaRatio_pos _ s).le (h.ratio_bound n s) 2)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (he n) (by positivity)) le_rfl

theorem mode_eq (h : Family K F u b) (n : ℕ) (i : Mode) :
    coefficient (K * areaRatio (u n)) i = coefficient 1 i +
      eigen i * coefficient (u n) i - pairing (F n - K) (Yhat i * areaRatio (u n)) := by
  have hp := h.ratio_smooth n
  have hs : Smooth (F n * areaRatio (u n)) := (h.smooth n).mul hp
  have h₁ : Smooth (1 : Sphere → ℝ) := smooth_const 1
  have he : IsLap (u n) (1 - F n * areaRatio (u n)) := areaRatio_lap (h.realizes n)
  have hl := coefficient_lap (g := 1 - F n * areaRatio (u n)) (h.log_smooth n) (h₁.sub hs) he i
  rw [coefficient_sub h₁ hs, Pi.sub_apply] at hl
  have he' (g : Sphere → ℝ) :
      pairing (Yhat i * areaRatio (u n)) g = coefficient (g * areaRatio (u n)) i := by
    unfold coefficient pairing
    congr 1
    ext
    simp only [Pi.mul_apply]
    ring
  rw [pairing_comm, pairing_sub (show Smooth (Yhat i * areaRatio (u n)) from
    (smooth_Yhat i).mul hp) (h.smooth n) h.target, he', he']
  linarith

theorem mode_limit (h : Family K F u b) {f : Coeff}
    (ht : Tendsto (fun n => coefficient (u n)) atTop (𝓝 f)) (i : Mode) :
    Tendsto (fun n => coefficient (K * areaRatio (u n)) i) atTop
      (𝓝 (coefficient 1 i + eigen i * f i)) := by
  have he := (tendsto_pi_nhds.mp ht i).const_mul (eigen i)
  have hh := (he.const_add (coefficient 1 i)).sub (h.mode_error i)
  rw [sub_zero] at hh
  exact hh.congr fun n => (h.mode_eq n i).symm

theorem h2_limit (h : Family K F u b) {f : Coeff}
    (ht : Tendsto (fun n => coefficient (u n)) atTop (𝓝 f)) :
    ∃ C, H2Bound f C := by
  obtain ⟨E,_,he⟩ := h.log_energy
  refine ⟨3*E + 3*(1/b^2)^2*pairing K K + 3*pairing 1 1, fun s => ?_⟩
  let a := fun n i => coefficient (u n) i + coefficient (K * areaRatio (u n)) i - coefficient 1 i
  have hlim (i : Mode) : Tendsto (fun n => a n i) atTop (𝓝 (weight i * f i)) := by
    rw [show weight i * f i = f i + (coefficient 1 i + eigen i * f i) - coefficient 1 i
      by unfold weight; ring]
    exact ((tendsto_pi_nhds.mp ht i).add (h.mode_limit ht i)).sub_const _
  simp_rw [← mul_pow]
  refine le_of_tendsto (tendsto_finsetSum s fun i _ => (hlim i).pow 2)
    (Eventually.of_forall fun n => ?_)
  have hk : Smooth (K * areaRatio (u n)) := h.target.mul (h.ratio_smooth n)
  have hm := pairing_mul_bound (h.ratio_smooth n) h.target (C := (1/b^2)^2)
    (fun x => pow_le_pow_left₀ (areaRatio_pos _ x).le (h.ratio_bound n x) 2)
  rw [mul_comm (areaRatio (u n)) K] at hm
  have hb (i : Mode) : a n i ^ 2 ≤ 3*(coefficient (u n) i)^2 +
      3*(coefficient (K * areaRatio (u n)) i)^2 + 3*(coefficient 1 i)^2 := by
    unfold a
    linarith [sq_nonneg (coefficient (u n) i - coefficient (K * areaRatio (u n)) i),
      sq_nonneg (coefficient (u n) i + coefficient 1 i),
      sq_nonneg (coefficient (K * areaRatio (u n)) i + coefficient 1 i)]
  refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [(bessel (h.log_smooth n)).l2 s, he n, bessel_l2 hk s,
    bessel_l2 (show Smooth (1 : Sphere → ℝ) from smooth_const 1) s]

end Family
end ProofAtlas.Nirenberg
