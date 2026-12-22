module

public import ProofAtlas.Nirenberg.Oscillation
public import ProofAtlas.Nirenberg.Orders

/-!
# A fourth moment for the gradient

Write f = u − average u. Applying the product estimate to f² and
differentiating the square gives an explicit bound for the squared
L² norm of |∇u|², with no regularity hypothesis on the target
beyond the one in the manuscript.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic

open Surface Sobolev

variable {u : Sphere → ℝ} {D : ℝ}

theorem lap_pair_bound (hu : Smooth u) (h : H2Bound (coefficient u) D) :
    pairing (lapSphere u) (lapSphere u) ≤ D := by
  rw [parseval (smooth_lapSphere hu)]
  refine (bessel_l2 (smooth_lapSphere hu)).summable.tsum_le_of_sum_le fun s => ?_
  refine le_trans (Finset.sum_le_sum ?_) (h s)
  intro i _
  rw [lapSphere_coeff hu, lapCoeffs, mul_pow, neg_sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have := weight_ge_one i
  unfold weight at *
  nlinarith

theorem h2_square (hu : Smooth u) (h : H2Bound (coefficient u) D) :
    H2Bound (coefficient (u*u)) (43264*D*D) := by
  have h' : OrderBound 2 u D := h
  have ha := (truncation_approximates hu).mul (truncation_approximates hu)
  refine OrderBound.limit (u := fun n => truncation u n * truncation u n) ?_ ha.coeff
  intro n
  have hm : truncation u n ∈ space n := synth_mem _ _
  apply OrderBound.of_mem (mul_mem hm hm)
  exact (strong_strong hm hm).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (h'.trunc n) (by norm_num)) (h'.trunc n)
      (normSq_nonneg _ _ _) (mul_nonneg (by norm_num) h.nonneg))

/-- The chart-independent squared length of the round gradient. -/
def gradLengthSq (u : Sphere → ℝ) :=
  let f := centered u
  (1/2:ℝ) • lapSphere (f*f) + (-1:ℝ) • (f * lapSphere u)

theorem smooth_gradLengthSq (hu : Smooth u) : Smooth (gradLengthSq u) := by
  have hc := centered_smooth hu
  exact ((smooth_lapSphere (hc.mul hc)).scale _).add ((hc.mul (smooth_lapSphere hu)).scale _)

theorem gradLengthSq_eq (hu : Smooth u) (c : Bool) (p : Plane) :
    gradLengthSq u (chart c p) = G u u c p := by
  have hc := centered_smooth hu
  have hf : G (centered u) (centered u) c p = G u u c p := by
    have he : centered u = fun s => u s + -average u := by
      ext; simp [centered,sub_eq_add_neg]
    rw [he, G_add _ hu (smooth_const _), G_const, add_zero, G_comm, G_add _ hu (smooth_const _),
      G_const, add_zero]
  have hL := isLap (hc.mul hc) c p
  rw [L_mul hc hc, isLap hc, centered_lap hu, hf] at hL
  simp only [gradLengthSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  linear_combination -hL / 2

private theorem pairing_scaled (f : Sphere → ℝ) (a : ℝ) :
    pairing (a • f) (a • f) = a^2 * pairing f f := by
  rw [pairing_smul, pairing_comm, pairing_smul, sq, mul_assoc]

theorem gradient_fourth (hu : Smooth u) (h : pairing (lapSphere u) (lapSphere u) ≤ D^2) :
    pairing (gradLengthSq u) (gradLengthSq u) ≤ 350000 * D^4 := by
  let f := centered u
  have hf := centered_smooth hu
  have hs : Smooth (f*f) := hf.mul hf
  have hl := lap_pair_bound hs (h2_square hf (centered_h2 hu h))
  have hm := (pairing_mul_bound hf (smooth_lapSphere hu) (C := D^2)
    (fun s => (centered_sq_le hu s).trans h)).trans
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have h₁ : Smooth ((1/2:ℝ) • lapSphere (f*f)) := (smooth_lapSphere hs).scale _
  have h₂ : Smooth ((-1:ℝ) • (f * lapSphere u)) := (hf.mul (smooth_lapSphere hu)).scale _
  refine (pairing_add_bound h₁ h₂).trans ?_
  rw [pairing_scaled, pairing_scaled]
  unfold f at *
  linarith [pow_nonneg (sq_nonneg D) 2]

end ProofAtlas.Nirenberg.Harmonic
