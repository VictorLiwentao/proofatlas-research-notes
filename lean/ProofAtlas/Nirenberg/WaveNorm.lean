module

public import ProofAtlas.Nirenberg.WaveCalculus

/-! # Degree bounds for polynomial Laplacians, derivatives, and products -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Interpolation

open Harmonic Surface MeasureTheory

variable {u f g : Sphere → ℝ} {m : ℕ}

theorem eigen_band {i : Mode} (hi : i ∈ modes m) : eigen i ≤ ((m:ℝ)+1)^2 := by
  have hi' : (i.1 : ℝ) ≤ m := by exact_mod_cast mem_modes.mp hi
  unfold eigen
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem lap_band (hf : f ∈ space m) :
    roundNorm (lapSphere f) ≤ ((m:ℝ)+1)^2 * roundNorm f := by
  have h := Sobolev.lap_mem' hf
  apply (sq_le_sq₀ (roundNorm_nonneg _) (mul_nonneg (sq_nonneg _) (roundNorm_nonneg _))).mp
  rw [roundNorm_sq, mul_pow, roundNorm_sq, pairing_fin h (smooth_mem h),
    pairing_fin hf (smooth_mem hf), Finset.mul_sum, lapSphere_coeff (smooth_mem hf)]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [lapCoeffs, ← sq, mul_pow, neg_sq, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold eigen; positivity) (eigen_band hi) 2)
    (sq_nonneg _)

theorem G_sq (u f : Sphere → ℝ) (c : Bool) (p : Plane) :
    G u f c p ^ 2 ≤ G u u c p * G f f c p := by
  unfold G gradPair
  let a := D true (u ∘ chart c) p
  let b := D false (u ∘ chart c) p
  let x := D true (f ∘ chart c) p
  let y := D false (f ∘ chart c) p
  have h := mul_nonneg (sq_nonneg (den p ^ 2 / 4)) (sq_nonneg (a*y-b*x))
  unfold a b x y at h
  linarith

theorem Axis.cross_band (hu : Axis u) (hf : f ∈ space m) :
    roundNorm (crossGrad u f) ≤ ((m:ℝ)+1) * roundNorm f := by
  have hs := smooth_mem hf
  have hg := smooth_crossGrad hu.smooth hs
  have h0 : pairing (crossGrad u f) (crossGrad u f) ≤ -pairing f (lapSphere f) := by
    rw [green hs hs (smooth_lapSphere hs) (isLap hs true), neg_div, neg_neg]
    apply div_le_div_of_nonneg_right _ total_pos.le
    refine integral_mono (surface_integrable (hg.mul hg)) (integrable_gradPair hs hs) (fun p => ?_)
    apply mul_le_mul_of_nonneg_right _ (area_pos _).le
    change crossGrad u f (chart true p) * crossGrad u f (chart true p) ≤ _
    rw [← sq, ← G_eq hu.smooth hs]
    exact (G_sq u f true p).trans (mul_le_of_le_one_left (G_nonneg _ _ _)
      (by rw [hu.grad]; exact sub_le_self _ (sq_nonneg _)))
  apply (sq_le_sq₀ (roundNorm_nonneg _) (mul_nonneg (by positivity) (roundNorm_nonneg _))).mp
  rw [roundNorm_sq, mul_pow, roundNorm_sq]
  apply h0.trans
  rw [pairing_fin hf (smooth_lapSphere hs), lapSphere_coeff hs, pairing_fin hf hs,
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [lapCoeffs]
  linarith [mul_le_mul_of_nonneg_right (eigen_band hi) (sq_nonneg (coefficient f i))]


theorem diagonal_sum (m : ℕ) (s : Sphere) :
    ∑ i ∈ modes m, (Yhat i s)^2 = ((m:ℝ)+1)^2 := by
  rw [diagonal_eq, modes, Finset.sum_sigma]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp
    ring

theorem sup_band (hf : f ∈ space m) (s : Sphere) :
    |f s| ≤ ((m:ℝ)+1)*roundNorm f := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by positivity) (roundNorm_nonneg _))).mp
  have he := congrFun (synth_coefficient hf) s
  simp only [synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  rw [sq_abs, mul_pow, roundNorm_sq, pairing_fin hf (smooth_mem hf), ← he]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (modes m) (coefficient f) (fun i => Yhat i s)
  rw [diagonal_sum,mul_comm] at h
  simpa only [sq] using h

theorem mul_band (hf : f ∈ space m) (hg : Smooth g) :
    roundNorm (f*g) ≤ (((m:ℝ)+1)*roundNorm f) * roundNorm g :=
  roundNorm_mul (smooth_mem hf) hg (mul_nonneg (by positivity) (roundNorm_nonneg _)) (sup_band hf)

theorem abs_pairing_le (hf : Smooth f) (hg : Smooth g) :
    |pairing f g| ≤ roundNorm f * roundNorm g := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (roundNorm_nonneg _) (roundNorm_nonneg _))).mp
  rw [sq_abs,mul_pow,roundNorm_sq,roundNorm_sq]
  exact pairing_cauchy hf hg

end ProofAtlas.Nirenberg.Interpolation
