module

public import ProofAtlas.Nirenberg.Low
public import ProofAtlas.Nirenberg.Orders

/-!
# Uniform estimates for the correcting amplitudes in §6

A perturbation h in the radius L⁻² ball has bounded H² norm and
supremum at most 2/L. The degree-L projections of fixed smooth factors
are bounded in H² with L² tails of order L⁻³. Thus polynomial amplitudes
can be used in place of fixed smooth factors in the construction.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Harmonic.Sobolev Surface

variable {f g : Sphere → ℝ} {n : ℕ} {C : ℝ}

theorem mode_count (n : ℕ) : (∑ _i ∈ modes n, (1:ℝ)) = ((n:ℝ)+1)^2 := by
  rw [← Spectral.Series.sum_modes]
  rw [Finset.sum_const, Finset.card_univ, Spectral.Coherent.card_mode, nsmul_eq_mul]
  push_cast
  ring

theorem point_band (hf : f ∈ space n) (s : Sphere) : |f s| ≤ ((n:ℝ)+1) * roundNorm f := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (modes n) (coefficient f) (fun i => Yhat i s)
  have he : (∑ i ∈ modes n, coefficient f i * Yhat i s) = f s := by
    simpa only [synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      congrFun (synth_coefficient hf) s
  rw [he, diagonal_eq, mode_count, ← norm_low_sq, norm_low_eq hf] at h
  have hp := roundNorm_nonneg f
  exact abs_le_of_sq_le_sq (by rw [mul_pow, mul_comm]; exact h) (by positivity)

theorem point_small (hn : 1 ≤ n) (hf : f ∈ space n) (hr : roundNorm f ≤ 1/(n:ℝ)^2)
    (s : Sphere) : |f s| ≤ 2/(n:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (point_band hf s).trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_)
  field_simp
  linarith

theorem order_small (hn : 1 ≤ n) (hf : f ∈ space n) (hr : roundNorm f ≤ 1/(n:ℝ)^2) :
    normSq 2 n f ≤ 9 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw (i : Mode) (hi : i ∈ modes n) : weight i ≤ 3*(n:ℝ)^2 := by
    have hl : (i.1:ℝ) ≤ n := by exact_mod_cast mem_modes.mp hi
    have h' := mul_le_mul hl (add_le_add_left hl 1) (by positivity) (by positivity)
    unfold weight eigen
    nlinarith
  calc
    normSq 2 n f ≤ (3*(n:ℝ)^2)^2 * (∑ i ∈ modes n, coefficient f i ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos i).le (hw i hi) 2) (sq_nonneg _)
    _ = (3*(n:ℝ)^2 * roundNorm f)^2 := by rw [← norm_low_sq, norm_low_eq hf, ← mul_pow]
    _ ≤ (3*(n:ℝ)^2 * (1/(n:ℝ)^2))^2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) (roundNorm_nonneg _))
        (mul_le_mul_of_nonneg_left hr (by positivity)) 2
    _ = 9 := by field_simp; norm_num

theorem projection_error (hf : Smooth f) (hh : OrderBound 3 f C) (hn : 1 ≤ n) :
    roundNorm (truncation f n - f) ≤ Real.sqrt C / (n:ℝ)^3 := by
  have hs : Smooth (truncation f n - f) := (smooth_synth _ _).sub hf
  have hc := hh.nonneg
  apply (sq_le_sq₀ (roundNorm_nonneg _) (by positivity)).mp
  rw [roundNorm_sq, div_pow, Real.sq_sqrt hc, parseval hs, truncation, coefficient_sub (smooth_synth _ _) hf,
    coefficient_synth]
  have ht := (bessel_l2 hs).summable
  rw [truncation, coefficient_sub (smooth_synth _ _) hf, coefficient_synth] at ht
  apply ht.tsum_le_of_sum_le
  intro s
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (hh s)
  intro i _
  rw [Pi.sub_apply, proj]
  split
  · simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
    exact mul_nonneg (pow_nonneg (weight_pos _).le _) (sq_nonneg _)
  next hi =>
    have hw : (n:ℝ)^2 ≤ weight i := by
      refine le_trans ?_ (tailWeight_le hi)
      unfold tailWeight
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [zero_sub, neg_sq, mul_comm, ← pow_mul, show 3*2 = 2*3 by norm_num, pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hw 3) (sq_nonneg _)

theorem roundNorm_h2 (hf : f ∈ space n) : roundNorm f ≤ Real.sqrt (normSq 2 n f) := by
  apply (Real.le_sqrt (roundNorm_nonneg _) (normSq_nonneg _ _ _)).mpr
  rw [roundNorm_sq, ← normSq_zero hf]
  exact (normSq_le_succ hf 0).trans (normSq_le_succ hf 1)

theorem roundNorm_lap_h2 (hf : f ∈ space n) :
    roundNorm (lapSphere f) ≤ Real.sqrt (normSq 2 n f) := by
  apply (Real.le_sqrt (roundNorm_nonneg _) (normSq_nonneg _ _ _)).mpr
  rw [roundNorm_sq, ← normSq_zero (lap_mem' hf)]
  exact lap_bound hf

theorem point_h2 (hf : f ∈ space n) (hc : normSq 2 n f ≤ C) (s : Sphere) :
    |f s| ≤ Real.sqrt (256*C) := by
  have h := (normSq_nonneg _ _ _).trans hc
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact (linfty hf s).trans (by linarith)

theorem curvature_h2 (hf : f ∈ space n) (hc : normSq 2 n f ≤ C) :
    roundNorm (curvature f) ≤ 2 * Real.sqrt (43264*C*C) + 2 * Real.sqrt (256*C) * Real.sqrt C := by
  have hs := mul_mem hf hf
  have hh : normSq 2 (n+n) (f*f) ≤ 43264*C*C := by
    refine (strong_strong hf hf).trans ?_
    have hp := normSq_nonneg 2 n f
    have hp' := hp.trans hc
    gcongr
  have ha := (roundNorm_h2 hs).trans (Real.sqrt_le_sqrt hh)
  have hb := (roundNorm_lap_h2 hs).trans (Real.sqrt_le_sqrt hh)
  have h₁ := mul_mem hf (lap_mem' hf)
  have h₂ : Smooth ((2:ℝ) • (f*lapSphere f)) := (smooth_mem h₁).scale 2
  have h₃ : Smooth ((1/2:ℝ) • lapSphere (f*f)) := (smooth_lapSphere (smooth_mem hs)).scale _
  have hm := (roundNorm_mul (smooth_mem hf) (smooth_mem (lap_mem' hf)) (Real.sqrt_nonneg _)
    (point_h2 hf hc)).trans (mul_le_mul_of_nonneg_left
    ((roundNorm_lap_h2 hf).trans (Real.sqrt_le_sqrt hc)) (Real.sqrt_nonneg _))
  refine (roundNorm_sub (F := f*f + (2:ℝ) • (f*lapSphere f))
    ((smooth_mem hs).add h₂) h₃).trans ?_
  have ht := roundNorm_add (smooth_mem hs) h₂
  rw [roundNorm_smul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at ht
  rw [roundNorm_smul, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
  linarith [Real.sqrt_nonneg (43264*C*C)]

end ProofAtlas.Nirenberg.Interpolation
