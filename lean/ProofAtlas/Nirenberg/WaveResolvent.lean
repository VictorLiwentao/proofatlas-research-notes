module

public import ProofAtlas.Nirenberg.WaveNorm
public import ProofAtlas.Nirenberg.WaveTransfer

/-! # A low-mode estimate by a finite spherical resolvent -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Interpolation

open Harmonic Surface

variable {u f : Sphere → ℝ} {m r N : ℕ}

theorem Axis.mask_bound (hu : Axis u) (r : ℕ) (s : Sphere) : |mask u r s| ≤ 1 := by
  simp only [mask,Pi.pow_apply,Pi.sub_apply,Pi.one_apply,← sq,abs_pow]
  have h : u s ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu.abs_le s) 2
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact pow_le_one₀ (sub_nonneg.mpr h) (sub_le_self _ (sq_nonneg _))

theorem Axis.factor_bound (hu : Axis u) (hr : r ≤ 16) (s : Sphere) :
    |lapFactor u r s| ≤ 1200 := by
  have hr' : (r:ℝ) ≤ 16 := by exact_mod_cast hr
  have hb : |1-u s*u s| ≤ 1 := by simpa [mask] using hu.mask_bound 1 s
  have ha : |u s * u s| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (hu.abs_le s) (hu.abs_le s) (abs_nonneg _) zero_le_one
  simp only [lapFactor, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.one_apply, smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (4 * _), abs_of_nonpos (by nlinarith : -2*((r:ℝ)+1) ≤ 0),
    abs_of_nonneg (by positivity : 0 ≤ 4*((r:ℝ)+1)^2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left hb (by nlinarith : 0 ≤ -(-2*((r:ℝ)+1))))
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4*((r:ℝ)+1)^2))).trans
  nlinarith

theorem Axis.drop_bound (hu : Axis u) (hr : r ≤ 16) (hf : f ∈ space m) :
    roundNorm (dropAxis u r f) ≤ 37*((m:ℝ)+1) * roundNorm f := by
  have hs := smooth_mem hf
  have h₁ := smooth_crossGrad hu.smooth hs
  have h₂ : Smooth (u*u) := hu.smooth.mul hu.smooth
  have h₃ : Smooth (u*u*f) := h₂.mul hs
  let d := 2*(r:ℝ)+3
  have hd : Smooth (d • (u*u*f)) := h₃.scale _
  have h₄ : Smooth (f - d • (u*u*f)) := hs.sub hd
  have h₅ : Smooth (u * crossGrad u f) := hu.smooth.mul h₁
  apply (roundNorm_add h₅ h₄).trans
  have h₆ : ∀ s, |(u*u) s| ≤ 1 := by
    intro s
    simp only [Pi.mul_apply, abs_mul]
    simpa using mul_le_mul (hu.abs_le s) (hu.abs_le s) (abs_nonneg _) zero_le_one
  apply (add_le_add (roundNorm_mul hu.smooth h₁ zero_le_one hu.abs_le)
    (roundNorm_sub hs hd)).trans
  have hpos : 0 ≤ d := by unfold d; positivity
  rw [roundNorm_smul, abs_of_nonneg hpos, one_mul]
  have hb := mul_le_mul_of_nonneg_left (roundNorm_mul h₂ hs zero_le_one h₆) hpos
  have hc : d ≤ 35 := by unfold d; linarith [show (r:ℝ) ≤ 16 by exact_mod_cast hr]
  have hn := roundNorm_nonneg f
  linarith [hu.cross_band hf,mul_le_mul_of_nonneg_right hc hn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hn]

theorem Axis.transfer_bound (hu : Axis u) (hr : r ≤ 16) (hf : f ∈ space m) :
    roundNorm (transfer u r f) ≤ 5000*((m:ℝ)+1) * roundNorm f := by
  let d := 1 + 4*((r:ℝ)+1)
  have hs := smooth_mem hf
  have h₁ := smooth_mem (hu.factor_mem r)
  have h₂ : Smooth (lapFactor u r * f) := h₁.mul hs
  have h₃ : Smooth (d • dropAxis u r f) := (smooth_mem (hu.drop_mem _ hf)).scale _
  apply (roundNorm_add h₂ h₃).trans
  rw [roundNorm_smul,abs_of_nonneg (by unfold d; positivity : 0 ≤ d)]
  have hc : d ≤ 69 := by unfold d; linarith [show (r:ℝ) ≤ 16 by exact_mod_cast hr]
  have hn := roundNorm_nonneg f
  apply (add_le_add (roundNorm_mul h₁ hs (by norm_num) (hu.factor_bound hr))
    (mul_le_mul hc (hu.drop_bound hr hf) (roundNorm_nonneg _) (by norm_num))).trans
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hn]


theorem resolvent (hf : f ∈ space m) (hN : 2*(m+1) ≤ N) :
    ∃ g ∈ space m, lapSphere g + ((N:ℝ)^2) • g = f ∧
      roundNorm g ≤ 2 / (N:ℝ)^2 * roundNorm f := by
  let a := fun i => coefficient f i / ((N:ℝ)^2-eigen i)
  let g := synth m a
  have hs := smooth_mem hf
  have hg : g ∈ space m := synth_mem _ _
  have hd : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h₁ : 2*((m:ℝ)+1) ≤ N := by exact_mod_cast hN
  have ht (i : Mode) (hi : i ∈ modes m) : (N:ℝ)^2/2 ≤ (N:ℝ)^2-eigen i := by
    nlinarith [eigen_band hi, pow_le_pow_left₀ (by positivity) h₁ 2]
  have hp (i : Mode) (hi : i ∈ modes m) : 0 < (N:ℝ)^2-eigen i :=
    lt_of_lt_of_le (by positivity) (ht i hi)
  refine ⟨g,hg,?_,?_⟩
  · have he : lapSphere g = synth m (lapCoeffs a) := (isLap (smooth_mem hg)).unique (lap_synth _ _)
    rw [he]
    apply Eq.trans _ (synth_coefficient hf)
    unfold g synth
    rw [Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_smul,← add_smul]
    congr 1
    rw [lapCoeffs, ← add_mul, add_comm, ← sub_eq_add_neg]
    exact mul_div_cancel₀ _ (hp i hi).ne'
  · apply (sq_le_sq₀ (roundNorm_nonneg _) (mul_nonneg (by positivity) (roundNorm_nonneg _))).mp
    rw [roundNorm_sq, mul_pow, roundNorm_sq, pairing_fin hg (smooth_mem hg), pairing_fin hf hs,
      Finset.mul_sum]
    unfold g
    rw [coefficient_synth]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [proj,ite_eq_left hi,← sq,← sq]
    unfold a
    rw [div_pow,div_eq_inv_mul,← inv_pow]
    have h' : ((N:ℝ)^2 - eigen i)⁻¹ ≤ 2/(N:ℝ)^2 := by
      rw [inv_le_iff_one_le_mul₀ (hp i hi), div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith [ht i hi]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr (hp i hi).le) h' 2) (sq_nonneg _)

theorem Axis.wave_low (h : Axis u) (hr : r ≤ 16) (hf : f ∈ space m)
    (hN : 2*(m + 2*r + 1) ≤ N) :
    |pairing (mask u r * wave u N) f| ≤ (5000 / (N:ℝ))^r * roundNorm f := by
  induction r generalizing m f with
  | zero =>
    have hw := smooth_mem (h.wave_mem N)
    have hn : roundNorm (wave u N) ≤ 1 := by
      apply (sq_le_sq₀ (roundNorm_nonneg _) zero_le_one).mp
      have h1 : pairing (fun _ => 1) (fun _ => 1) = 1 := by simp [pairing,average_one]
      rw [roundNorm_sq,one_pow, ← h1]
      apply Sobolev.pairing_le hw hw (smooth_const _) (smooth_const _)
      intro s
      have hb := pow_le_pow_left₀ (abs_nonneg _) (h.wave_bound N s) 2
      rw [sq_abs] at hb
      rw [← sq,← sq]
      exact hb
    rw [mask,pow_zero,one_mul,pow_zero]
    exact (abs_pairing_le hw (smooth_mem hf)).trans
      (mul_le_mul_of_nonneg_right hn (roundNorm_nonneg _))
  | succ r ih =>
    obtain ⟨g,hg,e,hb⟩ := resolvent hf (show 2*(m+1) ≤ N by omega)
    rw [← e, h.transfer_identity N r hg, e, pow_succ, mul_assoc]
    apply (ih (by omega) (h.transfer_mem r hg) (by omega)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₁ : 2*((m:ℝ)+1) ≤ N := by exact_mod_cast (show 2*(m+1) ≤ N by omega)
    have h₂ : (0:ℝ) < N := by linarith
    apply (h.transfer_bound (by omega) hg).trans
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 5000*((m:ℝ)+1))).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (roundNorm_nonneg _)
    field_simp
    linarith

end ProofAtlas.Nirenberg.Interpolation
