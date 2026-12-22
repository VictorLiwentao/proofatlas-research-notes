module

public import ProofAtlas.Nirenberg.TwoWaves

/-! # Combining the low harmonic estimates of the two waves -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Surface Filter Topology

variable {K u f w v : Sphere → ℝ} {b c C E : ℝ} {n N M : ℕ}

def defect (u : Sphere → ℝ) (N : ℕ) (v w : Sphere → ℝ) :=
  curvature (v + perturb u N w) - curvature v + (mask u 16*w)*(mask u 16*w)

theorem smooth_defect (hu : Axis u) (N : ℕ) (hv : Smooth v) (hw : Smooth w) :
    Smooth (defect u N v w) := by
  have hs : Smooth (mask u 16*w) := (hu.mask_smooth 16).mul hw
  have hp : Smooth (perturb u N w) := (hs.mul (smooth_mem (hu.wave_mem N))).scale _
  exact ((smooth_curvature (hv.add hp)).sub (smooth_curvature hv)).add (hs.mul hs)

theorem defect_control (hu : Axis u) (hN : 1 ≤ N) (hv : Smooth v) (hw : Smooth w)
    (hC : roundNorm (curvature (mask u 16*w)) ≤ C) (hE : 0 ≤ E)
    (he : ‖low n (defect u N v w - (1/(2*(N:ℝ)^2)) • curvature (mask u 16*w))‖ ≤
      E / (N:ℝ)^3) :
    ‖low n (defect u N v w)‖ ≤ (E+C) / (N:ℝ)^2 := by
  have ha : Smooth (curvature (mask u 16*w)) :=
    smooth_curvature (show Smooth (mask u 16*w) from (hu.mask_smooth 16).mul hw)
  let q := 1/(2*(N:ℝ)^2)
  have hq : Smooth (q • curvature (mask u 16*w)) := ha.scale q
  rw [low_sub (smooth_defect hu N hv hw) hq n] at he
  have hp : ‖low n (q • curvature (mask u 16*w))‖ ≤ C/(N:ℝ)^2 := by
    apply (norm_low_le hq n).trans
    rw [roundNorm_smul, abs_of_pos (show 0 < q by unfold q; positivity)]
    refine (mul_le_mul_of_nonneg_left hC (by unfold q; positivity)).trans ?_
    have hp := (roundNorm_nonneg _).trans hC
    unfold q
    field_simp
    linarith
  rw [add_div]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (he.trans ?_) hp)
  exact div_le_div_of_nonneg_left hE (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast hN : (1:ℝ) ≤ N) (by decide))

theorem Prepared.combined (h : Prepared K c C n f w) (hK : Smooth K) (hf : Smooth f)
    (hE : 0 ≤ E) (hN : 1 ≤ N)
    (hx : ‖low n (defect x N (fun _ => c) w)‖ ≤ E / (N:ℝ)^2)
    (hz : ‖low n (defect z (4*N) (firstWave c N w) w)‖ ≤ E / ((4*N:ℕ):ℝ)^2) :
    ‖low n (curvature (twoWaves c N w) - K + f)‖ ≤ 2*E/(N:ℝ)^2 + C/(n:ℝ)^3 := by
  let g := (fun _ : Sphere => c^2) - maskSum * (w*w) - K + f
  have hw := smooth_mem h.mem
  have hg : Smooth g :=
    (((smooth_const _).sub (smooth_maskSum.mul (hw.mul hw))).sub hK).add hf
  have h₁ := smooth_defect axis_x N (smooth_const c) hw
  have h₂ := smooth_defect axis_z (4*N) (smooth_mem (firstWave_mem c N h.mem)) hw
  have he : curvature (twoWaves c N w) - K + f =
      (defect x N (fun _ => c) w + defect z (4*N) (firstWave c N w) w) + g := by
    unfold defect twoWaves g maskSum
    rw [const_curvature]
    unfold firstWave
    ring
  have hs : Smooth (defect x N (fun _ => c) w + defect z (4*N) (firstWave c N w) w) := h₁.add h₂
  rw [he, low_add hs hg, low_add h₁ h₂]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_low_le hg n).trans h.error))
  have hz' := hz.trans (div_le_div_of_nonneg_left hE (by positivity : 0 < (N:ℝ)^2)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show N ≤ 4*N by omega)) 2))
  rw [two_mul,add_div]
  exact (norm_add_le _ _).trans (add_le_add hx hz')

theorem choose_scales (C E : ℝ) (hc : 0 < C) (he : 0 ≤ E) :
    ∃ M : ℕ, 400 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      2*E / ((M*n:ℕ):ℝ)^2 + C/(n:ℝ)^3 ≤ (1/(n:ℝ)^2)/4 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (400 + 16*E)
  have h₁ : (400:ℝ) ≤ M := by linarith
  have h₂ : 400 ≤ M := by exact_mod_cast h₁
  have h₃ : 16*E ≤ (M:ℝ)^2 := by nlinarith
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨M,h₂,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (8*C))] with n hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hM' : 0 < (M:ℝ) := by linarith
  have h₄ : 2*E / ((M*n:ℕ):ℝ)^2 ≤ (1/(n:ℝ)^2)/8 := by
    rw [Nat.cast_mul]
    field_simp
    linarith
  have h₅ : C/(n:ℝ)^3 ≤ (1/(n:ℝ)^2)/8 := by
    field_simp
    linarith
  linarith

end ProofAtlas.Nirenberg.Interpolation
