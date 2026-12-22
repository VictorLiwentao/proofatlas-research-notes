module

public import ProofAtlas.Nirenberg.Approximation

/-!
# A logarithmic energy estimate for Proposition 2.2

Test the equation against u and use Poincaré on u minus its average.
The estimate of the average uses the tested lower bound ∫ K exp(2u) ≥ 1/2.
This avoids choosing a superlevel set of exp(2u).
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg
open Surface Harmonic MeasureTheory

namespace Surface

def dirichlet (u : Sphere → ℝ) := (∫ q, G u u true q * area q)/total

theorem dirichlet_nonneg (u : Sphere → ℝ) : 0 ≤ dirichlet u :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (G_nonneg _ _ _) (area_pos _).le) total_pos.le

theorem energy_dirichlet (u : Sphere → ℝ) : energy u = pairing u u + dirichlet u := rfl

theorem pairing_const (u : Sphere → ℝ) (r : ℝ) :
    pairing (fun _ => r) u = r * average u := average_scale _ _

theorem average_const (r : ℝ) : average (fun _ => r) = r := by
  simpa [average_one] using average_scale r (fun _ => 1)

variable {K F u : Sphere → ℝ} {b P : ℝ}

theorem areaRatio_le (hb : 0 < b) (hf : ∀ s, b ≤ reciprocal u s) (s : Sphere) :
    areaRatio u s ≤ 1 / b^2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (hf s) 2) (areaRatio_pos u s).le).trans
    (areaRatio_eq u s).le

theorem uarea_abs_le (hp : ∀ s, areaRatio u s ≤ P) (s : Sphere) :
    |u s * areaRatio u s| ≤ 1 + P^2 := by
  have h₁ : 2 * u s + 1 ≤ areaRatio u s := Real.add_one_le_exp _
  have h₂ := Real.add_one_le_exp (-(2 * u s))
  rw [Real.exp_neg, ← areaRatio] at h₂
  have h := areaRatio_pos u s
  have hh := mul_le_mul_of_nonneg_right h₂ h.le
  rw [inv_mul_cancel₀ h.ne'] at hh
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith [sq_nonneg P]
  · nlinarith [mul_le_mul_of_nonneg_right h₁ h.le, pow_le_pow_left₀ h.le (hp s) 2]

theorem G_uarea (hu : Smooth u) (c : Bool) (q : Plane) :
    G (u * areaRatio u) (u * areaRatio u) c q =
      (areaRatio u (chart c q) + 2 * (u (chart c q) * areaRatio u (chart c q)))^2 *
      G u u c q := by
  have ht (f : Sphere → ℝ) : G f (u * areaRatio u) c q =
      (areaRatio u (chart c q) + 2 * (u (chart c q) * areaRatio u (chart c q))) *
      G f u c q := by
    change G f (fun s => u s * areaRatio u s) c q = _
    rw [G_mul f hu (smooth_areaRatio hu)]
    simp only [G, gradPair, D_areaRatio hu]
    ring
  rw [ht, G_comm _ u, ht]
  ring

theorem pairing_upper (hu : Smooth u) (hp : ∀ s, |u s| ≤ P) :
    pairing u u ≤ P^2 := by
  have h := pairing_mul_bound hu (smooth_const 1) (C := P^2)
    (fun s => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp s) 2)
  simpa [pairing, average_one] using h

theorem pairing_uarea (hu : Smooth u) (hp : ∀ s, areaRatio u s ≤ P) :
    pairing (u * areaRatio u) (u * areaRatio u) ≤ (1 + P^2)^2 :=
  pairing_upper (hu.mul (smooth_areaRatio hu)) (uarea_abs_le hp)

theorem energy_uarea (hu : Smooth u) (hp : ∀ s, areaRatio u s ≤ P) :
    energy (u * areaRatio u) ≤ (1+P^2)^2 + (P+2*(1+P^2))^2 * dirichlet u := by
  rw [energy_dirichlet]
  refine add_le_add (pairing_uarea hu hp) ?_
  have hs : Smooth (u * areaRatio u) := hu.mul (smooth_areaRatio hu)
  unfold dirichlet
  rw [← mul_div_assoc, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ total_pos.le
  refine integral_mono (integrable_gradPair hs hs) ((integrable_gradPair hu hu).const_mul _) ?_
  intro q
  let s := chart true q
  have he : |areaRatio u s + 2 * (u s * areaRatio u s)| ≤ P + 2 * (1+P^2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (areaRatio_pos u s), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact add_le_add (hp s) (mul_le_mul_of_nonneg_left (uarea_abs_le hp s) (by norm_num))
  have h := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h
  dsimp only
  rw [G_uarea hu, mul_assoc]
  exact mul_le_mul_of_nonneg_right h (mul_nonneg (G_nonneg _ _ _) (area_pos q).le)

theorem log_test (hF : Smooth F) (h : Realizes F u) :
    pairing F (u * areaRatio u) = dirichlet u + average u := by
  have hFp : Smooth (F * areaRatio u) := hF.mul (smooth_areaRatio h.1)
  have hl : Smooth (1 - F * areaRatio u) := (smooth_const 1).sub hFp
  have hg := green h.1 h.1 hl (areaRatio_lap h true)
  rw [pairing_sub h.1 (show Smooth 1 from smooth_const 1) hFp] at hg
  have e : pairing u 1 = average u := by simp [pairing]
  have e' : pairing u (F * areaRatio u) = pairing F (u * areaRatio u) := by
    unfold pairing
    congr 1
    ext
    simp only [Pi.mul_apply]
    ring
  rw [e,e', neg_div] at hg
  unfold dirichlet
  linarith

theorem variance (hu : Smooth u) :
    pairing ((fun _ => average u) - u) ((fun _ => average u) - u) ≤ dirichlet u / 2 := by
  rw [pairing_difference (smooth_const _) hu, pairing_comm u _, pairing_const,
    pairing_const, average_const]
  have h := poincare_sphere hu
  rw [energy_dirichlet] at h
  linarith

theorem mean_sq_le (hu : Smooth u) (hK : Smooth K) (hp : ∀ s, areaRatio u s ≤ P)
    (hm : 1/2 ≤ pairing K (areaRatio u)) :
    average u ^ 2 ≤ 4 * pairing K K * (2*(1+P^2)^2 + P^2 * dirichlet u) := by
  let p := areaRatio u
  let v := (fun _ => average u) - u
  have hv : Smooth v := (smooth_const _).sub hu
  have hs : Smooth p := smooth_areaRatio hu
  have h₁ := pairing_add_bound (f := u*p) (g := p*v) (hu.mul hs) (hs.mul hv)
  have h₂ := pairing_mul_bound hs hv (C := P^2)
    (fun s => pow_le_pow_left₀ (areaRatio_pos u s).le (hp s) 2)
  have h₃ : pairing v v ≤ dirichlet u / 2 := variance hu
  have h₄ : pairing (u*p) (u*p) ≤ (1+P^2)^2 := pairing_uarea hu hp
  have e : u*p + p*v = average u • p := by
    ext s
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, v, Pi.sub_apply]
    ring
  rw [e] at h₁
  have hm' : pairing (average u • p) (average u • p) ≤ 2*(1+P^2)^2 + P^2 * dirichlet u := by
    linarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg P)]
  have hc := pairing_cauchy hK (show Smooth (average u • p) from hs.scale _)
  rw [pairing_smul, mul_pow] at hc
  have hpm : 1 / 2 ≤ pairing K p := hm
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hpm 2)
    (sq_nonneg (average u)), mul_le_mul_of_nonneg_left hm' (pairing_nonneg K)]

/-- Uniform energy estimate with constants depending only on a pointwise
bound on exp(2u), a bound on the curvature dual norm and the L² norm of K. -/
theorem log_energy_bound (P J : ℝ) (hJ : 0 ≤ J) (hK : Smooth K) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ F u : Sphere → ℝ, Smooth F → Realizes F u →
      dualSq (coefficient F) ≤ J → (∀ s, areaRatio u s ≤ P) →
      1/2 ≤ pairing K (areaRatio u) → energy u ≤ E := by
  let A := 1+P^2
  let B := P+2*A
  let C := 2*J*A^2 + 16*pairing K K*A^2
  let D := 2*J*B^2 + 8*pairing K K*P^2
  let L := 1+C+D
  have hK0 := pairing_nonneg K
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨3/2 * L + 4 * pairing K K * (2*A^2 + P^2 * L), by positivity,
    fun F u hF hu hJF hp hm => ?_⟩
  have hs : Smooth (u * areaRatio u) := hu.1.mul (smooth_areaRatio hu.1)
  have ht := (pairing_energy_all hF hs).trans
    (mul_le_mul hJF (energy_uarea hu.1 hp) (energy_nonneg _) hJ)
  rw [log_test hF hu] at ht
  have hm' := mean_sq_le hu.1 hK hp hm
  have hd : dirichlet u ^ 2 ≤ C + D * dirichlet u := by
    unfold C D B A
    linarith [sq_nonneg (dirichlet u + 2 * average u)]
  have hl : dirichlet u ≤ L := by
    by_contra! hh
    unfold L at hh
    have he : 1 < dirichlet u := by linarith
    nlinarith [mul_lt_mul_of_pos_right hh (zero_lt_one.trans he)]
  have h := poincare_sphere hu.1
  rw [energy_dirichlet] at h ⊢
  have hm'' := hm'.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (sq_nonneg _))) (by positivity))
  unfold A
  linarith

end Surface
end ProofAtlas.Nirenberg
