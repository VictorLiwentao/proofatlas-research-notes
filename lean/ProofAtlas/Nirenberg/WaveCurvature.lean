module

public import ProofAtlas.Nirenberg.WaveResolvent
public import ProofAtlas.Nirenberg.TwoWaves

/-! # Curvature of a masked axial perturbation -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Interpolation

open Harmonic Surface Polynomial Polynomial.Chebyshev

variable {u f g : Sphere → ℝ}

theorem curvature_mul_val (hf : Smooth f) (hg : Smooth g) (s : Sphere) :
    curvature (f*g) s = f s ^ 2 * curvature g s + g s ^ 2 * curvature f s - f s^2 * g s^2 := by
  obtain ⟨c,p,rfl⟩ := chart_covers s
  have hq (v : Sphere → ℝ) (hv : Smooth v) :
      curvature v (chart c p) = v (chart c p)^2 + v (chart c p) * L v c p - G v v c p := by
    rw [← curvature_chart hv]
    simp [Q,L,G,gradPair,gradSq,sq]
  have hs : Smooth (f*g) := hf.mul hg
  have h₁ : L (f*g) c p = _ := L_mul hf hg c p
  have h₂ (a : Sphere → ℝ) : G a (f*g) c p = _ := G_mul a hf hg c p
  rw [hq _ hs, hq _ hg,hq _ hf,h₁,h₂,G_comm (f*g) f,G_comm (f*g) g,h₂,h₂, G_comm g f]
  simp only [Pi.mul_apply]
  ring

theorem curvature_scale_val (hf : Smooth f) (t : ℝ) (s : Sphere) :
    curvature (t • f) s = t^2 * curvature f s := by
  change curvature ((fun _ => t)*f) s = _
  rw [curvature_mul_val (smooth_const _) hf, const_curvature]
  ring

theorem Axis.curvature_mask_val (h : Axis u) (r : ℕ) (s : Sphere) :
    curvature (mask u r) s = (1 - 2*(r:ℝ)) * (mask u r s)^2 := by
  induction r with
  | zero =>
    have e : mask u 0 = fun _ => 1 := by ext; simp [mask]
    rw [e,const_curvature]
    norm_num
  | succ r ih =>
    have hg : Smooth (1-u*u) := (smooth_const 1).sub (h.smooth.mul h.smooth)
    have he : curvature (1-u*u) s = -((1-u*u) s)^2 := by
      obtain ⟨c,p,rfl⟩ := chart_covers s
      rw [← curvature_chart hg]
      have e : Q ((1-u*u) ∘ chart c) p = ((1-u*u) (chart c p))^2 +
          (1-u*u) (chart c p) * L (1-u*u) c p - G (1-u*u) (1-u*u) c p := by
        simp [Q,L,G,gradPair,gradSq,sq]
      rw [e,h.mask_lap_zero,h.mask_zero_grad,G_comm _ u,h.mask_zero_grad,h.grad]
      simp only [Pi.sub_apply,Pi.mul_apply,Pi.one_apply]
      ring
    rw [mask_succ,curvature_mul_val (h.mask_smooth r) hg,he,ih,Nat.cast_succ,Pi.mul_apply]
    ring

theorem wave_double (u : Sphere → ℝ) (N : ℕ) (s : Sphere) :
    wave u (2*N) s = 2 * (wave u N s)^2 - 1 := by
  have e := congrArg (Polynomial.eval (u s)) (T_mul_T ℝ (N:ℤ) N)
  simp only [sub_self,T_zero, eval_add,eval_one,eval_mul,eval_ofNat] at e
  simp only [wave,peval,two_mul,Nat.cast_add]
  linarith

theorem waveD_double (u : Sphere → ℝ) (N : ℕ) (s : Sphere) :
    waveD u (2*N) s = 4 * wave u N s * waveD u N s := by
  have e := congrArg (Polynomial.eval (u s)) (congrArg Polynomial.derivative (T_mul_T ℝ (N:ℤ) N))
  simp only [sub_self,T_zero,map_add,derivative_mul,derivative_one,derivative_ofNat,
    eval_add,eval_zero,eval_mul,eval_ofNat] at e
  simp only [waveD,wave,peval,two_mul,Nat.cast_add]
  linarith

theorem Axis.curvature_wave_val (h : Axis u) (N : ℕ) (s : Sphere) :
    curvature (wave u N) s = (wave u N s)^2 - (N:ℝ)^2 - u s * waveD u (2*N) s / 4 := by
  obtain ⟨c,p,rfl⟩ := chart_covers s
  have hw := smooth_mem (h.wave_mem N)
  have e : wave u N * wave u N = fun s => (1/2) * (wave u (2*N) s + 1) := by
    ext s
    rw [Pi.mul_apply,wave_double]
    ring
  have hs := smooth_mem (h.wave_mem (2*N))
  have hd : L (wave u N * wave u N) c p = (1/2) * L (wave u (2*N)) c p := by
    rw [e,L_scale _ (hs.add (smooth_const _)), L_add hs (smooth_const _),L_const,add_zero]
  rw [← curvature_chart hw, Q_lap hw]
  change _ + _ - L (wave u N * wave u N) c p / 2 = _
  rw [hd,h.wave_lap,h.wave_lap,wave_double,waveD_double,Nat.cast_mul,Nat.cast_ofNat]
  ring


def ripple (u a : Sphere → ℝ) (N : ℕ) : Sphere → ℝ :=
  curvature (perturb u N a) + (mask u 16*a)*(mask u 16*a) -
    (1/(2*(N:ℝ)^2)) • curvature (mask u 16*a)

def ampMain (u a : Sphere → ℝ) := mask u 16 * (curvature a - (32:ℝ) • (a*a))

def ampAux (u a : Sphere → ℝ) := mask u 15 * (a*a)

theorem Axis.masked_curvature (h : Axis u) (hf : Smooth f) :
    curvature (mask u 16*f) = mask u 16 * ampMain u f := by
  ext s
  rw [curvature_mul_val (h.mask_smooth _) hf, h.curvature_mask_val]
  simp only [ampMain, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

theorem Axis.ripple_eq (h : Axis u) (hf : Smooth f) {N : ℕ} (hn : 0 < N) :
    ripple u f N =
      (1/(2*(N:ℝ)^2)) • ((mask u 16 * wave u (2*N)) * ampMain u f) -
      (1/(4*(N:ℝ)^2)) • ((u * mask u 17 * waveD u (2*N)) * ampAux u f) := by
  ext s
  have h₁ : Smooth (mask u 16 * f) := (h.mask_smooth _).mul hf
  have h₂ := smooth_mem (h.wave_mem N)
  have hm : mask u 17 s * mask u 15 s = mask u 16 s ^ 2 := by
    simp only [mask, Pi.pow_apply, ← pow_add, ← pow_mul]
  simp only [ripple, perturb, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [curvature_scale_val (show Smooth (mask u 16 * f * wave u N) from h₁.mul h₂),
    curvature_mul_val h₁ h₂, h.curvature_wave_val, h.masked_curvature hf]
  simp only [Pi.mul_apply, wave_double, ampAux]
  have hh : (0:ℝ) < N := by positivity
  field_simp
  linear_combination 2 * f s ^ 2 * u s * waveD u (2*N) s * hm

end ProofAtlas.Nirenberg.Interpolation
