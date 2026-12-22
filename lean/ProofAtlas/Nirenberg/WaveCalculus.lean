module

public import ProofAtlas.Nirenberg.Chebyshev
public import ProofAtlas.Nirenberg.Low

/-! # Calculus for powers of the squared distance to the axis -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Interpolation

open Harmonic Surface MeasureTheory

variable {u v f g : Sphere → ℝ} {n m : ℕ}

def crossGrad (f g : Sphere → ℝ) : Sphere → ℝ :=
  (1/2:ℝ) • (lapSphere (f*g) - lapSphere f * g - f * lapSphere g)

theorem crossGrad_mem (hf : f ∈ space n) (hg : g ∈ space m) :
    crossGrad f g ∈ space (n+m) := by
  open Sobolev in
    exact (space _).smul_mem _ ((space _).sub_mem ((space _).sub_mem
      (lap_mem' (mul_mem hf hg)) (mul_mem (lap_mem' hf) hg)) (mul_mem hf (lap_mem' hg)))

theorem smooth_crossGrad (hf : Smooth f) (hg : Smooth g) : Smooth (crossGrad f g) :=
  (((smooth_lapSphere (hf.mul hg)).sub ((smooth_lapSphere hf).mul hg)).sub
    (hf.mul (smooth_lapSphere hg))).scale _

theorem G_eq (hf : Smooth f) (hg : Smooth g) (c : Bool) (p : Plane) :
    G f g c p = crossGrad f g (chart c p) := by
  have e : L (f*g) c p = _ := L_mul hf hg c p
  simp only [crossGrad, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply]
  rw [← isLap (show Smooth (f*g) from hf.mul hg), ← isLap hf, ← isLap hg, e]
  ring

theorem pairing_move (f g h : Sphere → ℝ) : pairing (f*g) h = pairing f (g*h) := by
  unfold pairing
  congr 1
  ext
  simp [mul_assoc]

theorem lap_pairing (hf : Smooth f) (hg : Smooth g) :
    pairing (lapSphere f) g = pairing f (lapSphere g) := by
  rw [pairing_comm]
  exact green_swap hg hf (smooth_lapSphere hf) (smooth_lapSphere hg)
    (isLap hf true) (isLap hg true)

theorem grad_parts (hu : Smooth u) (hf : Smooth f) (hg : Smooth g) :
    pairing (crossGrad u f) g = -pairing f (crossGrad u g + lapSphere u * g) := by
  have h := green (hf.mul hg) hu (smooth_lapSphere hu) (isLap hu true)
  have e : (fun p => G (fun s => f s * g s) u true p * area p) =
      (fun p => ((crossGrad u f * g + f * crossGrad u g) (chart true p)) * area p) := by
    funext p
    rw [G_comm _ u, G_mul u hf hg, G_eq hu hf, G_eq hu hg]
    rfl
  rw [e,neg_div] at h
  have e' : pairing (f*g) (lapSphere u) =
      -pairing (fun _ => 1) (crossGrad u f * g + f * crossGrad u g) := by
    simpa only [pairing, Surface.average, Pi.mul_apply, one_mul] using h
  have hp (a b : Sphere → ℝ) : pairing (fun _ => 1) (a*b) = pairing a b := by
    simp [pairing]
  rw [pairing_add (smooth_const _) (show Smooth (crossGrad u f * g) from
    (smooth_crossGrad hu hf).mul hg) (show Smooth (f * crossGrad u g) from
    hf.mul (smooth_crossGrad hu hg)), hp, hp, pairing_move, mul_comm g _] at e'
  rw [pairing_add hf (smooth_crossGrad hu hg)
    (show Smooth (lapSphere u * g) from (smooth_lapSphere hu).mul hg)]
  linarith

def mask (u : Sphere → ℝ) (r : ℕ) : Sphere → ℝ := (1-u*u)^r

theorem mask_succ (u : Sphere → ℝ) (r : ℕ) : mask u (r+1) = mask u r * (1-u*u) :=
  pow_succ _ _

theorem mask_succ_val (u : Sphere → ℝ) (r : ℕ) (s : Sphere) :
    mask u (r+1) s = mask u r s * (1-u s^2) := by
  simp [mask_succ,sq]

theorem Axis.mask_mem (h : Axis u) (r : ℕ) : mask u r ∈ space (2*r) := by
  induction r with
  | zero => rw [mask,pow_zero]; exact one_mem _
  | succ r ih =>
    rw [mask_succ,Nat.mul_succ]
    have h₂ : u*u ∈ space 2 := mul_mem (m := 1) (n := 1) h.mem h.mem
    have h₁ : 1-u*u ∈ space 2 := (space 2).sub_mem (one_mem 2) h₂
    exact mul_mem ih h₁

theorem Axis.mask_smooth (h : Axis u) (r : ℕ) : Smooth (mask u r) :=
  smooth_mem (h.mask_mem r)

theorem Axis.mask_zero_grad (h : Axis u) (f : Sphere → ℝ) (c : Bool) (p : Plane) :
    G f (1-u*u) c p = -2 * u (chart c p) * G f u c p := by
  change G f (fun s => 1 - u s * u s) c p = _
  rw [G_sub f (smooth_const _) (h.smooth.mul h.smooth), G_const, G_mul f h.smooth h.smooth]
  ring

theorem Axis.mask_grad (h : Axis u) (r : ℕ) (f : Sphere → ℝ) (c : Bool) (p : Plane) :
    G f (mask u (r+1)) c p =
      -2 * ((r:ℝ)+1) * mask u r (chart c p) * u (chart c p) * G f u c p := by
  induction r with
  | zero =>
    simp only [mask,pow_zero,pow_one,Pi.one_apply,Nat.cast_zero,zero_add,mul_one]
    exact h.mask_zero_grad f c p
  | succ r ih =>
    have hg : Smooth (1-u*u) := (smooth_const 1).sub (h.smooth.mul h.smooth)
    rw [mask_succ u (r+1)]
    have e : G f (mask u (r+1) * (1-u*u)) c p = _ :=
      G_mul f (h.mask_smooth (r+1)) hg c p
    rw [e, ih,h.mask_zero_grad,mask_succ_val]
    simp only [Pi.sub_apply,Pi.one_apply,Pi.mul_apply,Nat.cast_succ]
    ring

theorem Axis.mask_self (h : Axis u) (r : ℕ) (c : Bool) (p : Plane) :
    G u (mask u r) c p = -2 * r * mask u r (chart c p) * u (chart c p) := by
  cases r with
  | zero =>
    rw [mask, pow_zero]
    change G u (fun _ => 1) c p = _
    simp
  | succ r => rw [h.mask_grad,h.grad,mask_succ_val,Nat.cast_succ]; ring


theorem Axis.mask_lap_zero (h : Axis u) (c : Bool) (p : Plane) :
    L (1-u*u) c p = -2 * (1-u (chart c p)^2) + 4 * u (chart c p)^2 := by
  change L (fun s => 1 - u s * u s) c p = _
  rw [L_sub (smooth_const _) (h.smooth.mul h.smooth), L_const, L_mul h.smooth h.smooth, h.grad, h.lap]
  ring

theorem Axis.mask_lap (h : Axis u) (r : ℕ) (c : Bool) (p : Plane) :
    L (mask u (r+1)) c p = mask u r (chart c p) *
      (-2 * ((r:ℝ)+1) * (1-u (chart c p)^2) + 4 * ((r:ℝ)+1)^2 * u (chart c p)^2) := by
  induction r with
  | zero =>
    simp only [mask,pow_zero,pow_one,Pi.one_apply,Nat.cast_zero,zero_add,mul_one,one_pow,one_mul]
    exact h.mask_lap_zero c p
  | succ r ih =>
    have hg : Smooth (1-u*u) := (smooth_const 1).sub (h.smooth.mul h.smooth)
    rw [mask_succ u (r+1)]
    have e : L (mask u (r+1) * (1-u*u)) c p = _ :=
      L_mul (h.mask_smooth (r+1)) hg c p
    rw [e, ih, h.mask_lap_zero, h.mask_zero_grad, G_comm _ u, h.mask_self, mask_succ_val]
    simp only [Pi.sub_apply,Pi.one_apply,Pi.mul_apply,Nat.cast_succ]
    ring

end ProofAtlas.Nirenberg.Interpolation
