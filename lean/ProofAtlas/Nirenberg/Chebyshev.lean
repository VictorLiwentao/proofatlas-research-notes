module

public import ProofAtlas.Nirenberg.Interpolation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! # Chebyshev waves and spherical differential identities -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Interpolation

open Harmonic Surface Polynomial Polynomial.Chebyshev

structure Axis (u : Sphere → ℝ) : Prop where
  mem : u ∈ space 1
  lap : ∀ c p, L u c p = -2 * u (chart c p)
  grad : ∀ c p, G u u c p = 1 - u (chart c p)^2

theorem axis_x : Axis x := ⟨x_mem,L_x,G_xx⟩
theorem axis_y : Axis y := ⟨y_mem,L_y,G_yy⟩
theorem axis_z : Axis z := ⟨z_mem,L_z,G_zz⟩

variable {u v f : Sphere → ℝ}

theorem Axis.smooth (h : Axis u) : Smooth u := smooth_mem h.mem

theorem Axis.abs_le (h : Axis u) (s : Sphere) : |u s| ≤ 1 := by
  obtain ⟨c,p,rfl⟩ := chart_covers s
  have he := G_nonneg u c p
  rw [h.grad] at he
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,one_pow]
  linarith

def peval (u : Sphere → ℝ) (P : ℝ[X]) : Sphere → ℝ := fun s => P.eval (u s)

theorem peval_X (u : Sphere → ℝ) (P : ℝ[X]) :
    peval u (P * Polynomial.X) = fun s => peval u P s * u s := by ext; simp [peval]

theorem peval_add (u : Sphere → ℝ) (P Q : ℝ[X]) :
    peval u (P+Q) = fun s => peval u P s + peval u Q s := by ext; simp [peval]

theorem peval_C (u : Sphere → ℝ) (a : ℝ) :
    peval u (Polynomial.C a) = fun _ => a := by ext; simp [peval]

theorem smooth_peval (hu : Smooth u) (P : ℝ[X]) : Smooth (peval u P) := by
  induction P using Polynomial.induction_on with
  | C a => rw [peval_C]; exact smooth_const _
  | add P Q hP hQ => rw [peval_add]; exact hP.add hQ
  | monomial n a ih => rw [pow_succ, ← mul_assoc, peval_X]; exact ih.mul hu

theorem G_peval (hu : Smooth u) (P : ℝ[X]) (f : Sphere → ℝ) (c : Bool) (p : Plane) :
    G f (peval u P) c p = (derivative P).eval (u (chart c p)) * G f u c p := by
  induction P using Polynomial.induction_on with
  | C a => simp [peval_C]
  | add P Q hP hQ =>
    rw [peval_add,G_add f (smooth_peval hu _) (smooth_peval hu _),hP,hQ]
    simp [add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, peval_X, G_mul f (smooth_peval hu _) hu,
      derivative_mul, derivative_X, mul_one, ih]
    simp only [eval_add,eval_mul,eval_X,peval]
    ring

theorem L_peval (hu : Smooth u) (P : ℝ[X]) (c : Bool) (p : Plane) :
    L (peval u P) c p = (derivative (derivative P)).eval (u (chart c p)) * G u u c p +
      (derivative P).eval (u (chart c p)) * L u c p := by
  induction P using Polynomial.induction_on with
  | C a => simp [peval_C]
  | add P Q hP hQ =>
    rw [peval_add,L_add (smooth_peval hu _) (smooth_peval hu _),hP,hQ]
    simp only [map_add,eval_add]
    ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, peval_X, L_mul (smooth_peval hu _) hu,
      G_comm (peval u _) u, derivative_mul, derivative_X, mul_one, map_add,
      derivative_mul, derivative_X, ih, G_peval hu]
    simp only [eval_add, eval_mul, eval_X, mul_one, peval]
    ring

def wave (u : Sphere → ℝ) (N : ℕ) := peval u (T ℝ N)

def waveD (u : Sphere → ℝ) (N : ℕ) := peval u (derivative (T ℝ N))

theorem Axis.wave_mem (h : Axis u) (N : ℕ) : wave u N ∈ space N := by
  induction N using Nat.twoStepInduction with
  | zero =>
    rw [show wave u 0 = 1 by ext; simp [wave, peval]]
    exact one_mem _
  | one =>
    rw [show wave u 1 = u by ext; simp [wave, peval]]
    exact h.mem
  | more N h₀ h₁ =>
    have e : wave u (N+2) = (2:ℝ) • (u * wave u (N+1)) - wave u N := by
      ext
      simp only [wave,peval,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,T_add_two,
        eval_sub, eval_mul, eval_X, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      simp [mul_assoc]
    rw [e]
    exact (space _).sub_mem ((space _).smul_mem _
      (space_mono (by omega) (mul_mem h.mem h₁))) (space_mono (by omega) h₀)

theorem Axis.wave_bound (h : Axis u) (N : ℕ) (s : Sphere) : |wave u N s| ≤ 1 :=
  abs_eval_T_real_le_one _ (h.abs_le s)

theorem Axis.wave_grad (h : Axis u) (N : ℕ) (c : Bool) (p : Plane) :
    G u (wave u N) c p = waveD u N (chart c p) * (1 - u (chart c p)^2) := by
  rw [wave, G_peval h.smooth, h.grad]
  rfl

theorem Axis.wave_lap (h : Axis u) (N : ℕ) (c : Bool) (p : Plane) :
    L (wave u N) c p = -(N:ℝ)^2 * wave u N (chart c p) -
      u (chart c p) * waveD u N (chart c p) := by
  have e := congrArg (Polynomial.eval (u (chart c p)))
    (one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (N : ℤ))
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, eval_mul,
    eval_sub,eval_pow,eval_one,eval_X,eval_natCast,Int.cast_natCast] at e
  rw [wave, L_peval h.smooth, h.grad,h.lap]
  unfold waveD peval
  linarith

end ProofAtlas.Nirenberg.Interpolation
