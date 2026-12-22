module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The fixed-coordinate Nirenberg equation

We use the two inverse stereographic projections on the unit sphere. In either
chart the induced round metric is diagonal. We compute Gaussian curvature
from the Levi-Civita symbols of the conformal metric and the Riemann tensor
component in that chart. Both charts always use the same prescribed function.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg

abbrev Plane := ℝ × ℝ
abbrev Sphere := {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

def den (p : Plane) : ℝ := 1 + p.1 ^ 2 + p.2 ^ 2

theorem den_pos (p : Plane) : 0 < den p := by
  unfold den
  positivity

def pole (c : Bool) : ℝ := if c then 1 else -1

@[simp] theorem pole_sq (c : Bool) : pole c ^ 2 = 1 := by
  cases c <;> norm_num [pole]

/-- Inverse stereographic projection, with the two choices of pole. -/
def chart (c : Bool) (p : Plane) : Sphere :=
  ⟨(2 * p.1 / den p, 2 * p.2 / den p, pole c * (1 - 2 / den p)), by
    dsimp
    rw [mul_pow, pole_sq]
    have hd := (den_pos p).ne'
    field_simp
    unfold den
    ring⟩

theorem chart_covers_ball (s : Sphere) : ∃ c p, ‖p‖ ≤ 1 ∧ chart c p = s := by
  obtain ⟨⟨x,y,z⟩,hs⟩ := s
  change x ^ 2 + y ^ 2 + z ^ 2 = 1 at hs
  have : ∃ c, 1 ≤ 1 - pole c * z := by
    rcases le_total z 0 with h | h
    · exact ⟨true, by simp [pole, h]⟩
    · exact ⟨false, by simp [pole, h]⟩
  obtain ⟨c,hc⟩ := this
  let t := 1 - pole c * z
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one hc
  have hd : den (x/t, y/t) = 2 / t := by
    simp only [den]
    field_simp
    unfold t
    nlinarith [congrArg (fun r => r * z ^ 2) (pole_sq c)]
  refine ⟨c, (x/t, y/t), ?_, Subtype.ext ?_⟩
  · have hle : den (x/t, y/t) ≤ 2 := by
      rw [hd, div_le_iff₀ ht]
      exact le_mul_of_one_le_right (by norm_num) hc
    simp only [den] at hle
    rw [Prod.norm_def, max_le_iff]
    simp only [Real.norm_eq_abs, abs_le]
    constructor <;> constructor <;> nlinarith [sq_nonneg (x/t), sq_nonneg (y/t)]
  simp only [chart, hd, Prod.mk.injEq]
  refine ⟨by field_simp, by field_simp, ?_⟩
  field_simp
  unfold t
  nlinarith [congrArg (fun r => r * z) (pole_sq c)]

theorem chart_covers (s : Sphere) : ∃ c p, chart c p = s := by
  obtain ⟨c,p,_,h⟩ := chart_covers_ball s
  exact ⟨c,p,h⟩

/-- Axis `true` denotes the first coordinate. -/
def step (a : Bool) (p : Plane) (t : ℝ) : Plane :=
  if a then (p.1 + t, p.2) else (p.1, p.2 + t)

def coord (a : Bool) (p : Plane) : ℝ := if a then p.1 else p.2

@[simp] theorem step_zero (a : Bool) (p : Plane) : step a p 0 = p := by
  cases a <;> simp [step]

theorem step_add (a : Bool) (p : Plane) (t h : ℝ) :
    step a p (t+h) = step a (step a p t) h := by
  cases a <;> simp [step, add_assoc]

def D (a : Bool) (f : Plane → ℝ) (p : Plane) : ℝ :=
  deriv (fun t => f (step a p t)) 0

/-- A word of coordinate directions, differentiated from right to left. -/
def jet (f : Plane → ℝ) : List Bool → Plane → ℝ
  | [] => f
  | a :: w => D a (jet f w)

/-- All iterated partial derivatives exist and are continuous, in both charts. -/
def Smooth (u : Sphere → ℝ) : Prop :=
  ∀ c w, Continuous (jet (u ∘ chart c) w) ∧
    ∀ a p, DifferentiableAt ℝ (fun t => jet (u ∘ chart c) w (step a p t)) 0

theorem Smooth.hasDeriv {u : Sphere → ℝ} (hu : Smooth u) (c : Bool) (w : List Bool)
    (a : Bool) (p : Plane) :
    HasDerivAt (fun t => jet (u ∘ chart c) w (step a p t))
      (jet (u ∘ chart c) (a :: w) p) 0 :=
  ((hu c w).2 a p).hasDerivAt

theorem den_deriv (a : Bool) (p : Plane) :
    HasDerivAt (fun t => den (step a p t)) (2 * coord a p) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  cases a
  · simpa [den, step, coord] using
      (((h.const_add p.2).pow 2).const_add (1 + p.1 ^ 2))
  · simpa [den, step, coord] using
      ((((h.const_add p.1).pow 2).const_add 1).add_const (p.2 ^ 2))

theorem coord_deriv (a b : Bool) (p : Plane) :
    HasDerivAt (fun t => coord b (step a p t)) (if a = b then 1 else 0) 0 := by
  cases a <;> cases b <;> simp only [coord, step, Bool.false_eq_true, ↓reduceIte]
  · exact (hasDerivAt_id' _).const_add _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact (hasDerivAt_id' _).const_add _

def X (c : Bool) (p : Plane) : ℝ := (chart c p).val.1
def Y (c : Bool) (p : Plane) : ℝ := (chart c p).val.2.1
def Z (c : Bool) (p : Plane) : ℝ := (chart c p).val.2.2

theorem D_chart_coord (c a b : Bool) (p : Plane) :
    D a (if b then X c else Y c) p =
      (2 * (if a = b then 1 else 0) * den p - 4 * coord b p * coord a p) / den p ^ 2 := by
  have h := ((coord_deriv a b p).const_mul 2).fun_div (den_deriv a p)
    (by simp [ne_of_gt (den_pos p)])
  have e : (if b then X c else Y c) = fun q => 2 * coord b q / den q := by
    cases b <;> rfl
  rw [e, D, h.deriv, step_zero]
  ring

theorem D_chart_z (c a : Bool) (p : Plane) :
    D a (Z c) p = pole c * 4 * coord a p / den p ^ 2 := by
  have h := (hasDerivAt_const 0 (2 : ℝ)).fun_div (den_deriv a p)
    (by simp [ne_of_gt (den_pos p)])
  have hz := (h.const_sub 1).const_mul (pole c)
  change deriv (fun t => pole c * (1 - 2 / den (step a p t))) 0 = _
  rw [hz.deriv, step_zero]
  ring

/-- Dot products of derivatives in the ambient Euclidean space. -/
def induced (c a b : Bool) (p : Plane) : ℝ :=
  D a (X c) p * D b (X c) p + D a (Y c) p * D b (Y c) p + D a (Z c) p * D b (Z c) p

theorem round_metric (c a b : Bool) (p : Plane) :
    induced c a b p = if a = b then 4 / den p ^ 2 else 0 := by
  have h1 (i : Bool) := D_chart_coord c i true p
  have h2 (i : Bool) := D_chart_coord c i false p
  have hd := (den_pos p).ne'
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  unfold induced
  rw [h1, h1, h2, h2, D_chart_z, D_chart_z]
  cases a <;> cases b <;> simp [coord] <;> field_simp <;>
    unfold den <;> cases c <;> simp only [pole, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Coefficient of the metric `exp(2u) g₀` in a stereographic chart. -/
def density (f : Plane → ℝ) (p : Plane) : ℝ :=
  Real.exp (2 * f p) * 4 / den p ^ 2

theorem density_pos (f : Plane → ℝ) (p : Plane) : 0 < density f p := by
  have := den_pos p
  unfold density
  positivity

theorem conformal_metric (u : Sphere → ℝ) (c a b : Bool) (p : Plane) :
    Real.exp (2 * u (chart c p)) * induced c a b p =
      if a = b then density (u ∘ chart c) p else 0 := by
  rw [round_metric]
  split <;> simp [density, mul_div_assoc]

/-- Levi-Civita symbols Γⁱⱼₖ of a diagonal metric with both entries equal to `g`.
The inverse metric is `δⁱˡ/g`, so the sum over `l` has only its `i` term. -/
def christoffel (g : Plane → ℝ) (i j k : Bool) (p : Plane) : ℝ :=
  ((if i = j then D k g p else 0) + (if i = k then D j g p else 0) -
    (if j = k then D i g p else 0)) / (2 * g p)

/-- First component of `R(∂₁,∂₂)∂₂`. -/
def riemann122 (g : Plane → ℝ) (p : Plane) : ℝ :=
  let Γ := christoffel g
  D true (Γ true false false) p - D false (Γ true true false) p +
  (Γ true true true p * Γ true false false p + Γ true true false p * Γ false false false p) -
  (Γ true false true p * Γ true true false p + Γ true false false p * Γ false true false p)

/-- Sectional curvature of the coordinate tangent plane. Pairing with `∂₁`
multiplies the first component by `g` and the Gram determinant is `g²`. -/
def gauss (g : Plane → ℝ) (p : Plane) : ℝ := riemann122 g p / g p

def Realizes (K u : Sphere → ℝ) : Prop :=
  Smooth u ∧ ∀ c p, gauss (density (u ∘ chart c)) p = K (chart c p)

def Prescribable (K : Sphere → ℝ) : Prop := ∃ u, Realizes K u

def logSlope (g : Plane → ℝ) (a : Bool) (p : Plane) : ℝ :=
  D a g p / (2 * g p)

theorem gauss_eq (g : Plane → ℝ) (p : Plane) :
    gauss g p = -(D true (logSlope g true) p + D false (logSlope g false) p) / g p := by
  have hn : christoffel g true false false = fun q => - logSlope g true q := by
    ext q
    simp [christoffel, logSlope, neg_div]
  have hp : christoffel g true true false = logSlope g false := by
    ext q
    simp [christoffel, logSlope]
  have hneg (a : Bool) (f : Plane → ℝ) : D a (fun q => -f q) p = -D a f p := by
    unfold D
    rw [deriv.fun_neg]
  unfold gauss riemann122
  dsimp only
  rw [hn, hp, hneg]
  simp only [christoffel, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, logSlope]
  ring

theorem logSlope_density {u : Sphere → ℝ} (hu : Smooth u) (c a : Bool) :
    logSlope (density (u ∘ chart c)) a =
      fun p => D a (u ∘ chart c) p - 2 * coord a p / den p := by
  ext p
  let f := u ∘ chart c
  have h : HasDerivAt (fun t => f (step a p t)) (D a f p) 0 := hu.hasDeriv c [] a p
  have hd := den_pos p
  have hg := (((h.const_mul 2).exp).mul_const 4).fun_div
    ((den_deriv a p).fun_pow 2) (by simp [hd.ne'])
  unfold logSlope
  change deriv (fun t => Real.exp (2 * f (step a p t)) * 4 / den (step a p t) ^ 2) 0 /
    (2 * density f p) = D a f p - _
  rw [hg.deriv, step_zero, density]
  field_simp
  ring

theorem D_logSlope_density {u : Sphere → ℝ} (hu : Smooth u) (c a : Bool) (p : Plane) :
    D a (logSlope (density (u ∘ chart c)) a) p =
      D a (D a (u ∘ chart c)) p - (2 * den p - 4 * coord a p ^ 2) / den p ^ 2 := by
  let f := u ∘ chart c
  have h : HasDerivAt (fun t => D a f (step a p t)) (D a (D a f) p) 0 :=
    hu.hasDeriv c [a] a p
  have hq := ((coord_deriv a a p).const_mul 2).fun_div
    (den_deriv a p) (by simp [(den_pos p).ne'])
  rw [logSlope_density hu, D, (h.fun_sub hq).deriv, step_zero, ite_eq_left rfl]
  change D a (D a f) p - _ = D a (D a f) p - _
  ring

/-- Laplace-Beltrami operator of the induced round metric in these coordinates. -/
def lap (f : Plane → ℝ) (p : Plane) : ℝ :=
  den p ^ 2 / 4 * (D true (D true f) p + D false (D false f) p)

theorem gauss_density {u : Sphere → ℝ} (hu : Smooth u) (c : Bool) (p : Plane) :
    gauss (density (u ∘ chart c)) p =
      Real.exp (-(2 * u (chart c p))) * (1 - lap (u ∘ chart c) p) := by
  rw [gauss_eq, D_logSlope_density hu, D_logSlope_density hu, Real.exp_neg]
  have hd := den_pos p
  simp only [density, lap, Function.comp_apply]
  field_simp
  simp [den, coord]
  ring

end ProofAtlas.Nirenberg
