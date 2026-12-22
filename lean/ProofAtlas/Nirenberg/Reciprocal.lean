module

public import ProofAtlas.Nirenberg.Geometry
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Positive reciprocal factors and the curvature polynomial

The geometric prescription problem is equivalent to finding a positive smooth
function with the prescribed polynomial curvature. We use smoothness in terms
of continuous iterated partial derivatives, as in `Geometry`.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg

def Reg (n : ℕ) (f : Plane → ℝ) : Prop :=
  ∀ w : List Bool, w.length ≤ n → Continuous (jet f w) ∧
    ∀ a p, DifferentiableAt ℝ (fun t => jet f w (step a p t)) 0

theorem smooth_iff_reg (u : Sphere → ℝ) : Smooth u ↔ ∀ c n, Reg n (u ∘ chart c) := by
  exact ⟨fun h c _ w _ => h c w, fun h c w => h c w.length w le_rfl⟩

theorem jet_append (f : Plane → ℝ) (w : List Bool) (a : Bool) :
    jet f (w ++ [a]) = jet (D a f) w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [jet, ih]

namespace Reg
variable {f g : Plane → ℝ} {n : ℕ}

theorem of_derivs (h : Continuous f)
    (hd : ∀ a p, DifferentiableAt ℝ (fun t => f (step a p t)) 0)
    (hs : ∀ m < n, ∀ a, Reg m (D a f)) : Reg n f := by
  intro w hw
  induction w using List.reverseRecOn with
  | nil => exact ⟨h, hd⟩
  | append_singleton w a _ =>
    rw [jet_append]
    exact hs w.length (by simpa using hw) a w le_rfl

theorem lower (hf : Reg n f) {m : ℕ} (hm : m ≤ n) : Reg m f :=
  fun w hw => hf w (hw.trans hm)

theorem deriv (hf : Reg n f) {m : ℕ} (hm : m < n) (a : Bool) : Reg m (D a f) := by
  intro w hw
  rw [← jet_append]
  apply hf
  simp
  omega

theorem cont (hf : Reg n f) : Continuous f := (hf [] (Nat.zero_le n)).1

theorem diff (hf : Reg n f) (a : Bool) (p : Plane) :
    HasDerivAt (fun t => f (step a p t)) (D a f p) 0 :=
  ((hf [] (Nat.zero_le n)).2 a p).hasDerivAt

theorem neg (hf : Reg n f) : Reg n (fun p => -f p) := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    refine of_derivs hf.cont.neg (fun a p => (hf.diff a p).fun_neg.differentiableAt) ?_
    intro m hm a
    have e : D a (fun p => -f p) = fun p => -(D a f p) :=
      funext fun p => (hf.diff a p).fun_neg.deriv
    rw [e]
    exact ih m hm (hf.deriv hm a)

theorem add (hf : Reg n f) (hg : Reg n g) : Reg n (fun p => f p + g p) := by
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    refine of_derivs (hf.cont.add hg.cont)
      (fun a p => ((hf.diff a p).fun_add (hg.diff a p)).differentiableAt) ?_
    intro m hm a
    have e : D a (fun p => f p + g p) = fun p => D a f p + D a g p :=
      funext fun p => ((hf.diff a p).fun_add (hg.diff a p)).deriv
    rw [e]
    exact ih m hm (hf.deriv hm a) (hg.deriv hm a)

theorem mul (hf : Reg n f) (hg : Reg n g) : Reg n (fun p => f p * g p) := by
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    refine of_derivs (hf.cont.mul hg.cont)
      (fun a p => ((hf.diff a p).fun_mul (hg.diff a p)).differentiableAt) ?_
    intro m hm a
    have e : D a (fun p => f p * g p) =
        fun p => D a f p * g p + f p * D a g p := by
      ext p
      rw [D, ((hf.diff a p).fun_mul (hg.diff a p)).deriv, step_zero]
    rw [e]
    exact (ih m hm (hf.deriv hm a) (hg.lower hm.le)).add
      (ih m hm (hf.lower hm.le) (hg.deriv hm a))

theorem exp (hf : Reg n f) : Reg n (fun p => Real.exp (f p)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine of_derivs (Real.continuous_exp.comp hf.cont) (fun a p => (hf.diff a p).exp.differentiableAt) ?_
    intro m hm a
    have e : D a (fun p => Real.exp (f p)) = fun p => Real.exp (f p) * D a f p := by
      ext p
      rw [D, (hf.diff a p).exp.deriv, step_zero]
    rw [e]
    exact (ih m hm (hf.lower hm.le)).mul (hf.deriv hm a)

theorem inv (hf : Reg n f) (h : ∀ p, f p ≠ 0) : Reg n (fun p => (f p)⁻¹) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine of_derivs (hf.cont.inv₀ h)
      (fun a p => ((hf.diff a p).fun_inv (h _)).differentiableAt) ?_
    intro m hm a
    have e : D a (fun p => (f p)⁻¹) = fun p => -D a f p * (f p)⁻¹ * (f p)⁻¹ := by
      ext p
      rw [D, ((hf.diff a p).fun_inv (h _)).deriv, step_zero, div_eq_mul_inv, ← inv_pow]
      ring
    rw [e]
    have hi := ih m hm (hf.lower hm.le)
    exact (((hf.deriv hm a).neg).mul hi).mul hi

theorem log (hf : Reg n f) (h : ∀ p, f p ≠ 0) : Reg n (fun p => Real.log (f p)) := by
  refine of_derivs (hf.cont.log h)
    (fun a p => ((hf.diff a p).log (h _)).differentiableAt) ?_
  intro m hm a
  have e : D a (fun p => Real.log (f p)) = fun p => D a f p * (f p)⁻¹ := by
    ext p
    rw [D, ((hf.diff a p).log (h _)).deriv, step_zero, div_eq_mul_inv]
  rw [e]
  exact (hf.deriv hm a).mul ((hf.lower hm.le).inv h)

end Reg

def reciprocal (u : Sphere → ℝ) (s : Sphere) : ℝ := Real.exp (-u s)

theorem Smooth.reciprocal {u : Sphere → ℝ} (h : Smooth u) :
    Smooth (Nirenberg.reciprocal u) := by
  rw [smooth_iff_reg] at *
  exact fun c n => (h c n).neg.exp

theorem Smooth.negLog {v : Sphere → ℝ} (h : Smooth v) (hp : ∀ s, 0 < v s) :
    Smooth (fun s => -Real.log (v s)) := by
  rw [smooth_iff_reg] at *
  exact fun c n => ((h c n).log (fun p => (hp _).ne')).neg

/-- Squared round gradient in one chart. -/
def gradSq (f : Plane → ℝ) (p : Plane) : ℝ :=
  den p ^ 2 / 4 * ((D true f p) ^ 2 + (D false f p) ^ 2)

/-- Equation (1.1) in the fixed stereographic atlas. -/
def Q (f : Plane → ℝ) (p : Plane) : ℝ :=
  f p ^ 2 + f p * lap f p - gradSq f p

theorem D_reciprocal {u : Sphere → ℝ} (hu : Smooth u) (c a : Bool) :
    D a (reciprocal u ∘ chart c) = fun p =>
      reciprocal u (chart c p) * (-D a (u ∘ chart c) p) := by
  ext p
  have h := ((smooth_iff_reg u).mp hu c 0).diff a p
  simpa only [D, reciprocal, Function.comp_apply, step_zero] using h.fun_neg.exp.deriv

theorem D2_reciprocal {u : Sphere → ℝ} (hu : Smooth u) (c a : Bool) (p : Plane) :
    D a (D a (reciprocal u ∘ chart c)) p =
      reciprocal u (chart c p) * ((D a (u ∘ chart c) p) ^ 2 -
        D a (D a (u ∘ chart c)) p) := by
  have h := ((smooth_iff_reg _).mp hu.reciprocal c 0).diff a p
  have h' := (((smooth_iff_reg u).mp hu c 1).deriv (Nat.zero_lt_succ 0) a).diff a p
  have hd := (h.fun_mul h'.fun_neg).deriv
  rw [D_reciprocal hu, step_zero] at hd
  rw [D_reciprocal hu, D]
  simp only [Function.comp_apply] at hd
  rw [hd]
  ring

theorem gauss_eq_Q {u : Sphere → ℝ} (hu : Smooth u) (c : Bool) (p : Plane) :
    gauss (density (u ∘ chart c)) p = Q (reciprocal u ∘ chart c) p := by
  rw [gauss_density hu]
  unfold Q lap gradSq
  rw [D2_reciprocal hu, D2_reciprocal hu, D_reciprocal hu, D_reciprocal hu]
  rw [show -(2 * u (chart c p)) = -u (chart c p) + -u (chart c p) by ring, Real.exp_add]
  simp only [reciprocal, Function.comp_apply]
  ring

def Solves (K v : Sphere → ℝ) : Prop :=
  Smooth v ∧ (∀ s, 0 < v s) ∧ ∀ c p, Q (v ∘ chart c) p = K (chart c p)

theorem Realizes.solves {K u : Sphere → ℝ} (h : Realizes K u) :
    Solves K (reciprocal u) :=
  ⟨h.1.reciprocal, fun _ => Real.exp_pos _, fun c p => (gauss_eq_Q h.1 c p).symm.trans (h.2 c p)⟩

theorem Solves.realizes {K v : Sphere → ℝ} (h : Solves K v) :
    Realizes K (fun s => -Real.log (v s)) := by
  have hs := h.1.negLog h.2.1
  have hr : reciprocal (fun s => -Real.log (v s)) = v := by
    ext s
    simp [reciprocal, Real.exp_log (h.2.1 s)]
  refine ⟨hs, fun c p => ?_⟩
  rw [gauss_eq_Q hs, hr]
  exact h.2.2 c p

/-- Both directions, including positivity and smoothness of the transformed unknown. -/
theorem prescribable_iff_solves (K : Sphere → ℝ) :
    Prescribable K ↔ ∃ v, Solves K v :=
  ⟨fun ⟨_, h⟩ => ⟨_, h.solves⟩, fun ⟨_, h⟩ => ⟨_, h.realizes⟩⟩

end ProofAtlas.Nirenberg
