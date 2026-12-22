module

public import ProofAtlas.Nirenberg.Parseval
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Compatibility of the Laplacians in the two stereographic charts -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg
open ContinuousLinearMap Filter Topology

theorem Reg.partial_x {f : Plane → ℝ} (hf : Reg 1 f) (p : Plane) :
    HasDerivAt (fun x => f (x,p.2)) (D true f p) p.1 := by
  have h := hf.diff true p
  have hh := h.comp_of_eq p.1 ((hasDerivAt_id' p.1).sub_const p.1) (sub_self _).symm
  simpa [step, Function.comp_def] using hh

theorem Reg.partial_y {f : Plane → ℝ} (hf : Reg 1 f) (p : Plane) :
    HasDerivAt (fun y => f (p.1,y)) (D false f p) p.2 := by
  have h := hf.diff false p
  have hh := h.comp_of_eq p.2 ((hasDerivAt_id' p.2).sub_const p.2) (sub_self _).symm
  simpa [step, Function.comp_def] using hh

theorem Reg.fderiv {f : Plane → ℝ} (hf : Reg 1 f) (p : Plane) :
    HasFDerivAt f ((toSpanSingleton ℝ (D true f p)).coprod
      (toSpanSingleton ℝ (D false f p))) p := by
  have hc (a : Bool) : Continuous (fun p => toSpanSingleton ℝ (D a f p)) := by
    have hd := (hf.deriv (Nat.zero_lt_succ 0) a).cont
    exact (((smulRightL ℝ ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp hd)
  exact (hasStrictFDerivAt_uncurry_coprod (u := p) (𝕜:=ℝ) (f := fun x y => f (x,y))
    (f₁ := fun x y => toSpanSingleton ℝ (D true f (x,y)))
    (f₂ := fun x y => toSpanSingleton ℝ (D false f (x,y)))
    (Eventually.of_forall fun q => (hf.partial_x q).hasFDerivAt)
    (Eventually.of_forall fun q => (hf.partial_y q).hasFDerivAt)
    (hc true).continuousAt (hc false).continuousAt).hasFDerivAt

namespace Surface

def A (p : Plane) := (p.2^2 - p.1^2) / rad p ^ 2
def B (p : Plane) := -(2 * p.1 * p.2) / rad p ^ 2
def C (p : Plane) := (2 * p.1 * (p.1^2 - 3 * p.2^2)) / rad p ^ 3
def E (p : Plane) := (2 * p.2 * (3 * p.1^2 - p.2^2)) / rad p ^ 3

variable {p : Plane}

theorem AB_sq (hp : 0 < rad p) : A p ^ 2 + B p ^ 2 = 1 / rad p ^ 2 := by
  unfold A B
  field_simp
  unfold rad
  ring

theorem rad_deriv (a : Bool) (p : Plane) :
    HasDerivAt (fun t => rad (step a p t)) (2 * coord a p) 0 := by
  have h := (den_deriv a p).sub_const 1
  simpa only [den_eq, add_sub_cancel_left] using h

theorem invert_deriv (a : Bool) (hp : 0 < rad p) :
    HasDerivAt (fun t => invert (step a p t))
      (if a then (A p, B p) else (B p, -A p)) 0 := by
  have h1 := (coord_deriv a true p).fun_div (rad_deriv a p) (by simpa using hp.ne')
  have h2 := (coord_deriv a false p).fun_div (rad_deriv a p) (by simpa using hp.ne')
  have h := HasDerivAt.prodMk h1 h2
  rw [step_zero] at h
  convert h using 1 <;> try rfl
  cases a <;> simp [coord, A, B, rad] <;> constructor <;> ring

theorem A_deriv (a : Bool) (hp : 0 < rad p) :
    HasDerivAt (fun t => A (step a p t)) (if a then C p else E p) 0 := by
  have h := (((coord_deriv a false p).fun_pow 2).fun_sub
    ((coord_deriv a true p).fun_pow 2)).fun_div ((rad_deriv a p).fun_pow 2)
      (by simp [hp.ne'])
  rw [step_zero] at h
  convert h using 1 <;> try rfl
  cases a <;> simp [coord, C, E] <;> field_simp <;> unfold rad <;> ring

theorem B_deriv (a : Bool) (hp : 0 < rad p) :
    HasDerivAt (fun t => B (step a p t)) (if a then E p else -C p) 0 := by
  have h := (((coord_deriv a true p).const_mul 2).fun_mul
    (coord_deriv a false p)).fun_neg.fun_div ((rad_deriv a p).fun_pow 2)
      (by simp [hp.ne'])
  rw [step_zero] at h
  convert h using 1 <;> try rfl
  cases a <;> simp [coord, C, E] <;> field_simp <;> unfold rad <;> ring

theorem comp_x {f : Plane → ℝ} (hf : Reg 1 f) (hp : 0 < rad p) :
    HasDerivAt (fun t => f (invert (step true p t)))
      (A p * D true f (invert p) + B p * D false f (invert p)) 0 := by
  exact (hf.fderiv (invert p)).comp_hasDerivAt_of_eq _ (invert_deriv true hp)
    (by rw [step_zero])

theorem comp_y {f : Plane → ℝ} (hf : Reg 1 f) (hp : 0 < rad p) :
    HasDerivAt (fun t => f (invert (step false p t)))
      (B p * D true f (invert p) + -A p * D false f (invert p)) 0 := by
  exact (hf.fderiv (invert p)).comp_hasDerivAt_of_eq _ (invert_deriv false hp)
    (by rw [step_zero])

theorem rad_pos_near (a : Bool) (hp : 0 < rad p) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < rad (step a p t) := by
  have h := (rad_deriv a p).continuousAt
  exact h.eventually (lt_mem_nhds (by simpa using hp : 0 < rad (step a p 0)))

variable {u : Sphere → ℝ}

theorem transition_x (hu : Smooth u) (hp : 0 < rad p) :
    D true (u ∘ chart true) p =
      A p * D true (u ∘ chart false) (invert p) + B p * D false (u ∘ chart false) (invert p) := by
  apply HasDerivAt.deriv
  refine (comp_x (hu.reg false 1) hp).congr_of_eventuallyEq ?_
  filter_upwards [rad_pos_near true hp] with t ht
  exact congrArg u (transition _ ht)

theorem transition_y (hu : Smooth u) (hp : 0 < rad p) :
    D false (u ∘ chart true) p =
      B p * D true (u ∘ chart false) (invert p) + -A p * D false (u ∘ chart false) (invert p) := by
  apply HasDerivAt.deriv
  refine (comp_y (hu.reg false 1) hp).congr_of_eventuallyEq ?_
  filter_upwards [rad_pos_near false hp] with t ht
  exact congrArg u (transition _ ht)

theorem den_invert (hp : 0 < rad p) : den (invert p) = den p / rad p := by
  rw [den_eq, den_eq]
  simp only [invert, rad]
  unfold rad at hp
  field_simp
  ring

theorem L_transition (hu : Smooth u) (hp : 0 < rad p) :
    L u true p = L u false (invert p) := by
  have hf := (hu.reg false 2).deriv (Nat.lt_succ_self _) true
  have hg := (hu.reg false 2).deriv (Nat.lt_succ_self _) false
  have hx := ((A_deriv true hp).fun_mul (comp_x hf hp)).fun_add
    ((B_deriv true hp).fun_mul (comp_x hg hp))
  have hy := ((B_deriv false hp).fun_mul (comp_y hf hp)).fun_add
    ((A_deriv false hp).fun_neg.fun_mul (comp_y hg hp))
  have ex := (hx.congr_of_eventuallyEq (f₁ := fun t => D true (u ∘ chart true) (step true p t))
    ((rad_pos_near true hp).mono fun _ ht => transition_x hu ht)).deriv
  have ey := (hy.congr_of_eventuallyEq (f₁ := fun t => D false (u ∘ chart true) (step false p t))
    ((rad_pos_near false hp).mono fun _ ht => transition_y hu ht)).deriv
  simp only [step_zero, Bool.false_eq_true, ↓reduceIte] at ex ey
  have e : den (invert p)^2 = den p^2 * (A p ^ 2 + B p ^ 2) := by
    rw [den_invert hp, AB_sq hp, div_pow, ← mul_div_assoc, mul_one]
  unfold L lap
  rw [e]
  change den p ^ 2 / 4 *
    (deriv (fun t => D true (u ∘ chart true) (step true p t)) 0 +
     deriv (fun t => D false (u ∘ chart true) (step false p t)) 0) = _
  rw [ex, ey]
  ring

theorem chart_inj (c : Bool) : Function.Injective (chart c) := by
  intro p q h
  have hp := den_pos p
  have hq := den_pos q
  have he := congrArg (fun s : Sphere => s.val) h
  simp only [chart, Prod.mk.injEq] at he
  obtain ⟨hx,hy,hz⟩ := he
  have hn : pole c ≠ 0 := by cases c <;> norm_num [pole]
  have hd : den p = den q := by
    have h' := sub_right_inj.mp (mul_left_cancel₀ hn hz)
    field_simp at h'
    linarith
  rw [hd] at hx hy
  field_simp at hx hy
  exact Prod.ext (by linarith) (by linarith)

theorem lap_overlap (hu : Smooth u) {q : Plane} (h : chart true p = chart false q) :
    L u true p = L u false q := by
  have hp : 0 < rad p := by
    by_contra! hp
    have h' : rad p = 0 := le_antisymm hp (by unfold rad; positivity)
    have he := congrArg (fun s : Sphere => s.val.2.2) h
    simp only [chart, pole, Bool.false_eq_true, ↓reduceIte, den_eq p, h'] at he
    have hd := den_pos q
    field_simp at he
    linarith
  have he := chart_inj false ((transition p hp).symm.trans h)
  rw [← he]
  exact L_transition hu hp

theorem lap_compatible (hu : Smooth u) {q : Plane} {c d : Bool} (h : chart c p = chart d q) :
    L u c p = L u d q := by
  cases c <;> cases d
  · rw [chart_inj _ h]
  · exact (lap_overlap hu h.symm).symm
  · exact lap_overlap hu h
  · rw [chart_inj _ h]

end Surface

namespace Harmonic
open Surface

def lapSphere (u : Sphere → ℝ) (s : Sphere) : ℝ :=
  L u (chart_covers s).choose (chart_covers s).choose_spec.choose

variable {u : Sphere → ℝ}

theorem isLap (hu : Smooth u) : IsLap u (lapSphere u) :=
  fun _ _ => lap_compatible hu (Exists.choose_spec (Exists.choose_spec (chart_covers _))).symm

theorem smooth_lapSphere (hu : Smooth u) : Smooth (lapSphere u) := by
  rw [smooth_iff_reg]
  intro c n
  have he : lapSphere u ∘ chart c = lap (u ∘ chart c) :=
    funext fun p => (isLap hu c p).symm
  rw [he]
  have hd : Reg n den := by
    unfold den
    simp only [sq]
    exact ((Reg.const _ 1).add ((reg_coord true _).mul (reg_coord true _))).add
      ((reg_coord false _).mul (reg_coord false _))
  have hd2 : Reg n (fun p => den p ^ 2 / 4) := by
    simp only [sq, div_eq_mul_inv]
    exact (hd.mul hd).mul (Reg.const _ _)
  have h (a : Bool) : Reg n (D a (D a (u ∘ chart c))) :=
    ((hu.reg c (n+2)).deriv (Nat.lt_succ_self _) a).deriv (Nat.lt_succ_self _) a
  exact hd2.mul ((h true).add (h false))

theorem lapSphere_coeff (hu : Smooth u) :
    coefficient (lapSphere u) = lapCoeffs (coefficient u) :=
  funext (coefficient_lap hu (smooth_lapSphere hu) (isLap hu))

theorem h2_bound (hu : Smooth u) :
    H2Bound (coefficient u) (pairing (u - lapSphere u) (u - lapSphere u)) := by
  intro s
  have h : Smooth (u - lapSphere u) := hu.sub (smooth_lapSphere hu)
  refine le_trans (Finset.sum_le_sum ?_) (bessel_l2 h s)
  intro i _
  rw [coefficient_sub hu (smooth_lapSphere hu), lapSphere_coeff hu, Pi.sub_apply,
    lapCoeffs, weight]
  exact le_of_eq (by ring)

theorem energy_eq (hu : Smooth u) : energy u = h1Sq (coefficient u) := by
  have hg := green hu hu (smooth_lapSphere hu) (isLap hu true)
  rw [neg_div] at hg
  rw [energy, ← sub_neg_eq_add, ← hg, ← pairing_sub hu hu (smooth_lapSphere hu),
    parseval_product hu (show Smooth (u - lapSphere u) from hu.sub (smooth_lapSphere hu)),
    coefficient_sub hu (smooth_lapSphere hu), lapSphere_coeff hu]
  refine tsum_congr fun i => ?_
  rw [Pi.sub_apply, lapCoeffs, weight]
  ring

end Harmonic
end ProofAtlas.Nirenberg
