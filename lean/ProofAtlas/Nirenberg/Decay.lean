module

public import ProofAtlas.Nirenberg.JetEstimates
public import ProofAtlas.Nirenberg.Calculus

/-! # Decay of first derivatives in the stereographic plane -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Surface

open Samples Filter Topology

def rad (p : Plane) : ℝ := p.1^2 + p.2^2
def invert (p : Plane) : Plane := (p.1 / rad p, p.2 / rad p)

theorem den_eq (p : Plane) : den p = 1 + rad p := by unfold den rad; ring

theorem transition (p : Plane) (h : 0 < rad p) :
    chart true p = chart false (invert p) := by
  have he : den (invert p) = den p / rad p := by
    rw [den_eq, den_eq]
    simp only [invert, rad]
    unfold rad at h
    field_simp
    ring
  have := den_pos p
  apply Subtype.ext
  simp only [chart, he, pole, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
  unfold invert
  dsimp only
  refine ⟨by field_simp, by field_simp, ?_⟩
  field_simp
  linarith [den_eq p]

theorem norm_of_rad {p : Plane} {r : ℝ} (hr : 0 ≤ r) (h : rad p ≤ r^2) :
    ‖p‖ ≤ r := by
  unfold rad at h
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hr,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hr⟩

theorem invert_norm {p : Plane} (hp : 1 ≤ rad p) : ‖invert p‖ ≤ 1 := by
  apply norm_of_rad zero_le_one
  calc
    _ = 1 / rad p := by
      unfold invert rad
      dsimp only
      unfold rad at hp
      field_simp
    _ ≤ _ := by rw [one_pow]; exact (div_le_one (by linarith)).mpr hp

theorem invert_dist (p q : Plane) (hp : 0 < rad p) (hq : 0 < rad q) :
    rad (invert q - invert p) * (rad p * rad q) = rad (q-p) := by
  simp only [rad, invert, Prod.fst_sub, Prod.snd_sub]
  unfold rad at hp hq
  field_simp
  ring

theorem invert_step {p : Plane} (a : Bool) (t : ℝ)
    (hp : 2 < rad p) (ht : rad p/2 ≤ rad (step a p t)) :
    ‖invert (step a p t) - invert p‖ ≤ 2 * |t| / rad p := by
  have hp' : 0 < rad p := by linarith
  have ht' : 0 < rad (step a p t) := by linarith
  refine norm_of_rad (by positivity) ?_
  have he : rad (step a p t - p) = t^2 := by
    cases a <;> simp [rad, step]
  apply le_of_mul_le_mul_right _ (mul_pos hp' ht')
  rw [invert_dist p _ hp' ht', he, div_pow, mul_pow, sq_abs]
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg t), mul_nonneg (sq_nonneg t) ht'.le]

variable {u : Sphere → ℝ} {M : Bounds}

def localBound (M : Bounds) : ℝ :=
  M false [true] 5 + (M false [false] 5 : ℝ)

theorem local_lipschitz (hu : Smooth u) (hM : Controls M u)
    {p q : Plane} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    |u (chart false q) - u (chart false p)| ≤ ‖q-p‖ * localBound M := by
  let r : Plane := (q.1,p.2)
  have hr : ‖r‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff] at hp hq
    exact max_le hq.1 hp.2
  have hx : |q.1 - p.1| ≤ ‖q-p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have hy : |q.2 - p.2| ≤ ‖q-p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
  have hd : ‖q-p‖ ≤ 2 := by linarith [norm_sub_le q p]
  have h₁ := line_bound hu hM false [] true p (q.1-p.1) 5 (by norm_num; linarith)
  have h₂ := line_bound hu hM false [] false r (q.2-p.2) 5 (by norm_num; linarith)
  rw [show step true p (q.1-p.1) = r by simp [step, r]] at h₁
  rw [show step false r (q.2-p.2) = q by simp [step, r]] at h₂
  unfold localBound
  rw [mul_add, add_comm]
  exact (abs_sub_le _ (u (chart false r)) _).trans <| add_le_add
    (h₂.trans (mul_le_mul_of_nonneg_right hy (by positivity)))
    (h₁.trans (mul_le_mul_of_nonneg_right hx (by positivity)))


theorem derivative_large (hu : Smooth u) (hM : Controls M u)
    (a : Bool) {p : Plane} (hp : 2 < rad p) :
    |D a (u ∘ chart true) p| ≤ 2 / rad p * localBound M := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hu.hasDeriv true [] a p)
  apply le_of_tendsto h.abs
  have ht : Tendsto (fun t => rad (step a p t)) (𝓝[≠] (0:ℝ)) (𝓝 (rad p)) := by
    have hc : Continuous (fun t => rad (step a p t)) := by
      cases a <;> simp only [rad, step, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
  filter_upwards [ht.eventually_const_lt (show rad p / 2 < rad p by linarith),
    self_mem_nhdsWithin] with t h1 h2
  have hne : t ≠ 0 := h2
  have hm : 0 ≤ localBound M := by unfold localBound; positivity
  simp only [zero_add, step_zero, jet, Function.comp_apply, smul_eq_mul, abs_mul, abs_inv]
  rw [transition _ (by linarith : 0 < rad (step a p t)), transition p (by linarith)]
  have hL := local_lipschitz hu hM (invert_norm (by linarith : 1 ≤ rad p))
    (invert_norm (by linarith : 1 ≤ rad (step a p t)))
  apply le_trans (mul_le_mul_of_nonneg_left
    (hL.trans <| mul_le_mul_of_nonneg_right (invert_step a t hp h1.le) hm) (by positivity))
  have h' : |t| ≠ 0 := abs_ne_zero.mpr hne
  have hrad : 0 < rad p := by linarith
  exact le_of_eq (by field_simp)

def bound (M : Bounds) : ℝ :=
  4 * (localBound M + M true [true] 2 + M true [false] 2)

theorem gradient_decay (hu : Smooth u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Bool) (p : Plane), |D a (u ∘ chart true) p| ≤ C / den p := by
  obtain ⟨M,hM⟩ := controls_exist hu
  have hl : 0 ≤ localBound M := by unfold localBound; positivity
  refine ⟨bound M, by unfold bound; positivity, fun a p => ?_⟩
  rw [le_div_iff₀ (den_pos p)]
  rcases le_or_gt (rad p) 2 with hp | hp
  · have h : ‖p‖ ≤ (2:ℕ) := norm_of_rad (by norm_num) (by norm_num; linarith)
    have h' : |D a (u ∘ chart true) p| ≤ (M true [a] 2:ℝ) := hM true [a] 2 p h
    apply le_trans (mul_le_mul h' (show den p ≤ 3 by rw [den_eq]; linarith)
      (den_pos p).le (by positivity))
    unfold bound
    cases a <;> linarith [Nat.cast_nonneg (α := ℝ) (M true [false] 2),
      Nat.cast_nonneg (α := ℝ) (M true [true] 2)]
  · apply le_trans (mul_le_mul_of_nonneg_right (derivative_large hu hM a hp) (den_pos p).le)
    rw [mul_right_comm]
    apply le_trans (mul_le_mul_of_nonneg_right (show 2 / rad p * den p ≤ 4 by
      have hrad : 0 < rad p := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hrad, den_eq]
      linarith) hl)
    unfold bound
    linarith [Nat.cast_nonneg (α := ℝ) (M true [false] 2),
      Nat.cast_nonneg (α := ℝ) (M true [true] 2)]

end ProofAtlas.Nirenberg.Surface
