module

public import ProofAtlas.Nirenberg.Extrema

/-!
# Compactness through local bounds on iterated partial derivatives

This auxiliary argument uses all jet orders. It gives finite consistency tests
for the geometric equation. The H⁻¹ closure claim in §2 is a separate question.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Samples
open Set Filter Topology

abbrev Bounds := Bool → List Bool → ℕ → ℕ

def Controls (M : Bounds) (v : Sphere → ℝ) : Prop :=
  ∀ c w (r : ℕ) (p : Plane), ‖p‖ ≤ (r:ℝ) → |jet (v ∘ chart c) w p| ≤ M c w r

theorem controls_exist {v : Sphere → ℝ} (hv : Smooth v) : ∃ M, Controls M v := by
  have h (c : Bool) (w : List Bool) (r : ℕ) :
      ∃ m : ℕ, ∀ p : Plane, ‖p‖ ≤ (r:ℝ) → |jet (v ∘ chart c) w p| ≤ (m:ℝ) := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) (r:ℝ)).exists_bound_of_continuousOn
      (hv c w).1.continuousOn
    obtain ⟨m,hm⟩ := exists_nat_gt C
    refine ⟨m, fun p hp => ?_⟩
    simpa only [Real.norm_eq_abs] using
      (hC p (by simpa [Metric.mem_closedBall] using hp)).trans hm.le
  choose M hM using h
  exact ⟨M,hM⟩

theorem step_norm (a : Bool) (p : Plane) (t : ℝ) :
    ‖step a p t‖ ≤ ‖p‖ + |t| := by
  have h1 := le_max_left |p.1| |p.2|
  have h2 := le_max_right |p.1| |p.2|
  cases a <;> simp [step, Prod.norm_def, Real.norm_eq_abs] <;>
    constructor <;> linarith [abs_add_le p.1 t, abs_add_le p.2 t, abs_nonneg t]

theorem line_mvt {v : Sphere → ℝ} (hv : Smooth v) (c : Bool) (w : List Bool)
    (a : Bool) (p : Plane) (t : ℝ) :
    ∃ h, |h| ≤ |t| ∧ jet (v ∘ chart c) w (step a p t) - jet (v ∘ chart c) w p =
      t * jet (v ∘ chart c) (a::w) (step a p h) := by
  let f := jet (v ∘ chart c) w
  let g := fun x => f (step a p x)
  have hf : Reg 0 f := by
    refine Reg.of_derivs (hv c w).1 (hv c w).2 ?_
    intro m hm
    omega
  have hg : Differentiable ℝ g := hf.line_diff a p
  have h0 : g 0 = f p := by simp [g]
  have hd (h : ℝ) : deriv g h = jet (v ∘ chart c) (a::w) (step a p h) :=
    deriv_step f a p h
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨h,⟨ha,hb⟩,he⟩ := exists_deriv_eq_slope g ht
      hg.continuous.continuousOn hg.differentiableOn
    refine ⟨h, by simpa [abs_of_neg hb, abs_of_neg ht] using ha.le, ?_⟩
    rw [← hd, he, h0]
    change g t - f p = _
    field_simp
    ring
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨h,⟨ha,hb⟩,he⟩ := exists_deriv_eq_slope g ht
      hg.continuous.continuousOn hg.differentiableOn
    refine ⟨h, by simpa [abs_of_pos ha, abs_of_pos ht] using hb.le, ?_⟩
    rw [← hd, he, h0, sub_zero]
    change g t - f p = _
    field_simp

theorem line_bound {v : Sphere → ℝ} (hv : Smooth v) {M : Bounds} (hM : Controls M v)
    (c : Bool) (w : List Bool) (a : Bool) (p : Plane) (t : ℝ) (r : ℕ)
    (hr : ‖p‖ + |t| ≤ r) :
    |jet (v ∘ chart c) w (step a p t) - jet (v ∘ chart c) w p| ≤
      |t| * (M c (a::w) r : ℝ) := by
  obtain ⟨h,hh,he⟩ := line_mvt hv c w a p t
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM c _ r _ ((step_norm a p h).trans (by linarith))) (abs_nonneg _)

theorem taylor_bound {v : Sphere → ℝ} (hv : Smooth v) {M : Bounds} (hM : Controls M v)
    (c : Bool) (w : List Bool) (a : Bool) (p : Plane) (t : ℝ) (r : ℕ)
    (hr : ‖p‖ + |t| ≤ r) :
    |jet (v ∘ chart c) w (step a p t) - jet (v ∘ chart c) w p -
      t * jet (v ∘ chart c) (a::w) p| ≤ |t| * (|t| * (M c (a::a::w) r : ℝ)) := by
  obtain ⟨h,hh,he⟩ := line_mvt hv c w a p t
  rw [he, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (line_bound hv hM c (a::w) a p h r (by linarith)).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))

theorem continuous_of_lines {f : Plane → ℝ} {M : Bool → ℕ → ℕ}
    (hf : ∀ (a : Bool) (p : Plane) (t : ℝ) (r : ℕ), ‖p‖ + |t| ≤ r →
      |f (step a p t) - f p| ≤ |t| * (M a r : ℝ)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (‖p‖ + 2)
  let C : ℝ := M true r + (M false r : ℝ) + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨min 1 (ε/C), by positivity, ?_⟩
  intro q hq
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hq
  let x := q.1 - p.1
  let y := q.2 - p.2
  have hx : |x| ≤ dist q p := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hy : |y| ≤ dist q p := by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
  let z := step true p x
  have hz : ‖z‖ ≤ ‖p‖ + |x| := step_norm _ _ _
  have e : step false z y = q := by simp [z, x, y, step]
  have hx' := hf true p x r (by linarith)
  have hy' := hf false z y r (by linarith)
  rw [e] at hy'
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (abs_sub_le _ (f z) _)
  apply lt_of_le_of_lt (add_le_add hy' hx')
  apply lt_of_le_of_lt _ ((lt_div_iff₀ hC).mp h2)
  unfold C
  nlinarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) (M true r)),
    mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) (M false r)), dist_nonneg (x:=q) (y:=p)]

theorem deriv_of_taylor {f : Plane → ℝ} {a : Bool} {p : Plane} {d : ℝ} {M : ℕ → ℕ}
    (hf : ∀ (t : ℝ) (r : ℕ), ‖p‖ + |t| ≤ r →
      |f (step a p t) - f p - t*d| ≤ |t| * (|t| * (M r : ℝ))) :
    HasDerivAt (fun t => f (step a p t)) d 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (‖p‖ + 1)
  refine ⟨min 1 (ε/(M r + (1:ℝ))), by positivity, ?_⟩
  intro t ht h
  rw [Real.dist_eq, sub_zero, lt_min_iff] at h
  have ht' : t ≠ 0 := ht
  rw [Real.dist_eq, zero_add, step_zero, smul_eq_mul]
  apply lt_of_mul_lt_mul_left _ (abs_nonneg t)
  rw [← abs_mul, mul_sub, mul_inv_cancel_left₀ ht']
  exact (hf t r (by linarith [h.1])).trans_lt (mul_lt_mul_of_pos_left
    (by linarith [(lt_div_iff₀ (by positivity : (0:ℝ) < M r + (1:ℝ))).mp h.2, abs_nonneg t])
    (abs_pos.mpr ht'))

end ProofAtlas.Nirenberg.Samples
