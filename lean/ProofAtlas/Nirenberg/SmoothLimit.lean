module

public import ProofAtlas.Nirenberg.RotationFrame
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Smoothness from spectral estimates at every order

Uniform convergence of the rotations gives convergence of the coordinate
derivatives on compact intervals. We differentiate the limit on each
coordinate line, then repeat the argument for the rotated sequences.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Sobolev

open Set Filter Topology

variable {U : ℕ → Sphere → ℝ} {f : Sphere → ℝ}

private theorem uniform_term (h : TendstoUniformly U f atTop) {b : Plane → ℝ}
    (hb : Continuous b) (c a : Bool) (p : Plane) :
    TendstoUniformlyOn (fun j (t : ℝ) => b (step a p t) * U j (chart c (step a p t)))
      (fun t => b (step a p t) * f (chart c (step a p t))) atTop (Ioo (-1) 1) := by
  have hstep : Continuous (step a p) := by
    cases a
    · exact continuous_const.prodMk (continuous_const.add continuous_id)
    · exact (continuous_const.add continuous_id).prodMk continuous_const
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hb.comp hstep).continuousOn
  have hc : 0 < |C| + 1 := by positivity
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε / (|C|+1)) (div_pos hε hc)] with j hj t ht
  have h₁ : |b (step a p t)| ≤ |C|+1 := by
    have e := hC t ⟨ht.1.le,ht.2.le⟩
    rw [Real.norm_eq_abs, Function.comp_apply] at e
    exact e.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have h₂ := hj (chart c (step a p t))
  rw [Real.dist_eq, lt_div_iff₀ hc, mul_comm] at h₂
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans_lt h₂

private def assemble (g₁ g₂ g₃ : Sphere → ℝ) (c a : Bool) (p : Plane) :=
  frame x y c a p * g₁ (chart c p) + frame x z c a p * g₂ (chart c p) +
  frame y z c a p * g₃ (chart c p)

private theorem limit_derivative (h : AllCauchy U)
    (hf : ∀ s, Tendsto (fun j => U j s) atTop (𝓝 (f s)))
    {g₁ g₂ g₃ : Sphere → ℝ}
    (h₁ : TendstoUniformly (fun j => rot x y (U j)) g₁ atTop)
    (h₂ : TendstoUniformly (fun j => rot x z (U j)) g₂ atTop)
    (h₃ : TendstoUniformly (fun j => rot y z (U j)) g₃ atTop)
    (c a : Bool) (p : Plane) :
    HasDerivAt (fun t => (f ∘ chart c) (step a p t)) (assemble g₁ g₂ g₃ c a p) 0 := by
  have hlim : TendstoUniformlyOn (fun j t => D a (U j ∘ chart c) (step a p t))
      (fun t => assemble g₁ g₂ g₃ c a (step a p t)) atTop (Ioo (-1) 1) := by
    simp_rw [D_frame (h.mem _)]
    exact ((uniform_term h₁ (reg_frame rotation_xy c a 0).cont c a p).add
      (uniform_term h₂ (reg_frame rotation_xz c a 0).cont c a p)).add
      (uniform_term h₃ (reg_frame rotation_yz c a 0).cont c a p)
  have hd (j) (t : ℝ) :
      HasDerivAt (fun r => (U j ∘ chart c) (step a p r)) (D a (U j ∘ chart c) (step a p t)) t := by
    rw [← deriv_step]
    exact (((smooth_mem (h.mem j)).reg c 0).line_diff a p t).hasDerivAt
  have he := hasDerivAt_of_tendstoUniformlyOn (f := fun j t => (U j ∘ chart c) (step a p t))
    (g := fun t => (f ∘ chart c) (step a p t)) isOpen_Ioo hlim
    (Eventually.of_forall fun j t _ => hd j t) (fun t _ => hf _)
    (by norm_num : (0:ℝ) ∈ Ioo (-1) 1)
  simpa only [step_zero] using he

theorem AllCauchy.reg (h : AllCauchy U) (hf : ∀ s, Tendsto (fun j => U j s) atTop (𝓝 (f s)))
    (c : Bool) (m : ℕ) : Reg m (f ∘ chart c) := by
  induction m using Nat.strong_induction_on generalizing U f with
  | h m ih =>
    obtain ⟨g, hg, hlim⟩ := h.limit
    have hfg : f = g := funext fun s => tendsto_nhds_unique (hf s) (hlim.tendsto_at s)
    have hc : Continuous f := hfg.symm ▸ hg
    obtain ⟨g₁, _, h₁⟩ := h.xy.limit
    obtain ⟨g₂, _, h₂⟩ := h.xz.limit
    obtain ⟨g₃, _, h₃⟩ := h.yz.limit
    have hd := limit_derivative h hf h₁ h₂ h₃ c
    refine Reg.of_derivs (hc.comp (continuous_chart c))
      (fun a p => (hd a p).differentiableAt) ?_
    intro n hn a
    have he : D a (f ∘ chart c) = assemble g₁ g₂ g₃ c a :=
      funext fun p => (hd a p).deriv
    rw [he]
    exact (((reg_frame rotation_xy c a n).mul (ih n hn h.xy h₁.tendsto_at)).add
      ((reg_frame rotation_xz c a n).mul (ih n hn h.xz h₂.tendsto_at))).add
      ((reg_frame rotation_yz c a n).mul (ih n hn h.yz h₃.tendsto_at))

theorem AllCauchy.smooth (h : AllCauchy U)
    (hf : ∀ s, Tendsto (fun j => U j s) atTop (𝓝 (f s))) : Smooth f :=
  (smooth_iff_reg f).mpr (h.reg hf)

/-- A pointwise harmonic synthesis with finite Sobolev norms at every
integer order is smooth in both stereographic coordinates. -/
theorem smooth_of_all_orders {a : Coeff}
    (ha : ∀ k : ℕ, ∃ C : ℝ, ∀ s : Finset Mode, ∑ i ∈ s, weight i ^ k * (a i)^2 ≤ C)
    (hf : ∀ s, Tendsto (fun n => synth n a s) atTop (𝓝 (f s))) : Smooth f := by
  have h : AllCauchy (fun n => synth n a) :=
    ⟨fun n => synth_mem n a, fun k => cauchy_synth (ha k).choose_spec⟩
  exact h.smooth hf

end ProofAtlas.Nirenberg.Harmonic.Sobolev
