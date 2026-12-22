module

public import ProofAtlas.Nirenberg.MeanLimits

/-!
# Passing to the nonlinear curvature equation in every harmonic mode

The limiting u is continuous by its H² bound. The common upper bound on uⱼ
passes to u by testing the positive part of its excess. The exponential
is Lipschitz on this half-line and the logarithms converge in L².
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg
open Surface Harmonic Filter Topology

namespace Harmonic

variable {u z : ℕ → Sphere → ℝ} {v w : Sphere → ℝ} {b : ℝ}

theorem floor_of_mean (hu : ∀ n, Continuous (u n)) (hv : Continuous v)
    (ht : Tendsto (fun n => pairing (u n-v) (u n-v)) atTop (𝓝 0))
    (hb : 0 < b) (hf : ∀ᶠ n in atTop, ∀ s, b ≤ reciprocal (u n) s) (s : Sphere) :
    b ≤ reciprocal v s := by
  let d := fun x => max (Real.log b + v x) 0
  have hc : Continuous d := (continuous_const.add hv).max continuous_const
  have h₁ : pairing d d ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [hf] with n hn
    have he (x : Sphere) : d x ^ 2 ≤ 1 * (u n x - v x)^2 := by
      have h := Real.log_le_log hb (hn x)
      rw [reciprocal,Real.log_exp] at h
      rw [one_mul, sq_le_sq, abs_of_nonneg (le_max_right _ _ : 0 ≤ d x)]
      exact max_le (by linarith [neg_le_abs (u n x - v x)]) (abs_nonneg _)
    simpa only [one_mul] using pairing_le_of_sq_le (C := 1) hc ((hu n).sub hv) he
  have hd := pairing_zero hc (le_antisymm h₁ (pairing_nonneg _))
  have hh := congrFun hd s
  change max (Real.log b + v s) 0 = 0 at hh
  rw [reciprocal, ← Real.log_le_log_iff hb (Real.exp_pos _), Real.log_exp]
  linarith [le_max_left (Real.log b + v s) 0]

theorem ratio_lipschitz {x y A : ℝ} (hx : Real.exp (2*x) ≤ A) (hy : Real.exp (2*y) ≤ A) :
    |Real.exp (2*x) - Real.exp (2*y)| ≤ (2*A) * |x-y| := by
  have aux (a b : ℝ) (ha : Real.exp (2*a) ≤ A) :
      Real.exp (2*a) - Real.exp (2*b) ≤ (2*A) * |a-b| := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*b - 2*a))
      (Real.exp_pos (2*a)).le
    rw [Real.exp_sub, div_mul_cancel₀ _ (Real.exp_pos _).ne'] at h
    have h' := mul_le_mul (le_abs_self (a-b)) ha (Real.exp_pos _).le (abs_nonneg _)
    linarith
  have h := aux y x hy
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith, aux x y hx⟩

theorem mean_of_domination (hu : ∀ n, Continuous (u n)) (hv : Continuous v)
    (ht : Tendsto (fun n => pairing (u n-v) (u n-v)) atTop (𝓝 0))
    (hz : ∀ n, Continuous (z n)) (hw : Continuous w) {C : ℝ}
    (hc : ∀ n s, |z n s - w s| ≤ C * |u n s - v s|) :
    Tendsto (fun n => pairing (z n-w) (z n-w)) atTop (𝓝 0) := by
  have he := ht.const_mul (C^2)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => pairing_nonneg _) (fun n => ?_)
  refine pairing_le_of_sq_le ((hz n).sub hw) ((hu n).sub hv) (fun s => ?_)
  simpa only [mul_pow, sq_abs, Pi.sub_apply] using
    pow_le_pow_left₀ (abs_nonneg _) (hc n s) 2

theorem coefficient_of_mean (hu : ∀ n, Continuous (u n)) (hv : Continuous v)
    (ht : Tendsto (fun n => pairing (u n-v) (u n-v)) atTop (𝓝 0)) (i : Mode) :
    Tendsto (fun n => coefficient (u n) i) atTop (𝓝 (coefficient v i)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := ht.sqrt
  rw [Real.sqrt_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => dist_nonneg) ?_
  intro n
  dsimp only
  rw [Real.dist_eq, coefficient, coefficient, ← continuous_pairing_sub (smooth_Yhat i).continuous
    (hu n) hv]
  apply (Real.le_sqrt (abs_nonneg _) (pairing_nonneg _)).mpr
  rw [sq_abs]
  exact continuous_coefficient_le ((hu n).sub hv) i

end Harmonic

/-- The intermediate conclusion for the convergent subsequence before
bootstrapping smoothness. -/
structure ContinuousLimit (K : Sphere → ℝ) (u : ℕ → Sphere → ℝ) (v : Sphere → ℝ) : Prop where
  continuous : Continuous v
  h2 : ∃ C, H2Bound (coefficient v) C
  uniform : TendstoUniformly (truncation v) v atTop
  equation : ∀ i, coefficient (K * areaRatio v) i = coefficient 1 i + eigen i * coefficient v i
  coord : Tendsto (fun n => coefficient (u n)) atTop (𝓝 (coefficient v))
  logMean : Tendsto (fun n => pairing (u n - v) (u n - v)) atTop (𝓝 0)
  ratioMean : Tendsto (fun n => pairing (areaRatio (u n) - areaRatio v)
    (areaRatio (u n) - areaRatio v)) atTop (𝓝 0)

namespace Family
variable {K : Sphere → ℝ} {F u : ℕ → Sphere → ℝ} {b : ℝ}

theorem continuous_limit (h : Family K F u b) :
    ∃ φ : ℕ → ℕ, ∃ v, StrictMono φ ∧ ContinuousLimit K (u ∘ φ) v := by
  obtain ⟨f,φ,E,hφ,_,hf,ht,_⟩ := h.log_rellich
  have hh := h.subseq hφ
  obtain ⟨C,h₂⟩ := hh.h2_limit ht
  obtain ⟨v,hv,hs⟩ := Sobolev.uniform_limit h₂
  have hc := coefficient_uniform_synth hv hs
  subst f
  have hu := fun n => (h.log_smooth (φ n)).continuous
  have hl := mean_of_coord (fun n => h.log_smooth (φ n)) hv (fun n => hf (φ n)) ht hs
  have hb := floor_of_mean hu hv hl h.pos (Eventually.of_forall (fun n => h.floor (φ n)))
  have hp : Continuous (areaRatio v) := (continuous_const.mul hv).rexp
  have hr := mean_of_domination hu hv hl (fun n => (hh.ratio_smooth n).continuous)
    hp (C := 2*(1/b^2)) (fun n s => ratio_lipschitz (hh.ratio_bound n s) (areaRatio_le h.pos hb s))
  refine ⟨φ,v,hφ,hv,⟨C,h₂⟩,hs,?_,ht,hl,hr⟩
  obtain ⟨B,_,hB⟩ := bound_function h.target
  have hK := h.target.continuous
  have hk := mean_of_domination (fun n => (hh.ratio_smooth n).continuous) hp hr
    (fun n => hK.mul (hh.ratio_smooth n).continuous) (hK.mul hp) (C := B) (fun n s => by
      rw [Pi.mul_apply, Pi.mul_apply, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB s) (abs_nonneg _))
  intro i
  exact tendsto_nhds_unique (coefficient_of_mean
    (fun n => hK.mul (hh.ratio_smooth n).continuous) (hK.mul hp) hk i) (hh.mode_limit ht i)

end Family
end ProofAtlas.Nirenberg
