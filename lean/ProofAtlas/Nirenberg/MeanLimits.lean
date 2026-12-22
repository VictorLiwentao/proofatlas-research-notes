module

public import ProofAtlas.Nirenberg.Continuous
public import ProofAtlas.Nirenberg.WeakEquation
public import ProofAtlas.Nirenberg.UniformSynthesis

/-! # Mean-square convergence and pointwise bounds on continuous limits -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic
open Surface MeasureTheory Filter Topology

variable {u v w : Sphere → ℝ}

theorem pairing_le_of_sq_le {C : ℝ} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ s, u s ^ 2 ≤ C * v s ^ 2) :
    pairing u u ≤ C * pairing v v := by
  unfold pairing Surface.average
  rw [← mul_div_assoc, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ total_pos.le
  refine integral_mono (continuous_integrable (hu.mul hu)) ((continuous_integrable (hv.mul hv)).const_mul _) ?_
  intro q
  dsimp only
  linarith [mul_le_mul_of_nonneg_right (he (chart true q)) (area_pos q).le]

theorem pairing_triangle (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    pairing (u-w) (u-w) ≤ 2 * pairing (u-v) (u-v) + 2 * pairing (v-w) (v-w) := by
  have ht := continuous_integrable ((hu.sub hv).mul (hu.sub hv))
  have hs := continuous_integrable ((hv.sub hw).mul (hv.sub hw))
  simp only [Pi.mul_apply] at ht hs
  unfold pairing Surface.average
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (ht.const_mul _) (hs.const_mul _)]
  apply div_le_div_of_nonneg_right _ total_pos.le
  refine integral_mono (continuous_integrable ((hu.sub hw).mul (hu.sub hw)))
    ((ht.const_mul _).add (hs.const_mul _)) ?_
  intro q
  dsimp only [Pi.sub_apply]
  linarith [mul_nonneg
    (sq_nonneg (u (chart true q) - 2 * v (chart true q) + w (chart true q))) (area_pos q).le]

theorem pairing_zero (hu : Continuous u) (h : pairing u u = 0) : u = 0 := by
  have he (p : Plane) : u (chart true p) = 0 := by
    by_contra hn
    have ht := integral_pos_of_integrable_nonneg_nonzero
      (((hu.mul hu).comp (continuous_chart true)).mul continuous_area)
      (continuous_integrable (hu.mul hu)) (fun _ => mul_nonneg (mul_self_nonneg _) (area_pos _).le)
      (x := p) (mul_ne_zero (mul_ne_zero hn hn) (area_pos p).ne')
    exact (div_pos ht total_pos).ne' h
  have hr (p : Plane) (hp : p ≠ 0) : u (chart false p) = 0 := by
    have h₁ : 0 < rad p := by
      unfold rad
      by_contra! hx
      apply hp
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h₂ : rad (invert p) = 1 / rad p := by
      simp only [rad, invert]
      unfold rad at h₁
      field_simp
    have h₃ : 0 < rad (invert p) := h₂.symm ▸ (show 0 < 1 / rad p by positivity)
    have h₄ : invert (invert p) = p := by
      rw [invert, h₂]
      simp [invert, h₁.ne']
    have hh := he (invert p)
    rwa [transition _ h₃, h₄] at hh
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  cases c
  · by_cases hp : p = 0
    · subst p
      have ht := (hu.comp (continuous_chart false)).continuousAt (x := 0)
      have hu' : Tendsto (u ∘ chart false) (𝓝[≠] (0 : Plane)) (𝓝 (u (chart false 0))) :=
        ht.continuousWithinAt
      refine tendsto_nhds_unique hu' (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (hr q hq).symm
    · exact hr p hp
  · exact he p

theorem coefficient_injective (hu : Smooth u) (hv : Smooth v) (he : coefficient u = coefficient v) :
    u = v := by
  apply sub_eq_zero.mp
  apply pairing_zero (hu.continuous.sub hv.continuous)
  rw [parseval (show Smooth (u-v) from hu.sub hv), coefficient_sub hu hv, he, sub_self]
  simp

theorem continuous_coefficient_le (hu : Continuous u) (i : Mode) :
    coefficient u i ^ 2 ≤ pairing u u := by
  let r := coefficient u i
  have h := pairing_nonneg (u - r • Yhat i)
  have hc : Continuous (r • Yhat i) := continuous_const.smul (smooth_Yhat i).continuous
  rw [continuous_pairing_diff hu hc, pairing_comm (r • Yhat i) u, pairing_smul u, pairing_comm u (Yhat i),
    pairing_smul (r • Yhat i), pairing_comm (r • Yhat i) (Yhat i), pairing_smul, pairing_Yhat, ite_eq_left rfl] at h
  unfold r at h
  unfold coefficient at h ⊢
  linarith

theorem mean_of_uniform {z : ℕ → Sphere → ℝ} (hz : ∀ n, Continuous (z n)) (hu : Continuous u)
    (ht : TendstoUniformly z u atTop) :
    Tendsto (fun n => pairing (z n-u) (z n-u)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp ht (Real.sqrt (ε/2)) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine continuous_pairing_le ((hz n).sub hu) ((hz n).sub hu) (fun s => ?_)
  have hh := hn s
  rw [Real.dist_eq, abs_sub_comm] at hh
  rw [← sq, abs_of_nonneg (sq_nonneg _), Pi.sub_apply]
  simpa only [sq_abs, Real.sq_sqrt (show 0 ≤ ε/2 by positivity)] using
    pow_le_pow_left₀ (abs_nonneg _) hh.le 2

theorem mean_of_coord {z : ℕ → Sphere → ℝ} {f : Coeff} {E : ℝ}
    (hz : ∀ n, Smooth (z n)) (hu : Continuous u)
    (hh : ∀ n, H1Bound (coefficient (z n)) E) (ht : Tendsto (fun n => coefficient (z n)) atTop (𝓝 f))
    (hs : TendstoUniformly (fun n => synth n f) u atTop) :
    Tendsto (fun n => pairing (z n-u) (z n-u)) atTop (𝓝 0) := by
  have hf := H1Bound.limit hh ht
  have hp (n : ℕ) : H1Bound (proj n f) E := by
    intro s
    refine le_trans (Finset.sum_le_sum ?_) (hf s)
    intro i _
    apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
    unfold proj
    split <;> simp [sq_nonneg]
  have hc : Tendsto (fun n => proj n f) atTop (𝓝 f) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i.1] with n hn
    simp [proj,hn]
  have he := H1Bound.strong (fun n => (hh n).sub (hp n)) (ht.sub hc)
  have hd : Tendsto (fun n => pairing (z n - synth n f) (z n - synth n f)) atTop (𝓝 0) := by
    refine he.congr fun n => ?_
    rw [parseval (show Smooth (z n - synth n f) from (hz n).sub (smooth_synth _ _)),
      coefficient_sub (hz n) (smooth_synth _ _), coefficient_synth, sub_self]
    simp only [Pi.zero_apply, sub_zero]
  have ha := mean_of_uniform (fun n => (smooth_synth n f).continuous) hu hs
  have hb := (hd.const_mul 2).add (ha.const_mul 2)
  rw [mul_zero, add_zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun n => pairing_nonneg _)
    (fun n => pairing_triangle (hz n).continuous (smooth_synth n f).continuous hu)

end ProofAtlas.Nirenberg.Harmonic
