module

public import ProofAtlas.Nirenberg.Derivatives
public import ProofAtlas.Nirenberg.Projection

/-!
# Uniform convergence of degree truncations

A Cauchy estimate in the weighted coefficient norm of order two gives
uniform convergence of spherical polynomials. We also retain the Cauchy
estimate in higher orders for differentiating the limit.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Sobolev

open Filter Topology

variable {a : Coeff} {C : ℝ} {n m : ℕ} {u : ℕ → Sphere → ℝ}

def CauchyAt (k : ℕ) (u : ℕ → Sphere → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m, n ≤ m → normSq k m (u m - u n) < ε

theorem normSq_synth_sub (a : Coeff) (k : ℕ) (hn : n ≤ m) :
    normSq k m (synth m a - synth n a) =
      (∑ i ∈ modes m, weight i ^ k * (a i)^2) - ∑ i ∈ modes n, weight i ^ k * (a i)^2 := by
  have hs : modes n ⊆ modes m :=
    fun _ hi => mem_modes.mpr ((mem_modes.mp hi).trans hn)
  unfold normSq
  rw [coefficient_sub (smooth_synth _ _) (smooth_synth _ _), coefficient_synth, coefficient_synth,
    ← Finset.sum_sdiff hs (f := fun i => weight i ^ k * (a i)^2), add_sub_cancel_right]
  symm
  refine (Finset.sum_congr (s₁ := modes m \ modes n) rfl ?_).trans
    (Finset.sum_subset (Finset.sdiff_subset) ?_)
  · intro i hi
    obtain ⟨him,hin⟩ := Finset.mem_sdiff.mp hi
    simp only [Pi.sub_apply, proj, ite_eq_left him, ite_eq_right hin, sub_zero]
  · intro i hi hin
    have he : i ∈ modes n := by
      by_contra h
      exact hin (Finset.mem_sdiff.mpr ⟨hi,h⟩)
    simp [proj,hi,he]

theorem cauchy_synth {k : ℕ} (ha : ∀ s : Finset Mode, ∑ i ∈ s, weight i ^ k * (a i)^2 ≤ C) :
    CauchyAt k (fun n => synth n a) := by
  let b := fun i => weight i ^ k * (a i)^2
  have hb (i) : 0 ≤ b i := mul_nonneg (pow_nonneg (weight_pos i).le _) (sq_nonneg _)
  have hs : Summable b := summable_of_sum_le hb ha
  have ht : Tendsto (fun n => ∑ i ∈ modes n, b i) atTop (𝓝 (∑' i, b i)) :=
    hs.hasSum.comp modes_exhaust
  intro ε hε
  filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn m hnm
  rw [normSq_synth_sub a k hnm]
  change (∑ i ∈ modes m, b i) - (∑ i ∈ modes n, b i) < ε
  linarith [hs.sum_le_tsum (modes m) (fun i _ => hb i)]

theorem CauchyAt.uniform (hu : CauchyAt 2 u) (hp : ∀ n, u n ∈ space n) :
    ∃ f : Sphere → ℝ, Continuous f ∧ TendstoUniformly u f atTop := by
  have hc (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ m ≥ n, ∀ s, dist (u m s) (u n s) < ε := by
    filter_upwards [hu (ε^2 / 256) (by positivity)] with n hn m hm s
    have h := linfty ((space m).sub_mem (hp m) (space_mono hm (hp n))) s
    rw [Real.dist_eq]
    rw [Pi.sub_apply] at h
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [sq_abs]; linarith [hn m hm])
  have hf (s : Sphere) : CauchySeq (fun n => u n s) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hc ε hε).exists
    exact ⟨n, fun m hm => hn m hm s⟩
  choose f hlim using fun s => cauchySeq_tendsto_of_complete (hf s)
  have huni : TendstoUniformly u f atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hc (ε/2) (half_pos hε)] with n hn s
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    exact le_of_tendsto ((hlim s).dist tendsto_const_nhds)
      ((eventually_ge_atTop n).mono fun m hm => (hn m hm s).le)
  exact ⟨f, huni.continuous (Eventually.of_forall fun n =>
    (smooth_mem (hp n)).continuous).frequently, huni⟩

theorem uniform_limit (ha : H2Bound a C) :
    ∃ f : Sphere → ℝ, Continuous f ∧ TendstoUniformly (fun n => synth n a) f atTop :=
  (cauchy_synth ha).uniform (fun _ => synth_mem _ _)

end ProofAtlas.Nirenberg.Harmonic.Sobolev
