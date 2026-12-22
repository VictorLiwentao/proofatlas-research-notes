module

public import ProofAtlas.Nirenberg.Sobolev
public import ProofAtlas.Nirenberg.Inversion

/-!
# Uniformly bounded mean-square approximants on the sphere

The projection of a smooth function has a common sup bound. The L²
convergence of such sequences is stable under products. We will apply
this both to a smooth w and to its Laplacian.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic
open Surface Filter Topology MeasureTheory

def truncation (u : Sphere → ℝ) (n : ℕ) := synth n (coefficient u)

structure Approximates (u : ℕ → Sphere → ℝ) (f : Sphere → ℝ) : Prop where
  smooth : ∀ n, Smooth (u n)
  target : Smooth f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n s, (u n s)^2 ≤ C
  meanSq : Tendsto (fun n => pairing (u n - f) (u n - f)) atTop (𝓝 0)

variable {f g : Sphere → ℝ} {u v : ℕ → Sphere → ℝ}

theorem pairing_truncation (hf : Smooth f) (n : ℕ) :
    pairing (truncation f n - f) (truncation f n - f) =
      pairing f f - ∑ i ∈ modes n, coefficient f i ^ 2 := by
  have h := synth_mem n (coefficient f)
  have h1 : pairing (truncation f n) f = ∑ i ∈ modes n, coefficient f i ^ 2 := by
    rw [truncation, pairing_fin h hf, coefficient_synth]
    exact Finset.sum_congr rfl fun i hi => by simp only [proj, ite_eq_left hi, sq]
  have h2 : pairing (truncation f n) (truncation f n) = ∑ i ∈ modes n, coefficient f i ^ 2 := by
    rw [truncation, pairing_fin h (smooth_mem h), coefficient_synth]
    exact Finset.sum_congr rfl fun i hi => by simp only [proj, ite_eq_left hi, sq]
  rw [pairing_difference (show Smooth (truncation f n) from smooth_mem h) hf,
    pairing_comm f (truncation f n), h1, h2]
  ring

theorem truncation_approximates (hf : Smooth f) : Approximates (truncation f) f := by
  refine ⟨fun n => smooth_synth n _, hf, ?_, ?_⟩
  · have hb := h2_bound hf
    exact ⟨256 * pairing (f - lapSphere f) (f - lapSphere f),
      mul_nonneg (by norm_num) hb.nonneg, fun n s =>
      (Sobolev.linfty (synth_mem n _) s).trans (mul_le_mul_of_nonneg_left
        (by unfold Sobolev.normSq; rw [coefficient_synth]; exact hb.proj n _) (by norm_num))⟩
  · have h : Tendsto (fun s : Finset Mode => ∑ i ∈ s, coefficient f i ^ 2) atTop
        (𝓝 (pairing f f)) := by
      rw [parseval hf]
      exact (bessel_l2 hf).summable.hasSum
    have ht := (h.comp modes_exhaust).const_sub (pairing f f)
    rw [sub_self] at ht
    exact ht.congr fun n => (pairing_truncation hf n).symm

theorem lap_truncation (hf : Smooth f) (n : ℕ) :
    lapSphere (truncation f n) = truncation (lapSphere f) n := by
  rw [truncation, truncation, lapSphere_coeff hf]
  exact (isLap (smooth_synth n (coefficient f))).unique (lap_synth n _)

theorem pairing_nonneg (u : Sphere → ℝ) : 0 ≤ pairing u u :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (mul_self_nonneg _) (area_pos _).le) total_pos.le

theorem pairing_cauchy (hf : Smooth f) (hg : Smooth g) :
    pairing f g ^ 2 ≤ pairing f f * pairing g g := by
  have h : Tendsto (fun s : Finset Mode => ∑ i ∈ s, coefficient f i * coefficient g i)
      atTop (𝓝 (pairing f g)) := by
    rw [parseval_product hf hg]
    exact (pair_summable (bessel_dual hf) (bessel hg)).hasSum
  refine le_of_tendsto (h.pow 2) (Eventually.of_forall fun s => ?_)
  exact (Finset.sum_mul_sq_le_sq_mul_sq s (coefficient f) (coefficient g)).trans
    (mul_le_mul (bessel_l2 hf s) (bessel_l2 hg s)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pairing_nonneg _))

theorem Approximates.coeff (hu : Approximates u f) (i : Mode) :
    Tendsto (fun n => coefficient (u n) i) atTop (𝓝 (coefficient f i)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := hu.meanSq.sqrt
  rw [Real.sqrt_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) ?_
  intro n
  dsimp only
  rw [Real.dist_eq, ← Pi.sub_apply, ← coefficient_sub (hu.smooth n) hu.target]
  apply (Real.le_sqrt (abs_nonneg _) (pairing_nonneg _)).mpr
  rw [sq_abs]
  simpa using bessel_l2 (show Smooth (u n - f) from (hu.smooth n).sub hu.target) {i}

theorem pairing_mul_bound (hf : Smooth f) (hg : Smooth g)
    {C : ℝ} (hc : ∀ s, f s ^ 2 ≤ C) :
    pairing (f*g) (f*g) ≤ C * pairing g g := by
  have h : Smooth (f*g) := hf.mul hg
  unfold pairing Surface.average
  rw [← mul_div_assoc, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ total_pos.le
  refine integral_mono (surface_integrable (h.mul h))
    ((surface_integrable (hg.mul hg)).const_mul _) ?_
  intro q
  dsimp only [Pi.mul_apply]
  have hm := mul_le_mul_of_nonneg_right (hc (chart true q))
    (mul_nonneg (mul_self_nonneg (g (chart true q))) (area_pos q).le)
  linarith

theorem pairing_add_bound (hf : Smooth f) (hg : Smooth g) :
    pairing (f+g) (f+g) ≤ 2 * pairing f f + 2 * pairing g g := by
  have h := pairing_nonneg (f-g)
  have hs : Smooth (f+g) := hf.add hg
  rw [pairing_difference hf hg] at h
  rw [pairing_add hs hf hg, pairing_comm (f+g) f, pairing_comm (f+g) g,
    pairing_add hf hf hg, pairing_add hg hf hg, pairing_comm f g]
  linarith

theorem Approximates.mul (hu : Approximates u f) (hv : Approximates v g) :
    Approximates (fun n => u n * v n) (f*g) := by
  obtain ⟨C,hC,hc⟩ := hu.bound
  obtain ⟨D,hD,hd⟩ := hv.bound
  refine ⟨fun n => (hu.smooth n).mul (hv.smooth n), hu.target.mul hv.target,
    ⟨C*D, mul_nonneg hC hD, fun n s => ?_⟩, ?_⟩
  · rw [Pi.mul_apply, mul_pow]
    exact mul_le_mul (hc n s) (hd n s) (sq_nonneg _) hC
  obtain ⟨A,hA,ha⟩ := bound_function hv.target
  have he := ((hv.meanSq.const_mul C).const_mul 2).add ((hu.meanSq.const_mul (A^2)).const_mul 2)
  simp only [mul_zero, add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => pairing_nonneg _) ?_
  intro n
  have hu' : Smooth (u n - f) := (hu.smooth n).sub hu.target
  have hv' : Smooth (v n - g) := (hv.smooth n).sub hv.target
  have ha' (s : Sphere) : g s ^ 2 ≤ A ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha s) 2
  dsimp only
  rw [show u n * v n - f * g = u n * (v n - g) + g * (u n - f) by ring]
  refine (pairing_add_bound (f := u n * (v n - g)) (g := g * (u n - f))
    ((hu.smooth n).mul hv') (hv.target.mul hu')).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (pairing_mul_bound (hu.smooth n) hv' (hc n)) (by norm_num))
    (mul_le_mul_of_nonneg_left (pairing_mul_bound hv.target hu' ha') (by norm_num))

end ProofAtlas.Nirenberg.Harmonic
