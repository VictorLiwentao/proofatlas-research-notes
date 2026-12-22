module

public import ProofAtlas.Nirenberg.WeakEquation

/-!
# Strong convergence in Proposition 2.2

The logarithmic equation tested on the logarithm gives convergence of
the Dirichlet energies. This yields strong convergence from convergence
of the harmonic coefficients.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Family

open Surface Harmonic Filter Topology

variable {K v : Sphere → ℝ} {F u : ℕ → Sphere → ℝ} {b : ℝ}

private theorem test_tendsto (hu : ∀ n, Smooth (u n)) (hv : Smooth v)
    (hd : Tendsto (fun n => pairing (u n - v) (u n - v)) atTop (𝓝 0))
    {g : Sphere → ℝ} (hg : Smooth g) :
    Tendsto (fun n => pairing g (u n)) atTop (𝓝 (pairing g v)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hs := (hd.const_mul (pairing g g)).sqrt
  rw [mul_zero, Real.sqrt_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => dist_nonneg) fun n => ?_
  dsimp only
  rw [Real.dist_eq, ← pairing_sub hg (hu n) hv]
  have hp := pairing_cauchy hg (show Smooth (u n-v) from (hu n).sub hv)
  exact abs_le_of_sq_le_sq (hp.trans_eq (Real.sq_sqrt ((sq_nonneg _).trans hp)).symm)
    (Real.sqrt_nonneg _)

private theorem uarea_mean (h : Family K F u b) (hv : Smooth v)
    (hd : Tendsto (fun n => pairing (u n - v) (u n - v)) atTop (𝓝 0))
    (hp : Tendsto (fun n => pairing (areaRatio (u n) - areaRatio v)
      (areaRatio (u n) - areaRatio v)) atTop (𝓝 0)) :
    Tendsto (fun n => pairing (u n * areaRatio (u n) - v * areaRatio v)
      (u n * areaRatio (u n) - v * areaRatio v)) atTop (𝓝 0) := by
  obtain ⟨V, _, hV⟩ := bound_function hv
  have ht := ((hd.const_mul ((1/b^2)^2)).const_mul 2).add ((hp.const_mul (V^2)).const_mul 2)
  simp only [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => pairing_nonneg _) fun n => ?_
  have h₁ : Smooth (u n - v) := (h.log_smooth n).sub hv
  have h₂ : Smooth (areaRatio (u n) - areaRatio v) := (h.ratio_smooth n).sub (smooth_areaRatio hv)
  have hx := pairing_mul_bound (h.ratio_smooth n) h₁ (C := (1/b^2)^2)
    (fun s => pow_le_pow_left₀ (areaRatio_pos _ _).le (h.ratio_bound n s) _)
  have hy := pairing_mul_bound hv h₂ (C := V^2)
    (fun s => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hV s) 2)
  have he : u n * areaRatio (u n) - v * areaRatio v =
      areaRatio (u n) * (u n - v) + v * (areaRatio (u n) - areaRatio v) := by ring
  rw [he]
  exact (pairing_add_bound (f := areaRatio (u n) * (u n-v))
    (g := v * (areaRatio (u n)-areaRatio v)) ((h.ratio_smooth n).mul h₁) (hv.mul h₂)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
      (mul_le_mul_of_nonneg_left hy (by norm_num)))

theorem dirichlet_tendsto (h : Family K F u b) (hv : Realizes K v)
    (hd : Tendsto (fun n => pairing (u n - v) (u n - v)) atTop (𝓝 0))
    (hp : Tendsto (fun n => pairing (areaRatio (u n) - areaRatio v)
      (areaRatio (u n) - areaRatio v)) atTop (𝓝 0)) :
    Tendsto (fun n => dirichlet (u n)) atTop (𝓝 (dirichlet v)) := by
  obtain ⟨E,_,he⟩ := h.log_energy
  let P := 1 / b^2
  have hu (n) : Smooth (u n * areaRatio (u n)) := (h.log_smooth n).mul (h.ratio_smooth n)
  have hr := h.tested_error (v := fun n => u n * areaRatio (u n))
    (E := (1 + P^2)^2 + (P + 2*(1 + P^2))^2 * E) hu (fun n => by
      refine (energy_uarea (h.log_smooth n) (h.ratio_bound n)).trans ?_
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h' := he n
      rw [energy_dirichlet] at h'
      linarith [pairing_nonneg (u n)])
  have hk := test_tendsto (v := v * areaRatio v) hu (hv.1.mul (smooth_areaRatio hv.1)) (h.uarea_mean hv.1 hd hp) h.target
  have hm := test_tendsto h.log_smooth hv.1 hd (show Smooth 1 from smooth_const 1)
  have ha (g : Sphere → ℝ) : pairing 1 g = average g := by simp [pairing]
  have hl := (hr.add hk).sub hm
  rw [zero_add, log_test h.target hv, ha, add_sub_cancel_right] at hl
  refine hl.congr fun n => ?_
  rw [pairing_comm, pairing_sub (hu n) (h.smooth n) h.target, pairing_comm _ K,
    pairing_comm _ (F n), log_test (h.smooth n) (h.realizes n), ha]
  ring

theorem strong (h : Family K F u b) (hv : Realizes K v)
    (ht : Tendsto (fun n => coefficient (u n)) atTop (𝓝 (coefficient v)))
    (hd : Tendsto (fun n => pairing (u n - v) (u n - v)) atTop (𝓝 0))
    (hp : Tendsto (fun n => pairing (areaRatio (u n) - areaRatio v)
      (areaRatio (u n) - areaRatio v)) atTop (𝓝 0)) :
    Tendsto (fun n => h1Sq (coefficient (u n) - coefficient v)) atTop (𝓝 0) := by
  obtain ⟨E,_,he⟩ := h.log_energy
  have hu (n) : H1Bound (coefficient (u n)) E :=
    fun s => (bessel (h.log_smooth n) s).trans (he n)
  apply strong_of_energy hu ht
  have hc := test_tendsto h.log_smooth hv.1 hd hv.1
  have hq : Tendsto (fun n => pairing (u n) (u n)) atTop (𝓝 (pairing v v)) := by
    have hl := (hd.add (hc.const_mul 2)).sub_const (pairing v v)
    rw [show 0 + 2 * pairing v v - pairing v v = pairing v v by ring] at hl
    refine hl.congr fun n => ?_
    rw [pairing_difference (h.log_smooth n) hv.1]
    ring
  simp_rw [← energy_eq (h.log_smooth _), ← energy_eq hv.1]
  exact hq.add (h.dirichlet_tendsto hv hd hp)

end ProofAtlas.Nirenberg.Family
