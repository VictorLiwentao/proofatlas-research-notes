module

public import ProofAtlas.Nirenberg.Density

/-! # Parseval's identity, Poincaré and the general a priori estimates -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic
open Surface Filter Topology

variable {u v : Sphere → ℝ}

theorem pairing_fin {n : ℕ} (hu : u ∈ space n) (hv : Smooth v) :
    pairing u v = ∑ i ∈ modes n, coefficient u i * coefficient v i := by
  rw [pairing_poly hu hv, ← pair_proj, ← coefficient_synth, synth_coefficient hu]

theorem pairing_difference (hu : Smooth u) (hv : Smooth v) :
    pairing (u-v) (u-v) = pairing u u - 2 * pairing v u + pairing v v := by
  have hs : Smooth (u-v) := hu.sub hv
  rw [pairing_sub hs hu hv, pairing_comm (u-v) u, pairing_comm (u-v) v,
    pairing_sub hu hu hv, pairing_sub hv hu hv, pairing_comm u v]
  ring

theorem parseval (hu : Smooth u) :
    pairing u u = ∑' i, coefficient u i ^ 2 := by
  apply le_antisymm
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨n,f,hf,he⟩ := mean_square_density hu (show 0 < ε/2 by positivity)
    have h := smooth_mem hf
    rw [pairing_difference hu h, pairing_fin hf hu, pairing_fin hf h] at he
    have hb : 2 * (∑ i ∈ modes n, coefficient f i * coefficient u i) -
        ∑ i ∈ modes n, coefficient f i * coefficient f i ≤
        ∑ i ∈ modes n, coefficient u i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (coefficient u i - coefficient f i)]
    have ht := (bessel_l2 hu).summable.sum_le_tsum (modes n) (fun i _ => sq_nonneg _)
    linarith
  · exact (bessel_l2 hu).summable.tsum_le_of_sum_le (bessel_l2 hu)

theorem coefficient_sub (hu : Smooth u) (hv : Smooth v) :
    coefficient (u-v) = coefficient u - coefficient v :=
  funext fun i => pairing_sub (smooth_Yhat i) hu hv

theorem parseval_product (hu : Smooth u) (hv : Smooth v) :
    pairing u v = pair (coefficient u) (coefficient v) := by
  have h := pairing_difference hv hu
  have hsub : Smooth (v-u) := hv.sub hu
  rw [parseval hsub, coefficient_sub hv hu, parseval hu, parseval hv] at h
  have hs := (bessel_l2 hu).summable.hasSum.add (bessel_l2 hv).summable.hasSum
  have hp := (pair_summable (bessel_dual hu) (bessel hv)).hasSum
  have he : HasSum (fun i => (coefficient v - coefficient u) i ^ 2)
      ((∑' i, coefficient u i ^ 2) + (∑' i, coefficient v i ^ 2) -
        2 * pair (coefficient u) (coefficient v)) := by
    refine (hs.sub (hp.mul_left 2)).congr_fun ?_
    intro i
    rw [Pi.sub_apply]
    ring
  rw [he.tsum_eq] at h
  linarith

theorem pairing_energy_all (hu : Smooth u) (hv : Smooth v) :
    pairing u v ^ 2 ≤ dualSq (coefficient u) * energy v := by
  rw [parseval_product hu hv]
  have h := bessel_dual hu
  exact (pair_sq h (bessel hv)).trans (mul_le_mul_of_nonneg_left
    ((bessel hv).summable.tsum_le_of_sum_le (bessel hv)) h.sharp.nonneg)

/-- Direct passage to the mean square limit gives the first spectral gap on
the round sphere. This form includes the constant coefficient explicitly. -/
theorem poincare_sphere (hu : Smooth u) :
    3 * pairing u u ≤ energy u + 2 * (average u)^2 := by
  rw [parseval hu]
  have h : Tendsto (fun s : Finset Mode => ∑ i ∈ s, coefficient u i ^ 2) atTop
      (𝓝 (∑' i, coefficient u i ^ 2)) := (bessel_l2 hu).summable.hasSum
  let o : Mode := ⟨0,0⟩
  have he : coefficient u o = average u := by simp [o, coefficient, pairing]
  refine le_of_tendsto (h.const_mul 3) ?_
  filter_upwards [eventually_ge_atTop ({o} : Finset Mode)] with s hs
  have ho : o ∈ s := hs (Finset.mem_singleton_self _)
  have ha : 3 * ∑ i ∈ s, coefficient u i ^ 2 ≤
      (∑ i ∈ s, weight i * coefficient u i ^ 2) +
      ∑ i ∈ s, if o = i then 2 * coefficient u i ^ 2 else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · have := mul_le_mul_of_nonneg_right (weight_ge_one i) (sq_nonneg (coefficient u i))
      linarith
    next hi =>
      have hpos : 0 < i.1 := by
        rcases i with ⟨l,m⟩
        change 0 < l
        by_contra! hl
        have e : l = 0 := by omega
        subst l
        have hm : m = 0 := by ext; omega
        exact hi (by rw [hm])
      have hw : 3 ≤ weight i := by
        have hn : (1:ℝ) ≤ i.1 := by exact_mod_cast hpos
        unfold weight eigen
        nlinarith
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  rw [Finset.sum_ite_eq, ite_eq_left ho, he] at ha
  exact ha.trans (add_le_add (bessel hu s) le_rfl)

/-- Both estimates of Lemma 2.1 for arbitrary smooth prescribed curvatures,
with the fixed round measure and no polynomial restriction. -/
theorem apriori {K : Sphere → ℝ} {b : ℝ} (hK : Smooth K)
    (h : Realizes K u) (hb : 0 ≤ b) (hf : ∀ s, b ≤ reciprocal u s) :
    b ^ 4 ≤ 3 * dualSq (coefficient K) ∧
    b ^ 8 * energy (areaRatio u) ≤ 9 * dualSq (coefficient K) := by
  let p := areaRatio u
  have hp : Smooth p := smooth_areaRatio h.1
  have h1 := pairing_energy_all hK hp
  have hp3 : Smooth (p*p*p) := (hp.mul hp).mul hp
  have h2 := pairing_energy_all hK hp3
  have hm : pairing K p = 1 := mean_test hK h
  have he : pairing K (p*p*p) = energy p := energy_test hK h
  have hc : b^8 * energy (p*p*p) ≤ 9 * energy p := cubic_areaRatio h.1 hb hf
  rw [hm, one_pow] at h1
  rw [he] at h2
  have hD := (bessel_dual hK).sharp.nonneg
  have hpos : 0 < energy p := lt_of_le_of_ne (energy_nonneg _) (by
    intro h
    rw [← h, mul_zero] at h1
    linarith)
  have hE : b^8 * energy p ≤ 9 * dualSq (coefficient K) := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ = b^8 * energy p ^ 2 := by ring
      _ ≤ b^8 * (dualSq (coefficient K) * energy (p*p*p)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = dualSq (coefficient K) * (b^8 * energy (p*p*p)) := by ring
      _ ≤ dualSq (coefficient K) * (9 * energy p) := mul_le_mul_of_nonneg_left hc hD
      _ = _ := by ring
  refine ⟨?_, hE⟩
  apply (sq_le_sq₀ (by positivity : 0 ≤ b^4)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hD)).mp
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ b^8 by positivity),
    mul_le_mul_of_nonneg_left hE hD]

end ProofAtlas.Nirenberg.Harmonic
