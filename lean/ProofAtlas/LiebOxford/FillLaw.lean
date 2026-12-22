module

public import ProofAtlas.LiebOxford.Fill

/-!
# A fixed-count law from an arbitrary capped law

The cloud is made disjoint from the active density so its moment cost
is additive. All active positions retain their original correlations.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford.Transfer

open Finset MeasureTheory
open scoped ENNReal

variable {n K : ℕ} (ν : Measure (Config Point n)) (z : Point) {T : ℝ}

def filled (K : ℕ) (T : ℝ) : Measure (Configuration K) :=
  shuffle ((ν.prod (samples K z T)).map (fun p => restore p.1 p.2))

theorem filled_prob [IsProbabilityMeasure ν] (K : ℕ) (hT : 0 < T) :
    IsProbabilityMeasure (filled ν z K T) := by
  have hp := samples_prob z K hT
  apply shuffle_prob

theorem filled_pair [IsProbabilityMeasure ν] (hT : 0 < T)
    (hc : ∀ᵐ c ∂ν, c.1.card ≤ K) :
    pairEnergy (filled ν z K T) ≤
      (∫⁻ c, pairEnergyAt c ∂ν) + ENNReal.ofReal (2 * (K:ℝ)^2/T) := by
  have hp := samples_prob z K hT
  rw [filled, shuffle_energy, pairEnergy, lintegral_map pairCost_measurable measurable_restore,
    lintegral_prod (fun a => pairCost (restore a.1 a.2)) (pairCost_measurable.comp measurable_restore).aemeasurable]
  refine (lintegral_mono_ae (hc.mono fun c hc' => restore_pairCost z hT c hc')).trans_eq ?_
  rw [lintegral_add_left measurable_pairEnergyAt, lintegral_const, measure_univ, mul_one]

def lostMass (K : ℕ) : ℝ≥0∞ := ∫⁻ c, missing K c ∂ν

theorem lostMass_le [IsProbabilityMeasure ν] (K : ℕ) : lostMass ν K ≤ K := by
  refine (lintegral_mono (μ := ν) (missing_le K)).trans_eq ?_
  simp

private theorem law_intensity (P : Measure (Configuration K))
    {B : Set Point} (hB : MeasurableSet B) :
    (∑ i, P {x | x i ∈ B}) =
    ∫⁻ x, ∑ i, B.indicator (1 : Point → ℝ≥0∞) (x i) ∂P := by
  have hf : Measurable (B.indicator (1 : Point → ℝ≥0∞)) := measurable_const.indicator hB
  rw [lintegral_finsetSum (f:= fun i (x : Configuration K) => B.indicator (1 : Point → ℝ≥0∞) (x i)) univ (fun i _ => hf.comp (measurable_pi_apply i))]
  refine sum_congr rfl fun i _ => ?_
  exact (lintegral_indicator_one (hB.preimage (measurable_pi_apply i))).symm

theorem filled_intensity [IsProbabilityMeasure ν] (hT : 0 < T)
    (hc : ∀ᵐ c ∂ν, c.1.card ≤ K) {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ)
    (hi : ∀ B, MeasurableSet B →
      (∫⁻ c, test (B.indicator 1) c ∂ν) = (volume.withDensity ρ) B)
    {B : Set Point} (hB : MeasurableSet B) :
    (volume.withDensity (fun x => ρ x + lostMass ν K * cloudDensity z T x)) B =
    ∑ i, filled ν z K T {x | x i ∈ B} := by
  have hp := samples_prob z K hT
  let f := B.indicator (1 : Point → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hB
  have hg : Measurable (fun x : Configuration K => ∑ i, f (x i)) :=
    Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
  rw [filled, shuffle_intensity _ hB, law_intensity _ hB, lintegral_map hg measurable_restore,
    lintegral_prod (fun a => ∑ i, f (restore a.1 a.2 i)) (hg.comp measurable_restore).aemeasurable,
    lintegral_congr_ae (hc.mono fun c hc' => restore_test z hT c hc' f hf)]
  rw [lintegral_add_left (measurable_test hf), lintegral_mul_const _ (measurable_missing _),
    hi _ hB, lintegral_indicator_one hB, cloudLaw, withDensity_apply _ hB,
    withDensity_apply _ hB, withDensity_apply _ hB, lintegral_add_left hρ,
    lintegral_const_mul _ (measurable_cloudDensity _ _)]
  rfl

theorem moment_add_cloud {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ)
    (hz : ∀ x ∈ Metric.ball z T, ρ x = 0) (m : ℝ≥0∞) :
    densityMoment (fun x => ρ x + m * cloudDensity z T x) =
      densityMoment ρ + densityMoment (fun x => m * cloudDensity z T x) := by
  have he (x : Point) : (ρ x + m * cloudDensity z T x)^(4/3 : ℝ) =
      (ρ x)^(4/3 : ℝ) + (m * cloudDensity z T x)^(4/3 : ℝ) := by
    by_cases hx : x ∈ Metric.ball z T
    · simp [hz _ hx, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 4/3)]
    simp [cloudDensity, hx, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 4/3)]
  unfold densityMoment
  simp_rw [he]
  exact lintegral_add_left (hρ.pow_const _) _

theorem exists_cloud {ρ : Point → ℝ≥0∞} {A : Set Point} (hb : Bornology.IsBounded A)
    (hs : ∀ x ∉ A, ρ x = 0) (hT : 0 < T) :
    ∃ z : Point, ∀ x ∈ Metric.ball z T, ρ x = 0 := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Point)
  let p : Point := WithLp.toLp 2 ![R+2*T,0,0]
  refine ⟨p, fun x hx => hs _ fun ha => ?_⟩
  have h1 := (PiLp.dist_apply_le x p 0).trans_lt (Metric.mem_ball.mp hx)
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := Metric.mem_closedBall.mp (hR ha)
  rw [dist_zero_right] at h2
  have h3 := (le_abs_self (x 0)).trans (PiLp.norm_apply_le x 0)
  change -T < x 0 - (R+2*T) ∧ _ at h1
  linarith

/-- Lemma 4.2 with explicit errors on both quantities. -/
theorem exists_padding [IsProbabilityMeasure ν] (hK : 0 < K) (hc : ∀ᵐ c ∂ν, c.1.card ≤ K)
    {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ)
    (hi : ∀ B, MeasurableSet B →
      (∫⁻ c, test (B.indicator 1) c ∂ν) = (volume.withDensity ρ) B)
    (hI : densityMoment ρ ≠ ∞) (hW : (∫⁻ c, pairEnergyAt c ∂ν) ≠ ∞)
    {A : Set Point} (hb : Bornology.IsBounded A) (hs : ∀ x ∉ A, ρ x = 0) (hT : 0 < T) :
    ∃ Q : Law K,
      Q.indirectEnergy ≤ (∫⁻ c, pairEnergyAt c ∂ν).toReal - (directEnergy ρ).toReal +
        2 * (K:ℝ)^2 / T ∧
      (densityMoment ρ).toReal ≤ (densityMoment Q.ρ).toReal ∧
      (densityMoment Q.ρ).toReal ≤ (densityMoment ρ).toReal + (K:ℝ)^2/T := by
  obtain ⟨p, hp⟩ := exists_cloud hb hs hT
  let P := filled ν p K T
  let m := lostMass ν K
  let κ := fun x => m * cloudDensity p T x
  let σ := fun x => ρ x + κ x
  have hm : m ≤ ENNReal.ofReal K := by
    rw [ENNReal.ofReal_natCast]
    exact lostMass_le ν K
  have hκ := cloud_moment p (by exact_mod_cast hK : 1 ≤ (K : ℝ)) hT hm
  have hκ' : densityMoment κ ≠ ∞ := (hκ.trans_lt ENNReal.ofReal_lt_top).ne
  have he : densityMoment σ = densityMoment ρ + densityMoment κ :=
    moment_add_cloud p hρ hp m
  have he' : densityMoment σ ≠ ∞ := he.trans_ne (ENNReal.add_ne_top.mpr ⟨hI,hκ'⟩)
  have ha : Measurable σ := hρ.add (measurable_const.mul (measurable_cloudDensity p T))
  have hP : IsProbabilityMeasure P := filled_prob ν p K hT
  have hσ : ∀ B, MeasurableSet B → (volume.withDensity σ) B = ∑ i, P {x | x i ∈ B} :=
    fun _ hB => filled_intensity ν p hT hc hρ hi hB
  have hmass : (∫⁻ x, σ x) ≠ ∞ := by
    have h := hσ Set.univ MeasurableSet.univ
    simp [withDensity_apply] at h
    rw [h]
    simp
  have hd := directEnergy_finite ha hmass he'
  have hpair := filled_pair ν p hT hc
  have hpf : (∫⁻ c, pairEnergyAt c ∂ν) + ENNReal.ofReal (2 * (K:ℝ)^2/T) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hW, ENNReal.ofReal_ne_top⟩
  have hP' : pairEnergy P ≠ ∞ := (hpair.trans_lt (lt_top_iff_ne_top.mpr hpf)).ne
  refine ⟨⟨P, hP, shuffle_symmetric _, σ, ha, hσ, hd, hP', he'⟩, ?_, ?_, ?_⟩
  · have hmon (x) : ρ x ≤ σ x := le_add_of_nonneg_right zero_le
    have hD : directEnergy ρ ≤ directEnergy σ := by
      apply ENNReal.div_le_div_right
      exact lintegral_mono fun x => lintegral_mono fun y =>
        mul_le_mul_of_nonneg_right (mul_le_mul (hmon x) (hmon y) zero_le zero_le) zero_le
    have h1 := ENNReal.toReal_mono hpf hpair
    rw [ENNReal.toReal_add hW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h1
    refine (sub_le_sub h1 (ENNReal.toReal_mono hd hD)).trans_eq ?_
    ring
  · exact ENNReal.toReal_mono he' (he.symm ▸ le_add_of_nonneg_right zero_le)
  · change (densityMoment σ).toReal ≤ _
    rw [he, ENNReal.toReal_add hI hκ']
    exact add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal (by positivity) hκ)

end ProofAtlas.LiebOxford.Transfer
