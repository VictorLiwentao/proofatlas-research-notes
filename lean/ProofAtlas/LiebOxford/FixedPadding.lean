module

public import ProofAtlas.LiebOxford.FillLaw
public import ProofAtlas.LiebOxford.Crude

/-!
# The fixed-particle inequality on arbitrary local restrictions
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Transfer Filter Metric Set Topology
open scoped ENNReal

theorem law_nonempty {N : ℕ} (hN : 0 < N) : Nonempty (Law N) := by
  let ν := Measure.dirac ((∅, fun _ => 0) : Config Point 0)
  have hν : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hc : ∀ᵐ c ∂ν, c.1.card ≤ N := by simp [ν]
  have hi : ∀ B, MeasurableSet B →
      (∫⁻ c, test (B.indicator 1) c ∂ν) = (volume.withDensity (fun _ : Point => 0)) B := by
    intro B hB
    rw [withDensity_apply _ hB]
    simp [ν, test]
  have hI : densityMoment (fun _ => 0) ≠ ∞ := by
    simp [densityMoment, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 4/3)]
  have hW : (∫⁻ c, pairEnergyAt c ∂ν) ≠ ∞ := by simp [ν, pairEnergyAt]
  obtain ⟨P, _⟩ := exists_padding ν hN hc measurable_const hi hI hW
    (Bornology.isBounded_empty (α := Point)) (fun _ _ => rfl) zero_lt_one
  exact ⟨P⟩

theorem least_validAt {N : ℕ} (hN : 0 < N) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt N c} Λ :=
  least_validAt_of_law hN (law_nonempty hN).some

variable {N K : ℕ} {C : ℝ}

theorem ValidAt.capped (h : ValidAt K C) (hK : 0 < K) (ν : Measure (Config Point N))
    [IsProbabilityMeasure ν] (hc : ∀ᵐ c ∂ν, c.1.card ≤ K)
    {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ)
    (hi : ∀ B, MeasurableSet B →
      (∫⁻ c, test (B.indicator 1) c ∂ν) = (volume.withDensity ρ) B)
    (hI : densityMoment ρ ≠ ∞) (hW : (∫⁻ c, pairEnergyAt c ∂ν) ≠ ∞)
    {A : Set Point} (hb : Bornology.IsBounded A) (hs : ∀ x ∉ A, ρ x = 0) :
    (directEnergy ρ).toReal - (∫⁻ c, pairEnergyAt c ∂ν).toReal ≤
    C * (densityMoment ρ).toReal := by
  let B := (2 + |C|) * (K:ℝ)^2
  have ht : Tendsto (fun T : ℝ => C * (densityMoment ρ).toReal + B/T) atTop
      (𝓝 (C * (densityMoment ρ).toReal)) := by
    simpa using (tendsto_const_nhds (x := C * (densityMoment ρ).toReal)).add
      (tendsto_const_nhds (x := B) |>.div_atTop tendsto_id)
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  obtain ⟨Q, hQ, hl, hu⟩ := exists_padding ν hK hc hρ hi hI hW hb hs hT
  have hd := mul_le_mul (le_abs_self C) (sub_le_iff_le_add'.mpr hu)
    (sub_nonneg.mpr hl) (abs_nonneg C)
  simp only [B, add_mul, add_div, mul_div_assoc]
  rw [mul_div_assoc] at hQ
  linarith [h Q]

theorem ValidAt.restriction (h : ValidAt K C) (hK : 0 < K) (L : Law N)
    {A : Set Point} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    (ν : Measure (Config Point N)) [IsProbabilityMeasure ν] (hc : ∀ᵐ c ∂ν, c.1.card ≤ K)
    (hi : ∀ B, MeasurableSet B →
      (∫⁻ c, test (B.indicator 1) c ∂ν) = (volume.withDensity L.ρ) (A ∩ B))
    (hW : (∫⁻ c, pairEnergyAt c ∂ν) ≤ ∫⁻ c, pairEnergyAt c ∂restrictLaw L A) :
    Grid.localF L A ≤ C * (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)).toReal := by
  have hi' (B : Set Point) (hB : MeasurableSet B) :
      (∫⁻ c, test (B.indicator 1) c ∂ν) = (volume.withDensity (A.indicator L.ρ)) B := by
    rw [hi _ hB, withDensity_apply _ hB, lintegral_indicator hA, Measure.restrict_restrict hA,
      withDensity_apply _ (hA.inter hB)]
  have hm : densityMoment (A.indicator L.ρ) ≠ ∞ :=
    (densityMoment_indicator hA).trans_ne (local_moment_finite L A)
  have hw := (restrictLaw_pairEnergy_le L hA).trans_lt (lt_top_iff_ne_top.mpr L.pair_finite)
  have he := h.capped hK ν hc (L.measurable.indicator hA) hi' hm
    (hW.trans_lt hw).ne hb (fun _ hx => Set.indicator_of_notMem hx _)
  rw [directEnergy_indicator hA, densityMoment_indicator hA] at he
  exact (sub_le_sub_left (ENNReal.toReal_mono hw.ne hW) _).trans he

theorem ValidAt.local_bound {M : ℕ} (hM : 0 < M) {C : ℝ} (h : ValidAt (3*M) C)
    (N : ℕ) (L : Law N) (A : Set Point) (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    (hm : (volume.withDensity L.ρ) A ≤ ENNReal.ofReal (M : ℝ)) :
    Grid.localF L A ≤ C * (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)).toReal := by
  rw [ENNReal.ofReal_natCast] at hm
  obtain ⟨ν, hν, hc, hi, hw⟩ := support_reduction_on L hA M hM hm
  exact h.restriction (by positivity) L hA hb ν (hc.mono fun _ hx => hx.1) hi hw

/-- Monotonicity in particle number, with no bounded support assumption. -/
theorem ValidAt.mono_number (h : ValidAt K C) (hN : 0 < N) (hNK : N ≤ K) : ValidAt N C := by
  intro L
  let A := fun n : ℕ => ball (0 : Point) n
  have hb : Monotone A := fun _ _ h => ball_subset_ball (Nat.cast_le.mpr h)
  let f := fun x => L.ρ x ^ (4/3 : ℝ)
  have ht := tendsto_atTop_iSup (f := fun n => ∫⁻ x in A n, f x)
    (fun _ _ h => lintegral_mono_set (hb h))
  rw [← setLIntegral_iUnion_of_directed f hb.directed_le, show (⋃ n, A n) = univ from
    iUnion_ball_nat _, Measure.restrict_univ] at ht
  have hi := ((ENNReal.tendsto_toReal L.moment_finite).comp ht).const_mul C
  rw [neg_mul]
  apply neg_le.mp
  refine le_of_tendsto_of_tendsto' (tendsto_localF L) hi ?_
  intro n
  have hp : IsProbabilityMeasure (restrictLaw L (A n)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_restrictConfig measurableSet_ball).aemeasurable).mpr L.prob
  apply h.restriction (hN.trans_le hNK) L measurableSet_ball isBounded_ball (restrictLaw L (A n))
    _ (fun _ hB => restrictLaw_intensity L measurableSet_ball hB) le_rfl
  exact ae_of_all _ fun c => (Finset.card_le_univ c.1).trans (by simpa using hNK)

end ProofAtlas.LiebOxford
