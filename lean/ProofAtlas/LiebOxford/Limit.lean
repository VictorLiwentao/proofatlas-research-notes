module

public import ProofAtlas.LiebOxford.EnergyLoss

/-!
# Removing the bounded-support restriction

Along expanding balls the direct term and density moment converge by
monotone convergence. The pair term is squeezed between its unrestricted
value and its integral over configurations wholly inside the ball.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Filter Metric Set Topology Transfer
open scoped ENNReal

private theorem tendsto_exhaustion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : ℕ → Set α) (hA : Monotone A) (hu : (⋃ n, A n) = univ) (f : α → ℝ≥0∞) :
    Tendsto (fun n => ∫⁻ x in A n, f x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
  have ht := tendsto_atTop_iSup (f := fun n => ∫⁻ x in A n, f x ∂μ)
    (fun _ _ h => lintegral_mono_set (hA h))
  rw [← setLIntegral_iUnion_of_directed f hA.directed_le, hu, Measure.restrict_univ] at ht
  exact ht

variable {N : ℕ} (L : Law N)

theorem tendsto_localDirect :
    Tendsto (fun n : ℕ => Grid.localDirect L.ρ (ball 0 n)) atTop
      (𝓝 (directEnergy L.ρ)) := by
  let B := fun n : ℕ => (ball (0 : Point) n) ×ˢ (ball (0 : Point) n)
  have hb : Monotone B := fun _ _ h => Set.prod_mono
    (ball_subset_ball (Nat.cast_le.mpr h)) (ball_subset_ball (Nat.cast_le.mpr h))
  have hu : (⋃ n, B n) = univ := by
    refine eq_univ_iff_forall.mpr fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (dist p.1 0) (dist p.2 0))
    exact mem_iUnion.mpr ⟨n, (max_lt_iff.mp hn).1, (max_lt_iff.mp hn).2⟩
  let f := fun p : Point × Point => L.ρ p.1 * L.ρ p.2 * coulomb p.1 p.2
  have hf : Measurable f :=
    ((L.measurable.comp measurable_fst).mul (L.measurable.comp measurable_snd)).mul
      (measurable_fst.edist measurable_snd).inv
  have h := tendsto_exhaustion (volume.prod volume) B hb hu f
  unfold B at h
  simp_rw [setLIntegral_prod f hf.aemeasurable, lintegral_prod f hf.aemeasurable] at h
  exact ENNReal.Tendsto.div_const h (Or.inr (by simp : (2:ℝ≥0∞) ≠ 0))

theorem tendsto_localPairs :
    Tendsto (fun n : ℕ => ∫⁻ c, pairEnergyAt c ∂restrictLaw L (ball 0 n)) atTop
      (𝓝 (pairEnergy L.P)) := by
  let A := fun n : ℕ => {x : Configuration N | ∀ i, x i ∈ ball (0 : Point) n}
  have ha : Monotone A :=
    fun _ _ h _ hx i => ball_subset_ball (Nat.cast_le.mpr h) (hx i)
  have hu : (⋃ n, A n) = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨r, hr⟩ := (finite_range x).isBounded.subset_ball (0 : Point)
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact mem_iUnion.mpr ⟨n, fun i => ball_subset_ball hn.le (hr ⟨i, rfl⟩)⟩
  have h := tendsto_exhaustion L.P A ha hu pairCost
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_
    (fun _ => restrictLaw_pairEnergy_le L measurableSet_ball)
  intro n
  have hm : MeasurableSet (A n) := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_ball.preimage (measurable_pi_apply i)
  dsimp only
  rw [restrictLaw, lintegral_map measurable_pairEnergyAt (measurable_restrictConfig measurableSet_ball),
    ← lintegral_indicator hm]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ A n
  · have he : (restrictConfig (ball 0 n) x).1 = Finset.univ := by
      ext i
      simp only [restrictConfig, Finset.mem_filter, hx i, and_true]
    simp only [indicator_of_mem hx, pairEnergyAt, he]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact zero_le

theorem tendsto_localF :
    Tendsto (fun n : ℕ => Grid.localF L (ball 0 n)) atTop (𝓝 (-L.indirectEnergy)) := by
  rw [Law.indirectEnergy, neg_sub]
  exact ((ENNReal.tendsto_toReal L.direct_finite).comp (tendsto_localDirect L)).sub
    ((ENNReal.tendsto_toReal L.pair_finite).comp (tendsto_localPairs L))

/-- The bound on all bounded measurable pieces implies the original
uniform inequality with the very same constant. -/
theorem valid_of_bounded (C : ℝ)
    (h : ∀ (N : ℕ) (L : Law N) (A : Set Point), MeasurableSet A → Bornology.IsBounded A →
      Grid.localF L A ≤ C * (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)).toReal) : ValidConstant C := by
  intro N _ P
  have hm := tendsto_exhaustion volume (fun n : ℕ => ball (0 : Point) n)
    (fun _ _ h => ball_subset_ball (Nat.cast_le.mpr h)) (iUnion_ball_nat _)
    (fun x => P.ρ x ^ (4/3 : ℝ))
  have hi := ((ENNReal.tendsto_toReal P.moment_finite).comp hm).const_mul C
  have he := le_of_tendsto_of_tendsto' (tendsto_localF P) hi
    (fun _ => h _ P _ measurableSet_ball isBounded_ball)
  rw [neg_mul]
  exact neg_le.mp he

end ProofAtlas.LiebOxford
