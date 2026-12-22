module

public import ProofAtlas.LiebOxford.Crude
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Normalization by spatial dilation

Scale all N positions by a positive real number. Probabilities and counts
are unchanged. The direct energy, expected Coulomb cost and density moment
each acquire the inverse scale, including on arbitrary measurable pieces.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Set
open scoped ENNReal

def dilateDensity (a : ℝ) (ρ : Point → ℝ≥0∞) (x : Point) :=
  ENNReal.ofReal ((a^3)⁻¹) * ρ (a⁻¹ • x)

def dilateSet (a : ℝ) (A : Set Point) := (fun x => a⁻¹ • x) ⁻¹' A

variable {a : ℝ} {ρ : Point → ℝ≥0∞} {A : Set Point} {N : ℕ}

theorem measurable_dilateDensity (a : ℝ) (hρ : Measurable ρ) :
    Measurable (dilateDensity a ρ) := by unfold dilateDensity; fun_prop

theorem measurable_dilateSet (a : ℝ) (hA : MeasurableSet A) :
    MeasurableSet (dilateSet a A) :=
  hA.preimage (show Measurable (fun x : Point => a⁻¹ • x) by fun_prop)

theorem bounded_dilateSet (ha : 0 < a) (hb : Bornology.IsBounded A) :
    Bornology.IsBounded (dilateSet a A) := by
  have hl : LipschitzWith ⟨a, ha.le⟩ (fun x : Point => a • x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_smul₀, Real.norm_eq_abs, abs_of_pos ha]
    exact le_rfl
  exact (hl.isBounded_image hb).subset (fun x hx =>
    ⟨a⁻¹ • x, hx, smul_inv_smul₀ ha.ne' x⟩)

theorem mem_dilateSet (ha : 0 < a) (x : Point) :
    a • x ∈ dilateSet a A ↔ x ∈ A := by
  simp [dilateSet, inv_smul_smul₀ ha.ne']

private theorem dilate_change (ha : 0 < a) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal ((a^3)⁻¹) * (∫⁻ x, f x) = ∫⁻ x, f (a • x) := by
  rw [← lintegral_map hf (show Measurable (fun x : Point => a • x) by fun_prop),
    Measure.map_addHaar_smul _ ha.ne', finrank_euclideanSpace_fin, abs_of_pos (by positivity),
    lintegral_smul_measure, smul_eq_mul]

theorem dilate_integral (ha : 0 < a) (hρ : Measurable ρ) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, dilateDensity a ρ x * f x) = ∫⁻ x, ρ x * f (a • x) := by
  have hm : Measurable (fun x : Point => ρ (a⁻¹ • x) * f x) := by fun_prop
  unfold dilateDensity
  simp_rw [mul_assoc]
  rw [lintegral_const_mul _ hm, dilate_change ha hm]
  simp [inv_smul_smul₀ ha.ne']

theorem dilate_set_integral (ha : 0 < a) (hρ : Measurable ρ) {B : Set Point}
    (hB : MeasurableSet B) :
    (volume.withDensity (dilateDensity a ρ)) B =
      (volume.withDensity ρ) ((fun x : Point => a • x) ⁻¹' B) := by
  have h := dilate_integral ha hρ (f := B.indicator 1) (measurable_const.indicator hB)
  have hp : MeasurableSet ((fun x : Point => a • x) ⁻¹' B) := hB.preimage (by fun_prop)
  rw [withDensity_apply _ hB, withDensity_apply _ hp, ← lintegral_indicator hB,
    ← lintegral_indicator hp]
  refine Eq.trans (lintegral_congr fun x => ?_) (h.trans (lintegral_congr fun x => ?_))
  · by_cases hx : x ∈ B <;> simp [hx]
  · by_cases hx : a • x ∈ B <;> simp [indicator, hx]

theorem dilate_moment (ha : 0 < a) (hρ : Measurable ρ) :
    densityMoment (dilateDensity a ρ) = (ENNReal.ofReal a)⁻¹ * densityMoment ρ := by
  let c := ENNReal.ofReal ((a^3)⁻¹)
  have hc : c^(4/3 : ℝ) = (ENNReal.ofReal a)⁻¹ * c := by
    unfold c
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow ha.le, ENNReal.inv_pow,
      ← ENNReal.rpow_natCast_mul, show ((↑(3:ℕ):ℝ)*(4/3)) = ↑(4:ℕ) by norm_num,
      ENNReal.rpow_natCast, pow_succ']
  have hm : Measurable (fun x : Point => ρ (a⁻¹ • x) ^ (4/3 : ℝ)) := by fun_prop
  unfold densityMoment dilateDensity
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4/3)]
  rw [lintegral_const_mul _ hm, show ENNReal.ofReal ((a^3)⁻¹) = c by rfl, hc, mul_assoc,
    show c = _ from rfl, dilate_change ha hm]
  simp [inv_smul_smul₀ ha.ne']

theorem dilate_coulomb (ha : 0 < a) (x y : Point) :
    coulomb (a • x) (a • y) = (ENNReal.ofReal a)⁻¹ * coulomb x y := by
  rw [coulomb, coulomb, edist_dist, dist_smul₀, Real.norm_eq_abs, abs_of_pos ha,
    ENNReal.ofReal_mul ha.le, ENNReal.mul_inv (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top),
    edist_dist]

theorem dilate_direct (ha : 0 < a) (hρ : Measurable ρ) :
    directEnergy (dilateDensity a ρ) = (ENNReal.ofReal a)⁻¹ * directEnergy ρ := by
  have hc (x : Point) : Measurable (coulomb x) := (measurable_const.edist measurable_id).inv
  let σ := dilateDensity a ρ
  let U := fun x => ∫⁻ y, σ y * coulomb x y
  have hσ : Measurable σ := measurable_dilateDensity _ hρ
  have hU : Measurable U := by
    apply Measurable.lintegral_prod_right (f := fun x y => σ y * coulomb x y)
    unfold Function.uncurry coulomb
    fun_prop
  have he (x : Point) : (∫⁻ y, σ x * σ y * coulomb x y) = σ x * U x := by
    simp_rw [mul_assoc]
    exact lintegral_const_mul _ (hσ.mul (hc x))
  have hU' (x : Point) :
      U (a • x) = ∫⁻ y, ρ y * ((ENNReal.ofReal a)⁻¹ * coulomb x y) := by
    unfold U σ
    rw [dilate_integral ha hρ (hc (a • x))]
    simp_rw [dilate_coulomb ha]
  have hfin : (ENNReal.ofReal a)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by positivity)
  change (∫⁻ x, ∫⁻ y, σ x * σ y * coulomb x y) / 2 = _
  simp_rw [he]
  rw [show σ = dilateDensity a ρ from rfl, dilate_integral ha hρ hU, directEnergy,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm (ENNReal.ofReal a)⁻¹,
    ← lintegral_const_mul' _ _ hfin]
  congr 1
  apply lintegral_congr
  intro x
  rw [hU' x, ← lintegral_const_mul' _ _ hfin, ← lintegral_const_mul _
    (show Measurable (fun y => ρ y * ((ENNReal.ofReal a)⁻¹ * coulomb x y)) by
      unfold coulomb; fun_prop)]
  exact lintegral_congr fun y => by ac_rfl

def stretch (a : ℝ) (x : Configuration N) : Configuration N := fun i => a • x i

theorem measurable_stretch (a : ℝ) : Measurable (stretch (N := N) a) := by
  unfold stretch
  fun_prop

theorem stretch_cost (ha : 0 < a) (x : Configuration N) :
    pairCost (stretch a x) = (ENNReal.ofReal a)⁻¹ * pairCost x := by
  unfold pairCost stretch
  simp_rw [dilate_coulomb ha, Finset.mul_sum, mul_ite, mul_zero]

theorem stretch_pair (ha : 0 < a) (L : Law N) :
    pairEnergy (L.P.map (stretch a)) = (ENNReal.ofReal a)⁻¹ * pairEnergy L.P := by
  unfold pairEnergy
  rw [lintegral_map pairCost_measurable (measurable_stretch a),
    ← lintegral_const_mul _ pairCost_measurable]
  exact lintegral_congr (stretch_cost ha)

/-- Dilation preserves the full admissibility requirements. -/
def Law.dilate (L : Law N) (a : ℝ) (ha : 0 < a) : Law N :=
  have hfin : (ENNReal.ofReal a)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by positivity)
  { P := L.P.map (stretch a)
    prob := (Measure.isProbabilityMeasure_map_iff (measurable_stretch a).aemeasurable).mpr L.prob
    symmetric := by
      intro σ
      have hs : Measurable (fun x : Configuration N => x ∘ σ) :=
        Measurable.of_eval (fun i => measurable_pi_apply (σ i))
      rw [Measure.map_map hs (measurable_stretch a)]
      have he : (fun x : Configuration N => x ∘ σ) ∘ stretch a =
          stretch a ∘ (fun x : Configuration N => x ∘ σ) := rfl
      rw [he, ← Measure.map_map (measurable_stretch a) hs, L.symmetric σ]
    ρ := dilateDensity a L.ρ
    measurable := measurable_dilateDensity a L.measurable
    intensity := by
      intro B hB
      rw [dilate_set_integral ha L.measurable hB, L.intensity _ (hB.preimage (by fun_prop))]
      apply Finset.sum_congr rfl
      intro i _
      exact (Measure.map_apply (measurable_stretch a)
        (hB.preimage (measurable_pi_apply i))).symm
    direct_finite := by
      rw [dilate_direct ha L.measurable]
      exact ENNReal.mul_ne_top hfin L.direct_finite
    pair_finite := by
      rw [stretch_pair ha]
      exact ENNReal.mul_ne_top hfin L.pair_finite
    moment_finite := by
      rw [dilate_moment ha L.measurable]
      exact ENNReal.mul_ne_top hfin L.moment_finite }

namespace Law

variable (L : Law N)

theorem dilate_mass_on (ha : 0 < a) (hA : MeasurableSet A) :
    (volume.withDensity (L.dilate a ha).ρ) (dilateSet a A) = (volume.withDensity L.ρ) A := by
  have he : (fun x : Point => a • x) ⁻¹' dilateSet a A = A :=
    Set.ext fun x => mem_dilateSet ha x
  exact (dilate_set_integral ha L.measurable (measurable_dilateSet a hA)).trans
    (congrArg (volume.withDensity L.ρ) he)

private theorem dilate_indicator (a : ℝ) (A : Set Point) :
    (dilateSet a A).indicator (dilateDensity a L.ρ) = dilateDensity a (A.indicator L.ρ) := by
  funext x
  by_cases hx : a⁻¹ • x ∈ A <;> simp [indicator, dilateSet, dilateDensity, hx]

theorem dilate_moment_on (ha : 0 < a) (hA : MeasurableSet A) :
    (∫⁻ x in dilateSet a A, (L.dilate a ha).ρ x ^ (4/3 : ℝ)) =
      (ENNReal.ofReal a)⁻¹ * ∫⁻ x in A, L.ρ x ^ (4/3 : ℝ) := by
  rw [← densityMoment_indicator (measurable_dilateSet _ hA), ← densityMoment_indicator hA]
  change densityMoment ((dilateSet a A).indicator (dilateDensity a L.ρ)) = _
  rw [dilate_indicator, dilate_moment ha (L.measurable.indicator hA)]

theorem dilate_direct_on (ha : 0 < a) (hA : MeasurableSet A) :
    Grid.localDirect (L.dilate a ha).ρ (dilateSet a A) =
      (ENNReal.ofReal a)⁻¹ * Grid.localDirect L.ρ A := by
  rw [← directEnergy_indicator (measurable_dilateSet _ hA), ← directEnergy_indicator hA]
  change directEnergy ((dilateSet a A).indicator (dilateDensity a L.ρ)) = _
  rw [dilate_indicator, dilate_direct ha (L.measurable.indicator hA)]

open Transfer

private theorem stretch_cost_on (ha : 0 < a) (A : Set Point) (x : Configuration N) :
    pairEnergyAt (restrictConfig (dilateSet a A) (stretch a x)) =
      (ENNReal.ofReal a)⁻¹ * pairEnergyAt (restrictConfig A x) := by
  classical
  have he : (restrictConfig (dilateSet a A) (stretch a x)).1 = (restrictConfig A x).1 := by
    ext i
    simp [restrictConfig, stretch, mem_dilateSet ha]
  unfold pairEnergyAt
  rw [he]
  change (∑ i ∈ (restrictConfig A x).1, ∑ j ∈ (restrictConfig A x).1,
    if i < j then coulomb (a • x i) (a • x j) else 0) =
      _ * ∑ i ∈ (restrictConfig A x).1, ∑ j ∈ (restrictConfig A x).1,
        if i < j then coulomb (x i) (x j) else 0
  simp_rw [dilate_coulomb ha, Finset.mul_sum, mul_ite, mul_zero]

theorem dilate_pair_on (ha : 0 < a) (hA : MeasurableSet A) :
    (∫⁻ c, pairEnergyAt c ∂restrictLaw (L.dilate a ha) (dilateSet a A)) =
      (ENNReal.ofReal a)⁻¹ * ∫⁻ c, pairEnergyAt c ∂restrictLaw L A := by
  unfold restrictLaw
  rw [lintegral_map measurable_pairEnergyAt
    (measurable_restrictConfig (measurable_dilateSet _ hA)),
    lintegral_map measurable_pairEnergyAt (measurable_restrictConfig hA)]
  have hm : Measurable (fun x : Configuration N => pairEnergyAt (restrictConfig (dilateSet a A) x)) :=
    measurable_pairEnergyAt.comp (measurable_restrictConfig (measurable_dilateSet _ hA))
  rw [show (L.dilate a ha).P = L.P.map (stretch a) from rfl, lintegral_map hm (measurable_stretch a),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by positivity))]
  exact lintegral_congr (stretch_cost_on ha A)

theorem dilate_localF (ha : 0 < a) (hA : MeasurableSet A) :
    Grid.localF (L.dilate a ha) (dilateSet a A) = Grid.localF L A / a := by
  rw [Grid.localF, Grid.localF, L.dilate_direct_on ha hA, L.dilate_pair_on ha hA,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le]
  ring

end Law

end ProofAtlas.LiebOxford
