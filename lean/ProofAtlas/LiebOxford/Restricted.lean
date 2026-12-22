module

public import ProofAtlas.LiebOxford.Variance
public import ProofAtlas.LiebOxford.EnergyLoss

/-!
# Energy of a measurable restriction

A two-variable indicator keeps the kernel inside the region occupied by a
piece. Its sample sum can then use the original particle labels even if
the number of particles inside the piece is random.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford.Local

open MeasureTheory Metric Set Finset
open scoped ENNReal

variable {N : ℕ}

abbrev Kernel := Point → Point → ℝ≥0∞

def keep (A : Set Point) (K : Kernel) (x y : Point) : ℝ≥0∞ := by
  classical
  exact if x ∈ A ∧ y ∈ A then K x y else 0

theorem measurable_keep {A : Set Point} (hA : MeasurableSet A) {K : Kernel}
    (hK : Measurable (Function.uncurry K)) : Measurable (Function.uncurry (keep A K)) :=
  Measurable.ite ((hA.preimage measurable_fst).inter (hA.preimage measurable_snd))
    hK measurable_const

def direct (L : Law N) (K : Kernel) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, K x y ∂volume.withDensity L.ρ ∂volume.withDensity L.ρ

def pairs (K : Kernel) (z : Configuration N) : ℝ≥0∞ :=
  ∑ i, ∑ j, if i < j then K (z i) (z j) else 0

def energy (L : Law N) (K : Kernel) : ℝ≥0∞ :=
  ∫⁻ z, pairs K z ∂L.P

theorem measurable_pairs {K : Kernel} (hK : Measurable (Function.uncurry K)) :
    Measurable (pairs (N := N) K) := by
  unfold pairs
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
  by_cases h : i < j
  · simp only [h, ite_true]
    exact hK.comp (show Measurable (fun z : Configuration N => (z i, z j)) by fun_prop)
  simp only [h, ite_false]
  exact measurable_const

theorem sum_diag (K : Kernel) (h : ∀ x y, K x y = K y x) (z : Configuration N) :
    ∑ i, ∑ j, K (z i) (z j) = 2 * pairs K z + ∑ i, K (z i) (z i) := by
  let w (i j : Fin N) := if i < j then K (z i) (z j) else 0
  have hd (i : Fin N) : K (z i) (z i) = ∑ j, if i = j then K (z i) (z j) else 0 := by simp
  have hs : 2 * pairs K z = ∑ i, ∑ j, (w i j + w j i) := by
    simp only [sum_add_distrib, two_mul]
    rw [sum_comm (f := fun i j => w j i)]
    rfl
  rw [hs, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hd i, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [w, hij, hij.ne, hij.not_gt]
  · simp [w, hij]
  simp [w, hij, hij.ne', hij.not_gt, h (z i) (z j)]

def remainder (r : ℝ) (x y : Point) := smeared r (y-x)

theorem measurable_remainder {r : ℝ} (hr : 0 < r) :
    Measurable (Function.uncurry (remainder r)) := by
  change Measurable (fun z : Point × Point => smeared r (z.2-z.1))
  simp_rw [smeared_factor hr]
  exact Measurable.lintegral_prod_right
    (((measurable_layerFactor.comp measurable_snd).mul
      (measurable_occupation hr measurable_snd measurable_fst.fst)).mul
      (measurable_occupation hr measurable_snd measurable_fst.snd))

theorem restricted_variance (L : Law N) {A : Set Point} (hA : MeasurableSet A)
    {r : ℝ} (hr : 0 < r) :
    direct L (keep A (remainder r)) ≤ 2 * energy L (keep A (remainder r)) +
      ENNReal.ofReal (12/(5*r)) * (volume.withDensity L.ρ) A := by
  classical
  let W (p : Layer) := A.indicator (occupation r p)
  have hW : Measurable (Function.uncurry W) :=
    (measurable_occupation hr measurable_fst measurable_snd).indicator (hA.preimage measurable_snd)
  let K := keep A (remainder r)
  have hK := measurable_keep hA (measurable_remainder hr)
  have hs (x y : Point) : K x y = K y x := by
    simp only [K, keep, remainder, smeared_factor hr, and_comm (a := y ∈ A)]
    simp_rw [mul_assoc, mul_comm (occupation r _ y) (occupation r _ x)]
  have he (x y : Point) :
      (∫⁻ p, layerFactor p * W p x * W p y ∂layerMeasure) = K x y := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp [W, K, keep, hx, hy, remainder, smeared_factor hr]
  let d := A.indicator (fun _ => ENNReal.ofReal (12/(5*r)))
  have hd : Measurable d := measurable_const.indicator hA
  have hd' (x : Point) : K x x = d x := by
    by_cases hx : x ∈ A <;> simp [d, K, keep, remainder, hx, smeared_zero hr]
  have h := L.variance hW
  simp_rw [he, sum_diag K hs, hd'] at h
  have hm : Measurable (fun z : Configuration N => ∑ i, d (z i)) :=
    Finset.measurable_sum _ (fun i _ => hd.comp (measurable_pi_apply i))
  rw [lintegral_add_right _ hm, lintegral_const_mul _ (measurable_pairs hK),
    ← L.intensity_integral hd, lintegral_indicator_const hA] at h
  exact h

@[fun_prop] theorem measurable_coulomb : Measurable (Function.uncurry coulomb) :=
  (measurable_fst.edist measurable_snd).inv

theorem direct_eq (L : Law N) {A : Set Point} (hA : MeasurableSet A) :
    direct L (keep A coulomb) / 2 = Grid.localDirect L.ρ A := by
  classical
  let _ := isFiniteMeasure_withDensity (show (∫⁻ x, L.ρ x) ≠ ∞ by rw [L.mass]; simp)
  have e (x : Point) : (∫⁻ y, keep A coulomb x y ∂volume.withDensity L.ρ) =
      A.indicator (fun x => ∫⁻ y in A, coulomb x y ∂volume.withDensity L.ρ) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, ← lintegral_indicator hA]
      simp [keep, hx, indicator]
    simp [keep, hx]
  unfold direct Grid.localDirect
  simp_rw [e]
  rw [lintegral_indicator hA, restrict_withDensity hA]
  have hm : Measurable (fun x => ∫⁻ y, coulomb x y ∂(volume.restrict A).withDensity L.ρ) := by
    rw [← restrict_withDensity hA]
    exact Measurable.lintegral_prod_right (f := coulomb) measurable_coulomb
  rw [lintegral_withDensity_eq_lintegral_mul _ L.measurable hm]
  congr 1
  refine lintegral_congr fun x => ?_
  have hc : Measurable (coulomb x) := (measurable_const.edist measurable_id).inv
  simp only [Pi.mul_apply]
  rw [lintegral_withDensity_eq_lintegral_mul _ L.measurable hc,
    ← lintegral_const_mul _ (L.measurable.mul hc)]
  simp only [mul_assoc, Pi.mul_apply]

theorem energy_eq (L : Law N) {A : Set Point} (hA : MeasurableSet A) :
    energy L (keep A coulomb) =
      ∫⁻ c, Transfer.pairEnergyAt c ∂Transfer.restrictLaw L A := by
  classical
  rw [Transfer.restrictLaw, lintegral_map Transfer.measurable_pairEnergyAt
    (Transfer.measurable_restrictConfig hA)]
  unfold energy
  refine lintegral_congr fun z => ?_
  simp only [Transfer.pairEnergyAt, Transfer.restrictConfig, sum_filter, pairs]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : z i ∈ A
  · simp only [hi, ite_true]
    refine sum_congr rfl fun j _ => ?_
    unfold keep coulomb
    split_ifs <;> simp_all
  simp [keep, hi]

end ProofAtlas.LiebOxford.Local
