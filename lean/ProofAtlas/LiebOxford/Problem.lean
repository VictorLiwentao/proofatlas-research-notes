module

public import ProofAtlas.LiebOxford.Formula
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Continuum formulation of ProofAtlas 378

Energies use nonnegative extended integrals. In particular the pair kernel
is infinite at coincidences. Only the finite terms are converted to reals
in the energy inequality.
-/

@[expose] public section

noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Filter
open scoped ENNReal

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Configuration (N : ℕ) := Fin N → Point

/-- Coulomb kernel with the correct diagonal convention. -/
def coulomb (x y : Point) : ℝ≥0∞ := (edist x y)⁻¹

@[simp] theorem coulomb_self (x : Point) : coulomb x x = ∞ := by simp [coulomb]

def directEnergy (ρ : Point → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, ∫⁻ y, ρ x * ρ y * coulomb x y) / 2

def densityMoment (ρ : Point → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, (ρ x) ^ (4 / 3 : ℝ)

variable {N : ℕ}

def pairCost (x : Configuration N) : ℝ≥0∞ :=
  ∑ i, ∑ j, if i < j then coulomb (x i) (x j) else 0

def pairEnergy (P : Measure (Configuration N)) : ℝ≥0∞ := ∫⁻ x, pairCost x ∂P

theorem pairCost_measurable : Measurable (pairCost (N := N)) := by
  unfold pairCost
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
  by_cases h : i < j
  · simp only [h, ite_true, coulomb]
    exact ((measurable_pi_apply i).edist (measurable_pi_apply j)).inv
  · simp only [h, ite_false]
    exact measurable_const

theorem collision_cost {x : Configuration N} {i j : Fin N} (hij : i < j) (h : x i = x j) :
    pairCost x = ∞ := by
  apply top_unique
  unfold pairCost
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
  simp [hij, h]

/-- Admissible laws include a density representative of the expected counting measure. -/
structure Law (N : ℕ) where
  P : Measure (Configuration N)
  prob : IsProbabilityMeasure P
  symmetric : ∀ σ : Equiv.Perm (Fin N), P.map (fun x => x ∘ σ) = P
  ρ : Point → ℝ≥0∞
  measurable : Measurable ρ
  intensity : ∀ A, MeasurableSet A →
    (volume.withDensity ρ) A = ∑ i, P {x | x i ∈ A}
  direct_finite : directEnergy ρ ≠ ∞
  pair_finite : pairEnergy P ≠ ∞
  moment_finite : densityMoment ρ ≠ ∞

namespace Law

variable (L : Law N)

/-- The total mass is the particle number, even for correlated configurations. -/
theorem mass : (∫⁻ x, L.ρ x) = N := by
  let _ := L.prob
  simpa [withDensity_apply] using L.intensity Set.univ MeasurableSet.univ

theorem density_finite : ∀ᵐ x, L.ρ x < ∞ :=
  ae_lt_top L.measurable (by rw [L.mass]; simp)

theorem moment_pos (hN : 0 < N) : 0 < (densityMoment L.ρ).toReal := by
  refine ENNReal.toReal_pos ?_ L.moment_finite
  intro h
  have hm : Measurable (fun x => (L.ρ x) ^ (4 / 3 : ℝ)) :=
    L.measurable.pow_const _
  have hz : L.ρ =ᵐ[volume] 0 := by
    filter_upwards [(lintegral_eq_zero_iff hm).mp h] with x hx
    exact (ENNReal.rpow_eq_zero_iff_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).mp hx
  have he := (lintegral_eq_zero_iff L.measurable).mpr hz
  rw [L.mass] at he
  exact (Nat.cast_ne_zero.mpr hN.ne') he

/-- Finite expected Coulomb cost forces distinct positions almost surely. -/
theorem collision_free : ∀ᵐ x ∂L.P, Function.Injective x := by
  filter_upwards [ae_lt_top pairCost_measurable L.pair_finite] with x hx
  intro i j h
  rcases lt_trichotomy i j with hl | he | hg
  · exact (hx.ne (collision_cost hl h)).elim
  · exact he
  · exact (hx.ne (collision_cost hg h.symm)).elim

/-- The indirect energy is W − D. -/
def indirectEnergy : ℝ := (pairEnergy L.P).toReal - (directEnergy L.ρ).toReal

end Law

/-- The full, uniform-in-N energy inequality. -/
def ValidConstant (C : ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ L : Law N, -C * (densityMoment L.ρ).toReal ≤ L.indirectEnergy

/-- Statement of the proposed effective solution, retained as an open proof target. -/
def EffectiveFormula : Prop :=
  ∃ C : ℝ, IsLeast {c | ValidConstant c} C ∧
    (∀ n : ℕ, 1 ≤ n → (b n : ℝ) ≤ C ∧ C ≤ (b n : ℝ) + 12 / 2^n ∧
      ∃ L : Law (3 * 2^(3*n)), L.indirectEnergy < -(b n : ℝ) * (densityMoment L.ρ).toReal) ∧
    Summable (fun n : ℕ => |(b (n+2) : ℝ) - b (n+1)|) ∧
    HasSum (fun n : ℕ => (b (n+2) : ℝ) - b (n+1)) (C - b 1)

end ProofAtlas.LiebOxford
