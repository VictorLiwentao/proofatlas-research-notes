module

public import ProofAtlas.LiebOxford.Problem
public import Mathlib.Probability.Independence.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetric finite mixtures of independent slots

This constructs fixed-count probability laws directly. Exchangeability
is imposed by a uniform permutation of the particle labels.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N Q : ℕ}

def averageLaw {α ι : Type*} [MeasurableSpace α] [Fintype ι] (P : ι → Measure α) :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, P i

section Average

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] (P : ι → Measure α)

theorem averageLaw_apply (A : Set α) :
    averageLaw P A = (∑ i, P i A) / Fintype.card ι := by
  rw [averageLaw, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    ENNReal.div_eq_inv_mul]

theorem averageLaw_lintegral (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂averageLaw P) = (∑ i, ∫⁻ x, f x ∂P i) / Fintype.card ι := by
  rw [averageLaw, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure,
    ENNReal.div_eq_inv_mul]

instance averageLaw_prob [Nonempty ι] [∀ i, IsProbabilityMeasure (P i)] :
    IsProbabilityMeasure (averageLaw P) := by
  constructor
  rw [averageLaw_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.div_self (by positivity) (by simp)

private theorem average_const [Nonempty ι] (c : ℝ≥0∞) :
    (∑ _i : ι, c) / Fintype.card ι = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.div_eq_inv_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

end Average

private theorem doubled_pairCost (x : Configuration N) :
    2 * pairCost x = ∑ i, ∑ j, if i ≠ j then coulomb (x i) (x j) else 0 := by
  let f := fun i j => if i < j then coulomb (x i) (x j) else 0
  have he : (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) =
      (∑ i, ∑ j, if i ≠ j then coulomb (x i) (x j) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hl | rfl | hg
    · simp [f, hl, hl.not_gt, hl.ne]
    · simp [f]
    · simp [f, hg, hg.not_gt, hg.ne', coulomb, edist_comm]
  rw [Finset.sum_comm (f := fun i j => f j i)] at he
  rw [two_mul]
  exact he

theorem pairCost_permute (σ : Equiv.Perm (Fin N)) (x : Configuration N) :
    pairCost (x ∘ σ) = pairCost x := by
  apply (ENNReal.mul_right_inj (by simp : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp
  rw [doubled_pairCost, doubled_pairCost]
  apply Fintype.sum_equiv σ
  intro i
  apply Fintype.sum_equiv σ
  intro j
  simp

private theorem measurable_permute (σ : Equiv.Perm (Fin N)) :
    Measurable (fun x : Configuration N => x ∘ σ) :=
  Measurable.of_eval (fun i => measurable_pi_apply (σ i))

def shuffle (P : Measure (Configuration N)) :=
  averageLaw (fun σ : Equiv.Perm (Fin N) => P.map (fun x => x ∘ σ))

instance shuffle_prob (P : Measure (Configuration N)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (shuffle P) := by
  have hp (σ : Equiv.Perm (Fin N)) : IsProbabilityMeasure (P.map (fun x => x ∘ σ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_permute σ).aemeasurable).mpr inferInstance
  exact averageLaw_prob _

theorem shuffle_symmetric (P : Measure (Configuration N)) (σ : Equiv.Perm (Fin N)) :
    (shuffle P).map (fun x => x ∘ σ) = shuffle P := by
  ext A hA
  rw [Measure.map_apply (measurable_permute σ) hA, shuffle, averageLaw_apply,
    averageLaw_apply]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight σ)
  intro τ
  rw [Measure.map_apply (measurable_permute τ) (hA.preimage (measurable_permute σ)),
    Measure.map_apply (measurable_permute _) hA]
  rfl

theorem shuffle_intensity (P : Measure (Configuration N)) {A : Set Point} (hA : MeasurableSet A) :
    (∑ i, shuffle P {x | x i ∈ A}) = ∑ i, P {x | x i ∈ A} := by
  simp only [shuffle, averageLaw_apply, ← ENNReal.sum_div]
  rw [Finset.sum_comm]
  have he (σ : Equiv.Perm (Fin N)) :
      (∑ i, P.map (fun x => x ∘ σ) {x | x i ∈ A}) = ∑ i, P {x | x i ∈ A} := by
    apply Fintype.sum_equiv σ
    intro i
    exact Measure.map_apply (measurable_permute σ) (hA.preimage (measurable_pi_apply i))
  simp_rw [he]
  exact average_const _

theorem shuffle_energy (P : Measure (Configuration N)) :
    pairEnergy (shuffle P) = pairEnergy P := by
  rw [pairEnergy, shuffle, averageLaw_lintegral]
  simp_rw [lintegral_map pairCost_measurable (measurable_permute _), pairCost_permute]
  exact average_const _

def mutualEnergy (P R : Measure Point) := ∫⁻ x, ∫⁻ y, coulomb x y ∂R ∂P

theorem mutualEnergy_comm (P R : Measure Point) [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    mutualEnergy P R = mutualEnergy R P := by
  rw [mutualEnergy, mutualEnergy, lintegral_lintegral_swap (f := coulomb)
    (measurable_fst.edist measurable_snd).inv.aemeasurable]
  exact lintegral_congr fun y => lintegral_congr fun x =>
    congrArg (·⁻¹) (edist_comm x y)

private theorem product_map {α : Type*} [MeasurableSpace α] (μ : Fin N → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] {i j : Fin N} (h : i ≠ j) :
    (Measure.pi μ).map (fun ω => (ω i, ω j)) = (μ i).prod (μ j) := by
  have hi : iIndepFun (fun (i : Fin N) (ω : Fin N → α) => ω i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (μ := μ) (fun _ => aemeasurable_id)
  have hp := (hi.indepFun h).map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (measurable_pi_apply _).aemeasurable
  exact hp.trans (congrArg₂ Measure.prod (measurePreserving_eval μ i).map_eq
    (measurePreserving_eval μ j).map_eq)

private theorem product_int {α : Type*} [MeasurableSpace α] (μ : Fin N → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] {i j : Fin N} (h : i ≠ j)
    {f : α → α → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x, f (x i) (x j) ∂Measure.pi μ) = ∫⁻ u, ∫⁻ v, f u v ∂μ j ∂μ i := by
  rw [lintegral_lintegral hf.aemeasurable, ← product_map μ h]
  exact (lintegral_map (g := fun ω : Fin N → α => (ω i, ω j)) (μ := Measure.pi μ) hf
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).symm

theorem product_pair (μ : Fin N → Measure Point) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : Fin N} (h : i ≠ j) :
    (∫⁻ x, coulomb (x i) (x j) ∂Measure.pi μ) = mutualEnergy (μ i) (μ j) := by
  exact product_int μ h (f := coulomb) (measurable_fst.edist measurable_snd).inv

theorem product_energy (μ : Fin N → Measure Point) [∀ i, IsProbabilityMeasure (μ i)] :
    pairEnergy (Measure.pi μ) =
      ∑ i, ∑ j, if i < j then mutualEnergy (μ i) (μ j) else 0 := by
  let d := fun i j (x : Configuration N) => if i < j then coulomb (x i) (x j) else 0
  have hd (i j) : Measurable (d i j) := by
    by_cases h : i < j
    · simp only [d, h, ite_true]
      exact ((measurable_pi_apply i).edist (measurable_pi_apply j)).inv
    · simp [d, h]
  unfold pairEnergy pairCost
  rw [lintegral_finsetSum _ (f := fun i x => ∑ j, d i j x)
    (fun i _ => Finset.measurable_sum _ fun j _ => hd i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_finsetSum _ (f := d i) (fun j _ => hd i j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j
  · simpa [d, h] using product_pair μ h.ne
  · simp [d, h]

variable (μ : Fin Q → Fin N → Measure Point)

/-- Draw a uniform row, sample all slots independently, permute uniformly. -/
def symmProduct := shuffle (averageLaw fun a => Measure.pi (μ a))

theorem symmProduct_prob (hQ : 0 < Q) [∀ a i, IsProbabilityMeasure (μ a i)] :
    IsProbabilityMeasure (symmProduct μ) := by
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  unfold symmProduct
  infer_instance

theorem symmProduct_symmetric (σ : Equiv.Perm (Fin N)) :
    (symmProduct μ).map (fun x => x ∘ σ) = symmProduct μ := shuffle_symmetric _ σ

theorem symmProduct_intensity [∀ a i, IsProbabilityMeasure (μ a i)] {A : Set Point}
    (hA : MeasurableSet A) :
    (∑ i, symmProduct μ {x | x i ∈ A}) = (∑ a, ∑ i, μ a i A) / Q := by
  rw [symmProduct, shuffle_intensity _ hA]
  simp only [averageLaw_apply, ← ENNReal.sum_div, Fintype.card_fin]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    (measurePreserving_eval (μ a) i).measure_preimage hA.nullMeasurableSet

theorem symmProduct_energy [∀ a i, IsProbabilityMeasure (μ a i)] :
    pairEnergy (symmProduct μ) =
      (∑ a, ∑ i, ∑ j, if i < j then mutualEnergy (μ a i) (μ a j) else 0) / Q := by
  rw [symmProduct, shuffle_energy, pairEnergy, averageLaw_lintegral, Fintype.card_fin]
  congr 1
  exact Finset.sum_congr rfl fun a _ => product_energy (μ a)

end ProofAtlas.LiebOxford
