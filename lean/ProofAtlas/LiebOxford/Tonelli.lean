module

public import ProofAtlas.LiebOxford.Cover

/-!
# Splitting the two nonnegative energies separately

Kernel identities are lifted through the two integral operators before
any conversion to real numbers. In particular, no cancellation involving
infinities or assumption about the number of children is needed.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford.Local

open MeasureTheory Set Finset
open scoped ENNReal

variable {N : ℕ} {A : Set Point} {r : ℝ}

def retained (A : Set Point) (r : ℝ) (p : Layer) : Kernel :=
  keep (A ∩ child r p) coulomb

theorem measurable_retained (hA : MeasurableSet A) {X : Type*} [MeasurableSpace X]
    {p : X → Layer} {x y : X → Point} (hp : Measurable p) (hx : Measurable x)
    (hy : Measurable y) : Measurable (fun a => retained A r (p a) (x a) (y a)) := by
  have hm {f : X → Point} (hf : Measurable f) :
      MeasurableSet {a | f a ∈ A ∩ child r (p a)} :=
    (hA.preimage hf).inter (measurableSet_lt (hf.dist hp.snd)
      ((measurable_const.mul (hp.fst.min measurable_const)).div_const _))
  exact Measurable.ite ((hm hx).inter (hm hy)) (hx.edist hy).inv measurable_const

theorem direct_prod (L : Law N) {K : Kernel} (hK : Measurable (Function.uncurry K)) :
    direct L K =
      ∫⁻ z, K z.1 z.2 ∂(volume.withDensity L.ρ).prod (volume.withDensity L.ρ) := by
  let _ := isFiniteMeasure_withDensity (show (∫⁻ x, L.ρ x) ≠ ∞ by rw [L.mass]; simp)
  exact (lintegral_prod _ hK.aemeasurable).symm

theorem split_direct (L : Law N) (hA : MeasurableSet A) (hr : 0 < r) :
    Measurable (fun p => direct L (retained A r p)) ∧
    direct L (keep A coulomb) =
      (∫⁻ p, direct L (retained A r p) ∂cover r) + direct L (keep A (remainder r)) := by
  let _ := isFiniteMeasure_withDensity (show (∫⁻ x, L.ρ x) ≠ ∞ by rw [L.mass]; simp)
  have hm : Measurable (Function.uncurry fun p (z : Point × Point) =>
      retained A r p z.1 z.2) :=
    measurable_retained hA measurable_fst measurable_snd.fst measurable_snd.snd
  have hk (p : Layer) : Measurable (Function.uncurry (retained A r p)) :=
    measurable_retained hA measurable_const measurable_fst measurable_snd
  simp_rw [fun p => direct_prod L (hk p)]
  refine ⟨hm.lintegral_prod_right, ?_⟩
  have hu : Measurable (fun z : Point × Point => keep A (remainder r) z.1 z.2) :=
    measurable_keep hA (measurable_remainder hr)
  rw [direct_prod L (measurable_keep hA measurable_coulomb), direct_prod L (K := keep A (remainder r)) hu,
    lintegral_lintegral_swap hm.aemeasurable, ← lintegral_add_right _ hu]
  exact lintegral_congr fun z => split_keep hr A z.1 z.2

theorem average_pairs (z : Configuration N) (hA : MeasurableSet A) (hr : 0 < r) :
    pairs (keep A coulomb) z =
      (∫⁻ p, pairs (retained A r p) z ∂cover r) + pairs (keep A (remainder r)) z := by
  let f (i j : Fin N) (p : Layer) := if i < j then retained A r p (z i) (z j) else 0
  have hf (i j : Fin N) : Measurable (f i j) := by
    unfold f
    by_cases h : i < j
    · simp only [h, ite_true]
      exact measurable_retained hA measurable_id measurable_const measurable_const
    simp only [h, ite_false]
    exact measurable_const
  unfold pairs
  rw [lintegral_finsetSum univ (f := fun i p => ∑ j, f i j p)
    (fun i _ => Finset.measurable_sum _ (fun j _ => hf i j)), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [lintegral_finsetSum univ (f := f i) (fun j _ => hf i j), ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i < j
  · simp only [f, h, ite_true]
    exact split_keep hr A (z i) (z j)
  simp [f, h]

theorem split_energy (L : Law N) (hA : MeasurableSet A) (hr : 0 < r) :
    Measurable (fun p => energy L (retained A r p)) ∧
    energy L (keep A coulomb) =
      (∫⁻ p, energy L (retained A r p) ∂cover r) + energy L (keep A (remainder r)) := by
  let _ := L.prob
  have hm : Measurable (Function.uncurry fun p (z : Configuration N) =>
      pairs (retained A r p) z) := by
    unfold Function.uncurry pairs
    refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
    by_cases h : i < j
    · simp only [h, ite_true]
      exact measurable_retained hA measurable_fst ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply j).comp measurable_snd)
    simp only [h, ite_false]
    exact measurable_const
  unfold energy
  refine ⟨hm.lintegral_prod_right, ?_⟩
  have hu := measurable_pairs (N := N) (measurable_keep hA (measurable_remainder hr))
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_add_right _ hu]
  exact lintegral_congr fun z => average_pairs z hA hr

end ProofAtlas.LiebOxford.Local
