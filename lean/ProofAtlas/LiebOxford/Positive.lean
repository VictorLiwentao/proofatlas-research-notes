module

public import ProofAtlas.LiebOxford.Layer
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Positive representation of the localization remainder

Averaging the Coulomb layers over two independent displacements turns
each ball indicator into a probability. This expresses the remainder as
an integral of products of identical nonnegative features.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Metric Set
open scoped ENNReal

def occupation (r : ℝ) (p : Layer) (x : Point) : ℝ≥0∞ :=
  ∫⁻ u, layerTest p (x+u) ∂uniformBall (r/2)

theorem measurable_test_at {A : Type*} [MeasurableSpace A] {p : A → Layer} {x : A → Point}
    (hp : Measurable p) (hx : Measurable x) :
    Measurable (fun a => layerTest (p a) (x a)) := by
  unfold layerTest
  exact Measurable.ite (measurableSet_lt (hp.snd.dist hx) (hp.fst.inv.div_const 2))
    measurable_const measurable_const

theorem measurable_occupation {r : ℝ} (hr : 0 < r)
    {A : Type*} [MeasurableSpace A] {p : A → Layer} {x : A → Point}
    (hp : Measurable p) (hx : Measurable x) :
    Measurable (fun a => occupation r (p a) (x a)) := by
  let := uniformBall_prob (half_pos hr)
  apply Measurable.lintegral_prod_right (f := fun a u => layerTest (p a) (x a+u))
  exact measurable_test_at (hp.comp measurable_fst) ((hx.comp measurable_fst).add measurable_snd)

theorem smeared_factor {r : ℝ} (hr : 0 < r) (x y : Point) :
    smeared r (y-x) =
      ∫⁻ p, layerFactor p * occupation r p x * occupation r p y ∂layerMeasure := by
  let σ := uniformBall (r/2)
  let : IsProbabilityMeasure σ := uniformBall_prob (half_pos hr)
  have hc (u v : Point) : coulomb (u-v) (y-x) = coulomb (x+u) (y+v) := by
    simp only [coulomb, edist_dist, dist_eq_norm]
    rw [show u-v-(y-x) = x+u-(y+v) by abel]
  let F (p : Layer) (z : Point × Point) :=
    layerFactor p * layerTest p (x+z.1) * layerTest p (y+z.2)
  have hf : Measurable (Function.uncurry F) := by
    exact ((measurable_layerFactor.comp measurable_fst).mul
      (measurable_test_at measurable_fst (measurable_const.add measurable_snd.fst))).mul
      (measurable_test_at measurable_fst (measurable_const.add measurable_snd.snd))
  calc
    smeared r (y-x) = ∫⁻ z, coulomb (x+z.1) (y+z.2) ∂σ.prod σ := by
      rw [lintegral_prod _ (by unfold coulomb; fun_prop)]
      simp only [smeared, hc, σ]
    _ = ∫⁻ p, ∫⁻ z, F p z ∂σ.prod σ ∂layerMeasure := by
      rw [lintegral_lintegral_swap hf.aemeasurable]
      exact lintegral_congr fun z => coulomb_factor (x+z.1) (y+z.2)
    _ = _ := by
      apply lintegral_congr
      intro p
      have hx : Measurable (fun u : Point => layerTest p (x+u)) :=
        measurable_test_at measurable_const (measurable_const.add measurable_id)
      have hy : Measurable (fun v : Point => layerTest p (y+v)) :=
        measurable_test_at measurable_const (measurable_const.add measurable_id)
      have h := lintegral_prod_mul (μ := σ) (ν := σ)
        (hx.const_mul (layerFactor p)).aemeasurable hy.aemeasurable
      rw [lintegral_const_mul _ hx] at h
      exact h

end ProofAtlas.LiebOxford
