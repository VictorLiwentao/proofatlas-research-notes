module

public import ProofAtlas.LiebOxford.Convolution

/-!
# A representation of the Coulomb kernel by intersections of balls

Parameterize the balls by reciprocal diameter t. The resulting integral
requires only a cubic polynomial on a bounded interval away from collisions.
The same formula holds at collisions, where its value is infinite.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Metric Set
open scoped ENNReal

private def poly (d t : ℝ) : ℝ := 1 - (3*d/2)*t + (d^3/2)*t^3

private theorem poly_nn {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) : 0 ≤ poly d t := by
  have he : poly d t = (1-d*t)^2 * (2+d*t)/2 := by unfold poly; ring
  rw [he]
  positivity

private theorem poly_integral {d : ℝ} (hd : 0 < d) :
    (∫⁻ t in Ioc 0 d⁻¹, ENNReal.ofReal (poly d t)) = ENNReal.ofReal (3/(8*d)) := by
  have hc : Continuous (poly d) := by unfold poly; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono (fun _ h => poly_nn hd.le h.1.le)),
    ← intervalIntegral.integral_of_le (inv_nonneg.mpr hd.le)]
  unfold poly
  rw [intervalIntegral.integral_add
        ((show Continuous (fun t : ℝ => 1 - (3*d/2)*t) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun t : ℝ => (d^3/2)*t^3) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun t : ℝ => (3*d/2)*t) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const_mul, integral_pow]
  congr 1
  norm_num
  field_simp
  ring

theorem coulomb_layers (x y : Point) :
    coulomb x y = ∫⁻ t in Ioi (0:ℝ),
      ENNReal.ofReal (8/3) * ENNReal.ofReal (overlap t⁻¹ (dist x y)) := by
  have h8 : ENNReal.ofReal (8/3) ≠ 0 := by positivity
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases h : x = y
  · subst y
    have he : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (overlap t⁻¹ (dist x x)) = 1 := by
      intro t ht
      have h' : 0 < t := ht
      simp [overlap, h'.le]
    rw [setLIntegral_congr_fun measurableSet_Ioi he, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioi, one_mul, ENNReal.mul_top h8, coulomb_self]
  have hd := dist_pos.mpr h
  have he : EqOn (fun t : ℝ => ENNReal.ofReal (overlap t⁻¹ (dist x y)))
      ((Ioc 0 (dist x y)⁻¹).indicator (fun t => ENNReal.ofReal (poly (dist x y) t))) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    simp only [overlap, indicator, mem_Ioc, ht', true_and, le_inv_comm₀ hd ht']
    split
    · congr 1
      unfold poly
      field_simp
    simp
  rw [setLIntegral_congr_fun measurableSet_Ioi he, setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self, poly_integral hd, coulomb, edist_dist,
    ← ENNReal.ofReal_inv_of_pos hd, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp

abbrev Layer := ℝ × Point

def layerMeasure : Measure Layer := (volume.restrict (Ioi (0:ℝ))).prod volume

instance : SFinite layerMeasure := by unfold layerMeasure; infer_instance

/-- Inverse volume times the normalization in the reciprocal-diameter integral. -/
def layerFactor (p : Layer) : ℝ≥0∞ :=
  ENNReal.ofReal (8/3) / volume (ball (0:Point) (p.1⁻¹/2))

def layerTest (p : Layer) (x : Point) : ℝ≥0∞ :=
  if dist p.2 x < p.1⁻¹/2 then 1 else 0

@[fun_prop] theorem measurable_layerTest :
    Measurable (Function.uncurry layerTest) := by
  exact Measurable.ite (measurableSet_lt ((measurable_fst.snd).dist measurable_snd)
    (by fun_prop : Measurable (fun p : Layer × Point => p.1.1⁻¹/2)))
    measurable_const measurable_const

@[fun_prop] theorem measurable_layerFactor : Measurable layerFactor := by
  unfold layerFactor
  simp_rw [EuclideanSpace.volume_ball_fin_three]
  fun_prop

theorem coulomb_factor (x y : Point) :
    coulomb x y = ∫⁻ p, layerFactor p * layerTest p x * layerTest p y ∂layerMeasure := by
  have mx (a : Point) : Measurable (fun p => layerTest p a) := by
    unfold layerTest
    exact Measurable.ite (measurableSet_lt (measurable_snd.dist measurable_const)
      (by fun_prop : Measurable (fun p : Layer => p.1⁻¹/2))) measurable_const measurable_const
  rw [coulomb_layers, layerMeasure,
    lintegral_prod (fun p => layerFactor p * layerTest p x * layerTest p y)
      ((measurable_layerFactor.mul (mx x)).mul (mx y)).aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have ha : 0 < t⁻¹ := by positivity
  let a := t⁻¹ / 2
  let c := ENNReal.ofReal (8/3) / volume (ball (0:Point) a)
  have he : (fun z : Point => layerFactor (t,z) * layerTest (t,z) x * layerTest (t,z) y) =
      (ball x a ∩ ball y a).indicator (fun _ => c) := by
    ext z
    simp only [layerFactor, layerTest, a, c, indicator, mem_inter_iff, mem_ball]
    split_ifs <;> simp_all
  change _ = ∫⁻ z, layerFactor (t,z) * layerTest (t,z) x * layerTest (t,z) y
  rw [he, lintegral_indicator_const (measurableSet_ball.inter measurableSet_ball)]
  unfold c a
  rw [volume_lens x y ha, ← mul_assoc, ENNReal.div_mul_cancel
    (measure_ball_pos _ _ (by positivity)).ne' measure_ball_ne_top]

end ProofAtlas.LiebOxford
