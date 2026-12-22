module

public import ProofAtlas.LiebOxford.Restricted

/-!
# The weighted family of balls for Lemma 3.1

The parameter measure has infinite total mass. Each point is covered with
weight one, and two points are covered with the averaged lens fraction.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford.Local

open MeasureTheory Metric Set
open scoped ENNReal

def child (r : ℝ) (p : Layer) := ball p.2 (r * min p.1 1 / 2)

theorem child_subset {r : ℝ} (hr : 0 < r) (p : Layer) :
    child r p ⊆ ball p.2 (r/2) :=
  ball_subset_ball (by gcongr; exact mul_le_of_le_one_right hr.le (min_le_right _ _))

theorem measurable_child (r : ℝ) : MeasurableSet {q : Layer × Point | q.2 ∈ child r q.1} :=
  measurableSet_lt (measurable_snd.dist measurable_fst.snd)
    ((measurable_const.mul (measurable_fst.fst.min measurable_const)).div_const _)

def factor (r : ℝ) (p : Layer) : ℝ≥0∞ :=
  ENNReal.ofReal (weight p.1) / volume (ball (0:Point) (r*p.1/2))

@[fun_prop] theorem measurable_factor (r : ℝ) : Measurable (factor r) := by
  unfold factor weight
  simp_rw [EuclideanSpace.volume_ball_fin_three]
  fun_prop

def cover (r : ℝ) : Measure Layer :=
  ((volume.restrict (Ioc (0:ℝ) 1)).prod volume).withDensity (factor r)

instance (r : ℝ) : SFinite (cover r) := by unfold cover; infer_instance

theorem overlap_integral {r : ℝ} (hr : 0 < r) (K : Kernel) (x y : Point) :
    (∫⁻ p, keep (child r p) K x y ∂cover r) =
      ∫⁻ u in Ioc (0:ℝ) 1,
        ENNReal.ofReal (weight u) * ENNReal.ofReal (overlap (r*u) (dist x y)) * K x y := by
  classical
  have hm (v : Point) : MeasurableSet {p : Layer | v ∈ child r p} :=
    measurableSet_lt (measurable_const.dist measurable_snd)
      ((measurable_const.mul (measurable_fst.min measurable_const)).div_const _)
  have hk : Measurable (fun p => keep (child r p) K x y) :=
    Measurable.ite ((hm x).inter (hm y)) measurable_const measurable_const
  rw [cover, lintegral_withDensity_eq_lintegral_mul _ (measurable_factor r) hk,
    lintegral_prod _ ((measurable_factor r).mul hk).aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro u hu
  let a := r*u/2
  have ha : 0 < r*u := mul_pos hr hu.1
  have he (z : Point) : factor r (u,z) * keep (child r (u,z)) K x y =
      (ball x a ∩ ball y a).indicator
        (fun _ => (ENNReal.ofReal (weight u) / volume (ball (0:Point) a)) * K x y) z := by
    simp only [keep, factor, child, indicator, min_eq_left hu.2, mem_ball, mem_inter_iff, a,
      dist_comm x z, dist_comm y z]
    split <;> simp_all
  simp only [Pi.mul_apply, he]
  rw [lintegral_indicator_const (measurableSet_ball.inter measurableSet_ball)]
  unfold a
  rw [volume_lens x y ha, mul_right_comm _ (K x y), ← mul_assoc,
    ENNReal.div_mul_cancel (measure_ball_pos _ _ (half_pos ha)).ne' measure_ball_ne_top]

theorem cover_point {r : ℝ} (hr : 0 < r) (x : Point) :
    cover r {p | x ∈ child r p} = 1 := by
  classical
  have h := overlap_integral hr (fun _ _ => 1) x x
  have he : (fun p => keep (child r p) (fun _ _ => 1) x x) =
      {p : Layer | x ∈ child r p}.indicator (fun _ => (1:ℝ≥0∞)) := by
    ext p
    simp [keep, indicator]
  have hm : MeasurableSet {p : Layer | x ∈ child r p} :=
    measurableSet_lt (measurable_const.dist measurable_snd)
      ((measurable_const.mul (measurable_fst.min measurable_const)).div_const _)
  rw [he, lintegral_indicator_const hm, one_mul, dist_self] at h
  rw [h]
  refine Eq.trans ?_ weight_integral
  refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  simp [overlap, (mul_pos hr hu.1).le]

theorem split_keep {r : ℝ} (hr : 0 < r) (A : Set Point) (x y : Point) :
    keep A coulomb x y =
      (∫⁻ p, keep (A ∩ child r p) coulomb x y ∂cover r) + keep A (remainder r) x y := by
  classical
  by_cases h : x ∈ A ∧ y ∈ A
  · have he (p : Layer) : keep (A ∩ child r p) coulomb x y = keep (child r p) coulomb x y := by
      simp [keep, h.1, h.2]
    simp_rw [he]
    rw [overlap_integral hr]
    simp only [keep, h, true_and, ite_true, remainder]
    have e : coulomb 0 (y-x) = coulomb x y := by
      simp [coulomb, edist_dist, dist_eq_norm]
    simpa only [e, ← dist_eq_norm, dist_comm y x] using split_coulomb hr (y-x)
  have he (p : Layer) : keep (A ∩ child r p) coulomb x y = 0 := by
    unfold keep
    split
    · rename_i hh
      exact (h ⟨hh.1.1, hh.2.1⟩).elim
    rfl
  simp_rw [he]
  simp [keep, h]

end ProofAtlas.LiebOxford.Local
