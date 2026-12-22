module

public import ProofAtlas.LiebOxford.WordEnergy
public import ProofAtlas.LiebOxford.Cloud

/-!
# Filling empty slots with independent points in a remote ball

The padded word gives a symmetric law on exactly K slots. Its density is
the sum of the smoothed histogram and the expected missing count times
the cloud density. Their supports are disjoint.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford.Grid

open MeasureTheory Set Metric
open scoped ENNReal

variable (g : Grid)

/-- Auxiliary ball center in Proposition 5.2, with the original cube at the origin. -/
def remote (T : ℝ) : Point :=
  WithLp.toLp 2 ![(g.h : ℝ)*g.side + g.s + 2*T, 0, 0]

def slot (T : ℝ) : Option g.Cell → Measure Point
  | none => cloudLaw (g.remote T) T
  | some i => g.slotLaw 0 i

theorem slot_prob {T : ℝ} (hT : 0 < T) (i : Option g.Cell) :
    IsProbabilityMeasure (g.slot T i) := by
  cases i
  · exact cloud_prob _ hT
  · exact slotLaw_prob _ _ _

variable (w : g.Word)

/-- Probability law before imposing the density and finiteness checks. -/
def padded (T : ℝ) : Measure (Configuration g.K) :=
  symmProduct (fun a i => g.slot T (w a i))

theorem padded_prob {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (g.padded w T) := by
  have hp (a i) := g.slot_prob hT (w a i)
  exact symmProduct_prob _ (Nat.zero_lt_of_lt g.hQ)

def missing : ℝ≥0∞ :=
  (∑ a, ∑ i, if w a i = none then (1 : ℝ≥0∞) else 0) / g.Q

theorem missing_le : g.missing w ≤ ENNReal.ofReal (g.K : ℝ) := by
  have hq := Nat.zero_lt_of_lt g.hQ
  rw [missing, ENNReal.ofReal_natCast, ENNReal.div_le_iff (by positivity) (by simp)]
  calc
    _ ≤ ∑ _a : Fin g.Q, ∑ _i : Fin g.K, (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro i _
      split <;> simp
    _ = _ := by simp [mul_comm]

def paddedDensity (T : ℝ) (x : Point) :=
  g.wordDensity 0 w x + g.missing w * cloudDensity (g.remote T) T x

theorem measurable_paddedDensity (T : ℝ) : Measurable (g.paddedDensity w T) :=
  (g.measurable_wordDensity 0 w).add ((measurable_cloudDensity _ _).const_mul _)

theorem wordDensity_vanish {x : Point}
    (hx : (g.h : ℝ)*g.side + g.s ≤ x 0) : g.wordDensity 0 w x = 0 := by
  unfold wordDensity smooth
  have he (u : Point) (hu : ‖u‖ < (g.s : ℝ)) : g.histogram 0 w (x-u) = 0 := by
    have hub : u 0 ≤ ‖u‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u 0)
    unfold histogram
    apply Finset.sum_eq_zero
    intro i _
    have hnot : x-u ∉ g.cube 0 i := by
      intro hi
      have hl := ((g.mem_cube 0 (x-u) i).mp hi 0).2
      have hi' : (g.index i 0 : ℝ) + 1 ≤ g.side := by
        change (i.1.val : ℝ) + 1 ≤ g.side
        exact_mod_cast i.1.isLt
      change x 0 - u 0 < (0 : ℝ) + g.h * ((g.index i 0 : ℝ) + 1) at hl
      linarith [mul_le_mul_of_nonneg_left hi' g.h_pos.le]
    rw [cellDensity, indicator_of_notMem hnot, mul_zero]
  exact (lintegral_congr_ae ((uniformBall_support g.s).mono he)).trans lintegral_zero_fun

theorem padded_moment {T : ℝ} (hT : 0 < T) :
    densityMoment (g.paddedDensity w T) ≤ ENNReal.ofReal (g.H w + (g.K : ℝ)^2 / T) := by
  let f := g.wordDensity 0 w
  let d := fun x => g.missing w * cloudDensity (g.remote T) T x
  have he (x : Point) : (g.paddedDensity w T x) ^ (4/3 : ℝ) =
      (f x) ^ (4/3 : ℝ) + (d x) ^ (4/3 : ℝ) := by
    change (f x + d x) ^ (4/3 : ℝ) = _
    by_cases h : x ∈ ball (g.remote T) T
    · have hx := (PiLp.dist_apply_le x (g.remote T) 0).trans_lt (mem_ball.mp h)
      rw [Real.dist_eq, abs_lt] at hx
      have hl : (g.h : ℝ)*g.side + g.s ≤ x 0 := by
        have h₁ : -T < x 0 - ((g.h : ℝ)*g.side + g.s + 2*T) := hx.1
        linarith
      simp [f, g.wordDensity_vanish w hl,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4/3)]
    · simp [d, cloudDensity, h, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4/3)]
  rw [ENNReal.ofReal_add (g.H_nonneg w) (by positivity)]
  unfold densityMoment
  simp_rw [he]
  rw [lintegral_add_left ((g.measurable_wordDensity 0 w).pow_const (4/3 : ℝ))]
  exact add_le_add (g.wordDensity_moment 0 w) (cloud_moment _
    (by exact_mod_cast g.hK : (1 : ℝ) ≤ g.K) hT (g.missing_le w))

private theorem average_slots (T : ℝ) (A : Set Point) :
    (∑ a, ∑ i, g.slot T (w a i) A) / (g.Q : ℝ≥0∞) =
    (∑ c, ENNReal.ofReal ((g.count w c : ℝ) / g.Q) * g.slotLaw 0 c A) +
    g.missing w * cloudLaw (g.remote T) T A := by
  classical
  have hq : (0 : ℝ) < g.Q := by exact_mod_cast Nat.zero_lt_of_lt g.hQ
  have he (v : Option g.Cell) : g.slot T v A =
      (∑ c : g.Cell, (if v = some c then (1 : ℝ≥0∞) else 0) * g.slotLaw 0 c A) +
      (if v = none then (1 : ℝ≥0∞) else 0) * cloudLaw (g.remote T) T A := by
    cases v with
    | none => simp [slot]
    | some i => simp [slot, ite_mul]
  simp_rw [he, Finset.sum_add_distrib]
  rw [ENNReal.div_eq_inv_mul, mul_add]
  congr 1
  · simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin g.K))
      (t := Finset.univ (α := g.Cell))]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin g.Q)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp_rw [← Finset.sum_mul]
    rw [ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.div_eq_inv_mul, mul_assoc, count]
    simp
  · simp_rw [← Finset.sum_mul]
    rw [missing, ENNReal.div_eq_inv_mul, mul_assoc]

theorem padded_intensity {T : ℝ} (hT : 0 < T) {A : Set Point} (hA : MeasurableSet A) :
    (volume.withDensity (g.paddedDensity w T)) A = ∑ i, g.padded w T {x | x i ∈ A} := by
  have hp (a i) := g.slot_prob hT (w a i)
  rw [padded, symmProduct_intensity _ hA, average_slots,
    withDensity_apply _ hA]
  unfold paddedDensity
  rw [lintegral_add_left (g.measurable_wordDensity 0 w),
    lintegral_const_mul _ (measurable_cloudDensity _ _), cloudLaw, withDensity_apply _ hA]
  congr 1
  have he := g.word_expectation 0 w (f := A.indicator 1)
    (measurable_const.indicator hA)
  simpa only [← Set.indicator_mul_right A, Pi.one_apply, mul_one,
    lintegral_indicator hA, lintegral_indicator_one hA, setLIntegral_const, one_mul] using he

end ProofAtlas.LiebOxford.Grid
