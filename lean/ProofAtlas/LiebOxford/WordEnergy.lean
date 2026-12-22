module

public import ProofAtlas.LiebOxford.Marginals

/-!
# Direct and pair sums for arrays of independent slots
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford.Grid

open MeasureTheory
open scoped ENNReal

variable (g : Grid) (z : Point) (w : g.Word)

/-- Density of the independently displaced array, with the row chosen uniformly. -/
def wordDensity := smooth (uniformBall g.s) (g.histogram z w)

theorem measurable_wordDensity : Measurable (g.wordDensity z w) := by
  have hp := uniformBall_prob g.s_pos
  exact measurable_smooth (g.measurable_histogram z w)

theorem wordDensity_moment : densityMoment (g.wordDensity z w) ≤ ENNReal.ofReal (g.H w) := by
  have hp := uniformBall_prob g.s_pos
  exact g.smoothed_histogram_moment z w

theorem word_expectation {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, g.wordDensity z w x * f x) = ∑ i,
      ENNReal.ofReal ((g.count w i : ℝ) / g.Q) * ∫⁻ x, f x ∂g.slotLaw z i := by
  unfold wordDensity
  simp_rw [smooth_histogram_eq, Finset.sum_mul, mul_assoc]
  rw [lintegral_finsetSum _ (f := fun i x => ENNReal.ofReal ((g.count w i : ℝ) / g.Q) * (g.marginal z i x * f x)) (fun i _ => ((g.measurable_marginal z i).mul hf).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [slotLaw, lintegral_withDensity_eq_lintegral_mul _ (g.measurable_marginal z i) hf]
  exact lintegral_const_mul _ ((g.measurable_marginal z i).mul hf)

theorem word_direct_eq :
    directEnergy (g.wordDensity z w) =
      (∑ i, ∑ j, ENNReal.ofReal ((g.count w i : ℝ) / g.Q) *
        ENNReal.ofReal ((g.count w j : ℝ) / g.Q) * g.interaction z i j) / 2 := by
  let ρ := g.wordDensity z w
  let U := fun x => ∫⁻ y, ρ y * coulomb x y
  have hρ : Measurable ρ := g.measurable_wordDensity z w
  have hU : Measurable U := by
    refine Measurable.lintegral_prod_right (f := fun x y => ρ y * coulomb x y) ?_
    unfold Function.uncurry coulomb
    fun_prop
  have hslot (j : g.Cell) : Measurable (fun x => ∫⁻ y, coulomb x y ∂g.slotLaw z j) :=
    Measurable.lintegral_prod_right (f := coulomb) (measurable_fst.edist measurable_snd).inv
  have he (x : Point) : (∫⁻ y, ρ x * ρ y * coulomb x y) = ρ x * U x := by
    simp_rw [mul_assoc]
    exact lintegral_const_mul _ (hρ.mul (measurable_const.edist measurable_id).inv)
  have hw (x : Point) : U x = ∑ j, ENNReal.ofReal ((g.count w j : ℝ) / g.Q) *
      ∫⁻ y, coulomb x y ∂g.slotLaw z j :=
    g.word_expectation z w (f := fun y => coulomb x y) (measurable_const.edist measurable_id).inv
  change (∫⁻ x, ∫⁻ y, ρ x * ρ y * coulomb x y) / 2 = _
  simp_rw [he]
  rw [show ρ = g.wordDensity z w from rfl, word_expectation g z w hU]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [hw]
  rw [lintegral_finsetSum _ (fun j _ => (hslot j).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, lintegral_const_mul _ (hslot j)]
  rfl

/-- Realization, direct term of §5, without a finite precision approximation. -/
theorem word_direct_lower :
    ENNReal.ofReal ((g.directSum w : ℝ) / (2 * (g.Q : ℝ)^2)) ≤
    directEnergy (g.wordDensity z w) := by
  have hq : 0 < (g.Q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt g.hQ
  have ha (i j : g.Cell) : 0 < (g.A i j : ℝ) := by exact_mod_cast g.A_pos i j
  rw [word_direct_eq, show (g.directSum w : ℝ) / (2 * (g.Q : ℝ)^2) =
    ((g.directSum w : ℝ) / (g.Q : ℝ)^2) / 2 by ring, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]
  apply ENNReal.div_le_div_right
  unfold directSum
  push_cast
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (by
    intro i _
    apply div_nonneg _ (sq_nonneg _)
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (ha i j).le)]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (by
    intro j _
    have h := ha i j
    positivity)]
  apply Finset.sum_le_sum
  intro j _
  rw [show (g.count w i : ℝ) * g.count w j * (g.A i j : ℝ) / (g.Q : ℝ)^2 =
      (g.count w i : ℝ) / g.Q * ((g.count w j : ℝ) / g.Q) * (g.A i j : ℝ) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (g.interaction_bounds z i j).1 zero_le

/-- Interaction of two occupied slots. An empty slot has no interaction. -/
def activePair : Option g.Cell → Option g.Cell → ℝ≥0∞
  | some i, some j => g.interaction z i j
  | _, _ => 0

def activeCost (w : g.Word) : ℝ≥0∞ :=
  (∑ a, ∑ u, ∑ v, if u < v then g.activePair z (w a u) (w a v) else 0) / g.Q

theorem B_pos (i j : g.Cell) : 0 < g.B i j := by
  have hs := g.hs
  unfold B
  positivity

theorem activeCost_upper : g.activeCost z w ≤ ENNReal.ofReal ((g.pairSum w : ℝ) / g.Q) := by
  have hq : 0 < (g.Q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt g.hQ
  have hp (i j : Option g.Cell) : 0 ≤ (g.pair i j : ℝ) := by
    cases i <;> cases j <;> simp [pair, (g.B_pos _ _).le]
  have hn (a : Fin g.Q) (u v : Fin g.K) :
      0 ≤ if u < v then (g.pair (w a u) (w a v) : ℝ) else 0 := by
    split
    · exact hp _ _
    · exact le_rfl
  rw [activeCost, ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_natCast]
  apply ENNReal.div_le_div_right
  unfold pairSum
  push_cast
  simp only [apply_ite Rat.cast, Rat.cast_zero]
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ =>
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hn a u v)]
  apply Finset.sum_le_sum
  intro a _
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg fun v _ => hn a u v)]
  apply Finset.sum_le_sum
  intro u _
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => hn a u v)]
  apply Finset.sum_le_sum
  intro v _
  split
  · cases w a u <;> cases w a v <;> simp [activePair, pair]
    exact (g.interaction_bounds z _ _).2
  · simp

end ProofAtlas.LiebOxford.Grid
