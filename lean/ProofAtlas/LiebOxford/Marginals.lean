module

public import ProofAtlas.LiebOxford.Smoothing

/-!
# One-cell marginals and the expected cost of a pair of slots
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Set
open scoped ENNReal

namespace Grid

variable (g : Grid) (z : Point)

/-- Uniform draw from the cell before independent displacement. -/
def rawCell (i : g.Cell) := volume.withDensity (g.cellDensity z i)

/-- Density of one point drawn in cell i and displaced uniformly in the ball of radius s. -/
def marginal (i : g.Cell) := smooth (uniformBall g.s) (g.cellDensity z i)

def slotLaw (i : g.Cell) := volume.withDensity (g.marginal z i)

instance rawCell_prob (i : g.Cell) : IsProbabilityMeasure (g.rawCell z i) := by
  constructor
  rw [rawCell, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, cellDensity_mass]

theorem rawCell_mem (i : g.Cell) : ∀ᵐ x ∂g.rawCell z i, x ∈ g.cube z i := by
  have h := g.measurableSet_cube z i
  rw [ae_iff, rawCell]
  change (volume.withDensity (g.cellDensity z i)) (g.cube z i)ᶜ = 0
  rw [withDensity_apply _ h.compl]
  apply lintegral_eq_zero_iff (g.measurable_cellDensity z i) |>.mpr
  filter_upwards [ae_restrict_mem h.compl] with x hx
  exact indicator_of_notMem hx _

theorem measurable_marginal (i : g.Cell) : Measurable (g.marginal z i) := by
  have h := uniformBall_prob g.s_pos
  exact measurable_smooth (g.measurable_cellDensity z i)

instance slotLaw_prob (i : g.Cell) : IsProbabilityMeasure (g.slotLaw z i) := by
  have h := uniformBall_prob g.s_pos
  constructor
  rw [slotLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, marginal,
    smooth_mass (g.measurable_cellDensity z i), cellDensity_mass]

theorem slot_expectation (i : g.Cell) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂g.slotLaw z i) =
      ∫⁻ x, ∫⁻ u, f (x+u) ∂uniformBall g.s ∂g.rawCell z i := by
  have h := uniformBall_prob g.s_pos
  have hm : Measurable (fun x => ∫⁻ u, f (x+u) ∂uniformBall g.s) :=
    Measurable.lintegral_prod_right (f := fun x u => f (x+u))
      (hf.comp (measurable_fst.add measurable_snd))
  rw [slotLaw, lintegral_withDensity_eq_lintegral_mul _ (g.measurable_marginal z i) hf,
    rawCell, lintegral_withDensity_eq_lintegral_mul _ (g.measurable_cellDensity z i) hm]
  exact smooth_expectation (g.measurable_cellDensity z i) hf

/-- Expected interaction of two independent draws, including i = j. -/
def interaction (i j : g.Cell) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, coulomb x y ∂g.slotLaw z j ∂g.slotLaw z i

theorem interaction_eq (i j : g.Cell) :
    g.interaction z i j =
      ∫⁻ x, ∫⁻ y, ∫⁻ u, ∫⁻ v, coulomb (x+u) (y+v)
        ∂uniformBall g.s ∂uniformBall g.s ∂g.rawCell z j ∂g.rawCell z i := by
  have h := uniformBall_prob g.s_pos
  have hm : Measurable (fun x => ∫⁻ y, coulomb x y ∂g.slotLaw z j) :=
    Measurable.lintegral_prod_right (f := coulomb) (measurable_fst.edist measurable_snd).inv
  rw [interaction, slot_expectation g z i hm]
  apply lintegral_congr
  intro x
  rw [← lintegral_lintegral_swap (f := fun u y =>
    ∫⁻ v, coulomb (x+u) (y+v) ∂uniformBall g.s) (by
      apply Measurable.aemeasurable
      apply Measurable.lintegral_prod_right (f := fun p : Point × Point => fun v =>
        coulomb (x+p.1) (p.2+v))
      unfold Function.uncurry coulomb
      fun_prop)]
  apply lintegral_congr
  intro u
  exact slot_expectation g z j (f := fun y => coulomb (x+u) y)
    (measurable_const.edist measurable_id).inv

/-- The expected pair interaction lies between both rational grid kernels. -/
theorem interaction_bounds (i j : g.Cell) :
    ENNReal.ofReal (g.A i j) ≤ g.interaction z i j ∧
    g.interaction z i j ≤ ENNReal.ofReal (g.B i j) := by
  have he (v : ℝ≥0∞) : (∫⁻ _x, ∫⁻ _y, v ∂g.rawCell z j ∂g.rawCell z i) = v := by simp
  rw [interaction_eq, ← he (ENNReal.ofReal (g.A i j)), ← he (ENNReal.ofReal (g.B i j))]
  constructor <;> apply lintegral_mono_ae <;>
    filter_upwards [g.rawCell_mem z i] with x hx <;>
    apply lintegral_mono_ae <;>
    filter_upwards [g.rawCell_mem z j] with y hy
  · exact direct_realization hx hy
  · exact pair_realization hx hy

theorem smooth_histogram_eq (w : g.Word) (x : Point) :
    smooth (uniformBall g.s) (g.histogram z w) x =
      ∑ i, ENNReal.ofReal ((g.count w i : ℝ) / g.Q) * g.marginal z i x := by
  have h := uniformBall_prob g.s_pos
  have hm (i : g.Cell) : Measurable (fun u => g.cellDensity z i (x-u)) :=
    (g.measurable_cellDensity z i).comp (measurable_const.sub measurable_id)
  unfold smooth histogram
  rw [lintegral_finsetSum _ (fun i _ => (hm i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  exact lintegral_const_mul _ (hm i)

end Grid

end ProofAtlas.LiebOxford
