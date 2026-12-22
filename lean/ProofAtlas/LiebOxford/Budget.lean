module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The budget for adaptive localization

The deterministic estimate in Proposition 3.2 of the Lieb–Oxford manuscript.
We work on the parent piece with its restricted measure. The space of choices
of child is allowed to have infinite measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ProofAtlas.LiebOxford

/-- Density of the budget in the manuscript, in a form convenient for integration. -/
def budget (M r x : ℝ) : ℝ :=
  max (5 / M ^ (1/3 : ℝ) * x ^ (4/3 : ℝ) - 5 / (3*r) * x) 0

theorem budget_eq (M r x : ℝ) (hM : 0 < M) (hr : 0 < r) (hx : 0 ≤ x) :
    budget M r x = 5 / (3*r) * x * max (3*r*(x/M) ^ (1/3 : ℝ) - 1) 0 := by
  have hx4 : x ^ (4/3 : ℝ) = x ^ (1/3 : ℝ) * x := by
    rcases hx.eq_or_lt with h | h
    · subst x
      rw [Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0), mul_zero]
    · rw [show (4/3 : ℝ) = 1/3 + 1 by norm_num, Real.rpow_add_one h.ne']
  rw [budget, hx4, Real.div_rpow hx hM.le, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  congr 1
  field_simp

theorem budget_bound {M r x : ℝ} (hM : 0 < M) (hr : 0 < r) (hx : 0 ≤ x) :
    budget M r x ≤ 5 / M ^ (1/3 : ℝ) * x ^ (4/3 : ℝ) := by
  exact max_le (sub_le_self _ (by positivity)) (by positivity)

theorem budget_mono_radius {M r s x : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hx : 0 ≤ x) :
    budget M s x ≤ budget M r x := by
  exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) hx) _) le_rfl

/-- Sharp shortfall in the linear estimate, attained at y = 3/2. -/
theorem shortfall (y : ℝ) (hy : 0 ≤ y) :
    y^3 * (1 - (max (y-1) 0 - max (y-2) 0)) ≤ 27/16 := by
  rcases le_total y 1 with h | h
  · rw [max_eq_right (by linarith : y - 1 ≤ 0), max_eq_right (by linarith : y - 2 ≤ 0)]
    linarith [pow_le_pow_left₀ hy h 3]
  rw [max_eq_left (by linarith : 0 ≤ y - 1)]
  rcases le_total y 2 with h' | h'
  · rw [max_eq_right (by linarith : y - 2 ≤ 0)]
    linarith only [mul_nonneg (sq_nonneg (y - 3/2))
      (show 0 ≤ y^2 + y + 3/4 by positivity)]
  rw [max_eq_left (by linarith : 0 ≤ y - 2)]
  linarith

theorem budget_drop_pointwise {M r x : ℝ} (hM : 0 < M) (hr : 0 < r) (hx : 0 ≤ x) :
    5 / (3*r) * (x - M / (16*r^3)) ≤ budget M r x - budget M (r/2) x := by
  let y := 3*r*(x/M) ^ (1/3 : ℝ)
  have hcube : y^3 = 27*r^3*x/M := by
    have root : ((x/M) ^ (1/3 : ℝ))^3 = x/M := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    unfold y
    rw [mul_pow, root]
    ring
  have h := shortfall y (by unfold y; positivity)
  rw [hcube] at h
  have hl : x - M / (16*r^3) ≤ x * (max (y-1) 0 - max (y-2) 0) := by
    field_simp at h ⊢
    linarith
  rw [budget_eq M r x hM hr hx, budget_eq M (r/2) x hM (by positivity) hx,
      show 3*(r/2)*(x/M) ^ (1/3 : ℝ)-1 = (1/2)*(y-2) by unfold y; ring]
  have hm : max ((1/2)*(y-2)) 0 = (1/2)*max (y-2) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2), mul_zero]
  rw [hm, show 5/(3*(r/2)) = 2*(5/(3*r)) by field_simp]
  change _ ≤ 5/(3*r)*x*max (y-1) 0 - _
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 5/(3*r))]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}

theorem budget_integrable (M r : ℝ) (hρ : Integrable ρ μ)
    (hI : Integrable (fun x => ρ x ^ (4/3 : ℝ)) μ) :
    Integrable (fun x => budget M r (ρ x)) μ :=
  ((hI.const_mul _).sub (hρ.const_mul _)).sup (integrable_zero _ _ _)

theorem budget_total {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hn : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ μ)
    (hI : Integrable (fun x => ρ x ^ (4/3 : ℝ)) μ) :
    (∫ x, budget M r (ρ x) ∂μ) ≤ 5 / M ^ (1/3 : ℝ) * ∫ x, ρ x ^ (4/3 : ℝ) ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono (budget_integrable _ _ hρ hI) (hI.const_mul _)
    (fun x => budget_bound hM hr (hn x))

/-- The decrease even at the largest allowed child radius covers the diagonal
term from ball localization. The ambient measure is restricted to the parent. -/
theorem budget_drop [IsFiniteMeasure μ] {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hn : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ μ)
    (hI : Integrable (fun x => ρ x ^ (4/3 : ℝ)) μ)
    (hv : μ.real Set.univ ≤ 4 * Real.pi / 3 * r^3) (hm : M ≤ ∫ x, ρ x ∂μ) :
    6 * (∫ x, ρ x ∂μ) / (5*r) ≤
      (∫ x, budget M r (ρ x) ∂μ) - ∫ x, budget M (r/2) (ρ x) ∂μ := by
  rw [← integral_sub (budget_integrable _ _ hρ hI) (budget_integrable _ _ hρ hI)]
  refine le_trans ?_ (integral_mono
    ((hρ.sub (integrable_const (M / (16*r^3)))).const_mul (5/(3*r)))
    ((budget_integrable M r hρ hI).sub (budget_integrable M (r/2) hρ hI))
    (fun x => budget_drop_pointwise hM hr (hn x)))
  rw [integral_const_mul]
  simp only [Pi.sub_apply]
  rw [integral_sub hρ (integrable_const _), integral_const, smul_eq_mul]
  have hv' : μ.real Set.univ ≤ 21/5 * r^3 :=
    hv.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by positivity))
  have hcost : μ.real Set.univ * (M / (16*r^3)) ≤ 21/80 * M := by
    refine (mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ M / (16*r^3))).trans ?_
    field_simp
    linarith
  generalize μ.real Set.univ * (M / (16*r^3)) = loss at hcost ⊢
  apply (div_le_iff₀ (by positivity : 0 < 5*r)).mpr
  field_simp
  linarith

end ProofAtlas.LiebOxford
