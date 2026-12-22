module

public import ProofAtlas.LiebOxford.Snapping
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Translated boxes in §6.1 of the Lieb–Oxford draft

A single shift parameter suffices. Each coordinate is shifted by the same
amount. The union bound only uses the marginals of the shift distribution.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford.Grid

open MeasureTheory Set
open scoped ENNReal

/-- Coordinates of the box containing x, with half-open boundaries. -/
def address (l u : ℝ) (x : Point) : Fin 3 → ℤ :=
  fun k => ⌊(x k - u) / l⌋

private theorem cut_measure_of_le {l : ℝ} (hl : 0 < l) {x y : ℝ} (hxy : x ≤ y) :
    (volume.restrict (Ico 0 l)) {u | ⌊(x-u)/l⌋ ≠ ⌊(y-u)/l⌋} ≤ ENNReal.ofReal (y-x) := by
  let S (j : ℤ) := Ioc x y ∩ Ico (j • l) ((j+1) • l)
  let T (j : ℤ) := (fun u : ℝ => u + j • l) ⁻¹' S j
  have hS (j) : MeasurableSet (S j) := measurableSet_Ioc.inter measurableSet_Ico
  have hd : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ h => (pairwise_disjoint_Ico_zsmul l h).mono inter_subset_right inter_subset_right
  have hsub : {u | ⌊(x-u)/l⌋ ≠ ⌊(y-u)/l⌋} ⊆ ⋃ j : ℤ, (fun u : ℝ => u + j • l) ⁻¹' Ioc x y := by
    intro u h
    let j := ⌊(y-u)/l⌋
    have hle := Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy u) hl.le)
    have h₁ := (div_lt_iff₀ hl).mp (Int.floor_lt.mp (lt_of_le_of_ne hle h))
    have h₂ := (le_div_iff₀ hl).mp (Int.floor_le ((y-u)/l))
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change x < u + j • l ∧ u + j • l ≤ y
    rw [zsmul_eq_mul]
    unfold j
    constructor <;> linarith
  refine (measure_mono hsub).trans ?_
  have hm : MeasurableSet (⋃ j : ℤ, (fun u : ℝ => u + j • l) ⁻¹' Ioc x y) :=
    MeasurableSet.iUnion fun j => measurableSet_Ioc.preimage (measurable_id.add_const (j • l))
  rw [Measure.restrict_apply hm, iUnion_inter]
  have ht (j : ℤ) : ((fun u : ℝ => u + j • l) ⁻¹' Ioc x y ∩ Ico 0 l) ⊆ T j := by
    intro u hu
    refine ⟨hu.1, ?_⟩
    obtain ⟨hu₀, hu₁⟩ := hu.2
    change j • l ≤ u + j • l ∧ u + j • l < (j + 1) • l
    rw [add_zsmul, one_zsmul]
    constructor <;> linarith
  calc
    _ ≤ volume (⋃ j, T j) := measure_mono (iUnion_mono ht)
    _ ≤ ∑' j, volume (T j) := measure_iUnion_le T
    _ = volume (⋃ j, S j) := by
      rw [measure_iUnion hd hS]
      exact tsum_congr fun j => measure_preimage_add_right volume _ _
    _ ≤ volume (Ioc x y) := measure_mono (iUnion_subset fun _ => inter_subset_left)
    _ = _ := Real.volume_Ioc

theorem cut_measure {l : ℝ} (hl : 0 < l) (x y : ℝ) :
    (volume.restrict (Ico 0 l)) {u | ⌊(x-u)/l⌋ ≠ ⌊(y-u)/l⌋} ≤
      ENNReal.ofReal (dist x y) := by
  rw [Real.dist_eq]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact cut_measure_of_le hl h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [ne_comm] using cut_measure_of_le hl h

theorem address_measure {l : ℝ} (hl : 0 < l) (x y : Point) :
    (volume.restrict (Ico 0 l)) {u | address l u x ≠ address l u y} ≤
      2 * edist x y := by
  let s := fun k => {u | ⌊(x k-u)/l⌋ ≠ ⌊(y k-u)/l⌋}
  have hsub : {u | address l u x ≠ address l u y} ⊆ ⋃ k, s k := by
    intro u h
    exact mem_iUnion.mpr (not_forall.mp fun h' => h (funext h'))
  refine (measure_mono hsub).trans ((measure_iUnion_le s).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun k _ => cut_measure hl (x k) (y k)).trans ?_
  have h2 : ENNReal.ofReal (2 * dist x y) = 2 * ENNReal.ofReal (dist x y) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg), edist_dist,
    ← h2]
  apply ENNReal.ofReal_le_ofReal
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => dist (x k) (y k))
  have hd : (dist x y)^2 = ∑ k, (dist (x k) (y k))^2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  rw [Finset.card_univ, Fintype.card_fin, ← hd] at h
  push_cast at h
  nlinarith [dist_nonneg (x := x) (y := y), sq_nonneg (dist x y)]


theorem measurable_address {X : Type*} [MeasurableSpace X] {x : X → Point} {u : X → ℝ}
    (l : ℝ) (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun w => address l (u w) (x w)) := by
  rw [measurable_pi_iff]
  intro k
  have hk : Measurable (fun v : Point => v k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).measurable
  have hf : Measurable (Int.floor : ℝ → ℤ) := Int.floor_mono.measurable
  exact hf.comp (((hk.comp hx).sub hu).div_const l)

/-- Double the direct energy of pairs separated by the shift. -/
def cross (ρ : Point → ℝ≥0∞) (l u : ℝ) (w : Point × Point) : ℝ≥0∞ :=
  if address l u w.1 = address l u w.2 then 0 else ρ w.1 * ρ w.2 * coulomb w.1 w.2

theorem measurable_cross {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ) (l : ℝ) :
    Measurable (Function.uncurry (cross ρ l)) := by
  refine Measurable.ite (measurableSet_eq_fun
    (measurable_address l measurable_snd.fst measurable_fst)
    (measurable_address l measurable_snd.snd measurable_fst)) measurable_const ?_
  exact ((hρ.comp measurable_snd.fst).mul (hρ.comp measurable_snd.snd)).mul
    (measurable_snd.fst.edist measurable_snd.snd).inv

theorem lintegral_cross {l : ℝ} (hl : 0 < l) (ρ : Point → ℝ≥0∞) (w : Point × Point) :
    (∫⁻ u in Ico 0 l, cross ρ l u w) ≤ 2 * (ρ w.1 * ρ w.2) := by
  let A := {u | address l u w.1 ≠ address l u w.2}
  let K := ρ w.1 * ρ w.2 * coulomb w.1 w.2
  have hA : MeasurableSet A := (measurableSet_eq_fun
    (measurable_address l (measurable_const (a := w.1)) measurable_id)
    (measurable_address l (measurable_const (a := w.2)) measurable_id)).compl
  have he : (fun u => cross ρ l u w) = A.indicator (fun _ => K) := by
    funext u
    by_cases h : address l u w.1 = address l u w.2 <;> simp [cross, A, h, K]
  rw [he, lintegral_indicator hA, setLIntegral_const]
  refine (mul_le_mul_of_nonneg_left (address_measure hl w.1 w.2) zero_le).trans ?_
  unfold K coulomb
  calc
    _ = 2 * (ρ w.1 * ρ w.2) * ((edist w.1 w.2)⁻¹ * edist w.1 w.2) := by ac_rfl
    _ ≤ _ := mul_le_of_le_one_right zero_le (ENNReal.inv_mul_le_one _)

/-- Existence of a common shift with the advertised integrated bound. No
separation is needed on the diagonal, where the Coulomb kernel is infinite. -/
theorem exists_shift {l : ℝ} (hl : 0 < l) {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ)
    (D : Set Point) :
    ∃ u : ℝ, (∫⁻ x in D, ∫⁻ y in D, cross ρ l u (x,y)) ≤
      2 * (∫⁻ x in D, ρ x)^2 / ENNReal.ofReal l := by
  let μ := (volume : Measure Point).restrict D
  let ν := (volume : Measure ℝ).restrict (Ico 0 l)
  have hv : ν univ = ENNReal.ofReal l := by simp [ν, Real.volume_Ico]
  have hv0 : ν ≠ 0 := by
    intro he
    rw [he, Measure.coe_zero, Pi.zero_apply] at hv
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr hl)) hv.symm
  have hf : IsFiniteMeasure ν := ⟨hv.trans_lt ENNReal.ofReal_lt_top⟩
  have hm := measurable_cross hρ l
  have hInt : Measurable fun u => ∫⁻ w, cross ρ l u w ∂μ.prod μ :=
    Measurable.lintegral_prod_right (f := cross ρ l) hm
  obtain ⟨u, hu⟩ := exists_le_laverage hv0 hInt.aemeasurable
  have hu' : Measurable (cross ρ l u) := hm.comp measurable_prodMk_left
  have hx := lintegral_prod _ (hu'.aemeasurable (μ := μ.prod μ))
  refine ⟨u, hx.symm.trans_le (hu.trans ?_)⟩
  rw [laverage_eq, hv]
  apply ENNReal.div_le_div_right
  rw [lintegral_lintegral_swap (f := cross ρ l) hm.aemeasurable]
  refine (lintegral_mono (fun w => lintegral_cross hl ρ w)).trans_eq ?_
  rw [lintegral_const_mul (f := fun p : Point × Point => ρ p.1 * ρ p.2) _ ((hρ.comp measurable_fst).mul (hρ.comp measurable_snd))]
  exact congrArg _ ((lintegral_prod_mul hρ.aemeasurable hρ.aemeasurable).trans (sq _).symm)

end ProofAtlas.LiebOxford.Grid
