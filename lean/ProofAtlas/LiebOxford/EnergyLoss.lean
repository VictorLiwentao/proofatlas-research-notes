module

public import ProofAtlas.LiebOxford.Encoding
public import ProofAtlas.LiebOxford.Radial

/-!
# Cell averages and direct energy after encoding

The estimate is uniform in the number of cubes. Direct Coulomb loss is
charged to an integral of the difference kernel over same-cube pairs.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford.Grid

open Finset MeasureTheory
open scoped ENNReal

variable (g : Grid) (z : Point) {D : Set Point} {ρ : Point → ℝ≥0∞}

theorem lintegral_cells (hD : MeasurableSet D) (f : Point → ℝ≥0∞) :
    (∫⁻ x in D ∩ g.box z, f x) = ∑ i, ∫⁻ x in D ∩ g.cube z i, f x := by
  have hd : Pairwise (Function.onFun Disjoint fun i => D ∩ g.cube z i) :=
    fun _ _ h => (g.cubes_disjoint z h).mono Set.inter_subset_right Set.inter_subset_right
  rw [g.box_eq z, Set.inter_iUnion,
    lintegral_iUnion (fun i => hD.inter (g.measurableSet_cube z i)) hd, tsum_fintype]

theorem lintegral_cell_pairs (hD : MeasurableSet D) {f : Point → Point → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x in D ∩ g.box z, ∫⁻ y in D ∩ g.box z, f x y) =
      ∑ i, ∑ j, ∫⁻ x in D ∩ g.cube z i, ∫⁻ y in D ∩ g.cube z j, f x y := by
  simp_rw [g.lintegral_cells z hD]
  refine sum_congr rfl fun i _ => ?_
  exact lintegral_finsetSum _ (fun j _ => Measurable.lintegral_prod_right (f := f) hf)

private theorem cell_moment (hρ : Measurable ρ) (hD : MeasurableSet D) (i : g.Cell) :
    ((volume.withDensity ρ) (D ∩ g.cube z i))^(4/3 : ℝ) / ENNReal.ofReal g.h ≤
      ∫⁻ x in D ∩ g.cube z i, ρ x ^ (4/3 : ℝ) := by
  let μ := (volume : Measure Point).restrict (D ∩ g.cube z i)
  have hm : Measurable (fun x => ρ x ^ (4/3 : ℝ)) := hρ.pow_const _
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hm.aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
    (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)
  simp only [← ENNReal.rpow_mul, show (4/3 : ℝ)*(3/4) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.one_rpow, mul_one, lintegral_const, one_mul] at h
  have he := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 4/3)
  have hh := g.h_pos
  have hvol : μ Set.univ ≤ (ENNReal.ofReal g.h)^3 := by
    unfold μ
    rw [Measure.restrict_apply_univ, ← g.volume_cube z i]
    exact measure_mono Set.inter_subset_right
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (3/4 : ℝ)*(4/3) = 1 by norm_num, ENNReal.rpow_one] at he
  rw [withDensity_apply _ (hD.inter (g.measurableSet_cube z i)),
    ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  refine (ENNReal.rpow_le_rpow hvol (by norm_num : (0:ℝ) ≤ 1/4*(4/3))).trans_eq ?_
  rw [← ENNReal.rpow_natCast_mul]
  norm_num

/-- Cell averaging controls the density denominator, at the actual means. -/
theorem rowH_le (hρ : Measurable ρ) (hD : MeasurableSet D)
    (p : g.Row → ℝ) (hp : ∀ r, 0 ≤ p r)
    (hi : ∀ i, ENNReal.ofReal (g.meanCount p i) = (volume.withDensity ρ) (D ∩ g.cube z i)) :
    ENNReal.ofReal (g.rowH p) ≤ ∫⁻ x in D ∩ g.box z, ρ x ^ (4/3 : ℝ) := by
  have hh := g.h_pos
  have hn := g.meanCount_nonneg p hp
  rw [rowH, sum_div, g.lintegral_cells z hD,
    ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      div_nonneg (Real.rpow_nonneg (hn i) _) hh.le)]
  refine sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_div_of_pos hh,
    ← ENNReal.ofReal_rpow_of_nonneg (hn i) (by norm_num), hi]
  exact g.cell_moment z hρ hD i

/-- Offset in the softened Coulomb kernel. -/
def offset : ℝ := 5 * g.h + 2 * g.s

theorem offset_pos : 0 < g.offset :=
  add_pos (mul_pos (by norm_num) g.h_pos) (mul_pos (by norm_num) g.s_pos)

private theorem kernel_on_cells {i j : g.Cell} {x y : Point}
    (hx : x ∈ g.cube z i) (hy : y ∈ g.cube z j) :
    (edist x y + ENNReal.ofReal g.offset)⁻¹ ≤ ENNReal.ofReal (g.A i j) := by
  have hh := g.h_pos
  have hs := g.s_pos
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (A_bounds hx hy).1)
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), edist_dist, ← ENNReal.ofReal_add
    dist_nonneg g.offset_pos.le, offset, add_assoc]

private theorem softened_on_box (hρ : Measurable ρ) (hD : MeasurableSet D)
    (v : g.Cell → ℝ≥0∞) (hi : ∀ i, v i = (volume.withDensity ρ) (D ∩ g.cube z i)) :
    (∫⁻ x in D ∩ g.box z, ∫⁻ y in D ∩ g.box z,
      ρ x * ρ y * (edist x y + ENNReal.ofReal g.offset)⁻¹) ≤
      ∑ i, ∑ j, v i * v j * ENNReal.ofReal (g.A i j) := by
  rw [g.lintegral_cell_pairs z hD (f := fun x y =>
    ρ x * ρ y * (edist x y + ENNReal.ofReal g.offset)⁻¹) (by unfold Function.uncurry; fun_prop)]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hi' := hD.inter (g.measurableSet_cube z i)
  have hj' := hD.inter (g.measurableSet_cube z j)
  rw [hi i, hi j, withDensity_apply _ hi', withDensity_apply _ hj',
    ← lintegral_mul_const _ hρ, ← lintegral_mul_const _ (hρ.mul_const _)]
  apply setLIntegral_mono' hi'
  intro x hx
  rw [← lintegral_const_mul _ hρ, ← lintegral_mul_const _ (hρ.const_mul _)]
  exact setLIntegral_mono' hj' fun y hy =>
    mul_le_mul_of_nonneg_left (g.kernel_on_cells z hx.2 hy.2) zero_le


/-- The direct energy in a region, with the original density. -/
def localDirect (ρ : Point → ℝ≥0∞) (S : Set Point) : ℝ≥0∞ :=
  (∫⁻ x in S, ∫⁻ y in S, ρ x * ρ y * coulomb x y) / 2

/-- Integrate the difference kernel over the same region. -/
def localLoss (ρ : Point → ℝ≥0∞) (S : Set Point) : ℝ≥0∞ :=
  (∫⁻ x in S, ∫⁻ y in S, ρ x * ρ y * softening g.offset (x-y)) / 2

/-- Direct term in the discrete row formulation. -/
def rowDirect (p : g.Row → ℝ) : ℝ :=
  (∑ i, ∑ j, g.meanCount p i * g.meanCount p j * (g.A i j : ℝ)) / 2

theorem rowDirect_nonneg (p : g.Row → ℝ) (hp : ∀ r, 0 ≤ p r) : 0 ≤ g.rowDirect p := by
  have hn := g.meanCount_nonneg p hp
  exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hn i) (hn j)) (by exact_mod_cast (g.A_pos i j).le)) (by norm_num)

/-- Compare the direct Coulomb integral with the discrete direct term, allowing
infinite integrals and coincidences. -/
theorem direct_row_le (hρ : Measurable ρ) (hD : MeasurableSet D)
    (p : g.Row → ℝ) (hp : ∀ r, 0 ≤ p r)
    (hi : ∀ i, ENNReal.ofReal (g.meanCount p i) = (volume.withDensity ρ) (D ∩ g.cube z i)) :
    localDirect ρ (D ∩ g.box z) ≤
      g.localLoss ρ (D ∩ g.box z) + ENNReal.ofReal (g.rowDirect p) := by
  let S := D ∩ g.box z
  let d := fun x y => ρ x * ρ y * softening g.offset (x-y)
  let a := fun x y => ρ x * ρ y * (edist x y + ENNReal.ofReal g.offset)⁻¹
  have hd : Measurable (Function.uncurry d) :=
    ((hρ.comp measurable_fst).mul (hρ.comp measurable_snd)).mul ((measurable_softening _).comp (measurable_fst.sub measurable_snd))
  have hn := g.meanCount_nonneg p hp
  have hnn (i j) : 0 ≤ g.meanCount p i * g.meanCount p j * (g.A i j : ℝ) :=
    mul_nonneg (mul_nonneg (hn i) (hn j)) (by exact_mod_cast (g.A_pos i j).le)
  rw [localDirect, localLoss, rowDirect, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.div_add_div_same,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun j _ => hnn i j)]
  apply ENNReal.div_le_div_right
  calc
    _ ≤ ∫⁻ x in S, ∫⁻ y in S, d x y + a x y := by
      refine lintegral_mono fun x => lintegral_mono fun y => ?_
      dsimp only [d, a]
      rw [← mul_add, softening, coulomb, coulomb, edist_eq_enorm_sub, edist_eq_enorm_sub,
        sub_zero]
      exact mul_le_mul_of_nonneg_left le_tsub_add zero_le
    _ = (∫⁻ x in S, ∫⁻ y in S, d x y) + ∫⁻ x in S, ∫⁻ y in S, a x y := by
      have hdy (x) : Measurable (d x) :=
        hd.comp (measurable_const.prodMk measurable_id)
      simp_rw [lintegral_add_left (hdy _)]
      exact lintegral_add_left (Measurable.lintegral_prod_right (f := d) hd) _
    _ ≤ _ := by
      refine add_le_add le_rfl ((g.softened_on_box z hρ hD _ hi).trans_eq ?_)
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn i j)]
      refine sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (hn i) (hn j)), ENNReal.ofReal_mul (hn i)]


/-- A loss bound independent of the number of disjoint boxes. Restricting
the density to D before using this theorem keeps the bound local to D. -/
theorem total_localLoss_le {C : Type*} [Fintype C] (hρ : Measurable ρ)
    (S : C → Set Point) (hm : ∀ c, MeasurableSet (S c)) (hd : Pairwise (Function.onFun Disjoint S)) :
    ∑ c, g.localLoss ρ (S c) ≤
      (densityMoment ρ)^(3/2 : ℝ) * ENNReal.ofReal (Real.sqrt (4 * Real.pi * g.offset)) / 2 := by
  let d := fun x y => ρ x * ρ y * softening g.offset (x-y)
  have he : ∑ c, (∫⁻ x in S c, ∫⁻ y in S c, d x y) ≤ ∫⁻ x, ∫⁻ y, d x y := by
    calc
      _ ≤ ∑ c, ∫⁻ x in S c, ∫⁻ y, d x y := sum_le_sum fun c _ =>
          lintegral_mono fun x => setLIntegral_le_lintegral (S c) (d x)
      _ = ∫⁻ x in ⋃ c, S c, ∫⁻ y, d x y := by rw [lintegral_iUnion hm hd, tsum_fintype]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  unfold localLoss
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (he.trans (softening_bound g.offset_pos hρ)) zero_le

theorem total_loss_on {C : Type*} [Fintype C] (hρ : Measurable ρ) (hD : MeasurableSet D)
    (S : C → Set Point) (hm : ∀ c, MeasurableSet (S c)) (hd : Pairwise (Function.onFun Disjoint S))
    (hs : ∀ c, S c ⊆ D) (hI : (∫⁻ x in D, ρ x ^ (4/3 : ℝ)) ≤ 1) :
    ∑ c, g.localLoss ρ (S c) ≤ ENNReal.ofReal (Real.sqrt (4 * Real.pi * g.offset)) / 2 := by
  have hrestr (c) : g.localLoss ρ (S c) = g.localLoss (D.indicator ρ) (S c) := by
    unfold localLoss
    congr 1
    apply setLIntegral_congr_fun (hm c)
    intro x hx
    apply setLIntegral_congr_fun (hm c)
    intro y hy
    simp only [Set.indicator_of_mem (hs c hx), Set.indicator_of_mem (hs c hy)]
  have hi : densityMoment (D.indicator ρ) ≤ 1 := by
    apply le_trans _ hI
    rw [densityMoment, ← lintegral_indicator hD]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ D <;> simp [hx, Set.indicator, ENNReal.zero_rpow_of_pos
      (by norm_num : (0 : ℝ) < 4/3)]
  simp_rw [hrestr]
  refine (g.total_localLoss_le (hρ.indicator hD) S hm hd).trans ?_
  apply ENNReal.div_le_div_right
  exact mul_le_of_le_one_left zero_le (by
    simpa using ENNReal.rpow_le_rpow hi (by norm_num : (0 : ℝ) ≤ 3/2))

/-- F on a restriction of the original N-particle law. -/
def localF {n : ℕ} (L : Law n) (S : Set Point) : ℝ :=
  (localDirect L.ρ S).toReal -
    (∫⁻ c, Transfer.pairEnergyAt c ∂Transfer.restrictLaw L S).toReal

theorem rowH_nonneg (p : g.Row → ℝ) (hp : ∀ i, 0 ≤ p i) : 0 ≤ g.rowH p :=
  div_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (g.meanCount_nonneg p hp i) _) g.h_pos.le

theorem encode_F_of_cap {n : ℕ} (L : Law n) (hD : MeasurableSet D)
    (M : ℕ) (hM : 0 < M) (hK : min (3 * M) n ≤ g.K)
    (hmass : (volume.withDensity L.ρ) (D ∩ g.box z) ≤ M)
    (hfin : g.localLoss L.ρ (D ∩ g.box z) ≠ ∞) :
    ∃ p : g.Row → ℝ, (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
      ENNReal.ofReal (∑ i, g.meanCount p i) = (volume.withDensity L.ρ) (D ∩ g.box z) ∧
      ENNReal.ofReal (g.rowH p) ≤ (∫⁻ x in D ∩ g.box z, L.ρ x ^ (4/3 : ℝ)) ∧
      localF L (D ∩ g.box z) ≤ g.rowG p + (g.localLoss L.ρ (D ∩ g.box z)).toReal +
        (g.K * g.halfLoss.toReal) * (∑ i, g.meanCount p i) := by
  obtain ⟨p, hp, hsum, hcnt, hm, hW⟩ := g.encode_restriction_of_cap z L hD M hM hK hmass
  refine ⟨p, hp, hsum, hm, g.rowH_le z L.measurable hD p hp hcnt, ?_⟩
  have hdir := g.direct_row_le z L.measurable hD p hp hcnt
  let S := D ∩ g.box z
  have hpe : (∫⁻ c, Transfer.pairEnergyAt c ∂Transfer.restrictLaw L S) ≠ ∞ :=
    ne_top_of_le_ne_top L.pair_finite (Transfer.restrictLaw_pairEnergy_le L
      (hD.inter (g.measurableSet_box z)))
  have hdTop := ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top (r := g.rowDirect p)⟩
  have hd := ENNReal.toReal_mono hdTop hdir
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (g.rowDirect_nonneg p hp)] at hd
  have hpc : 0 ≤ ∑ i, p i * g.rowPairs i :=
    sum_nonneg fun i _ => mul_nonneg (hp _) (g.rowPairs_nonneg i)
  have hmm : 0 ≤ ∑ i, g.meanCount p i := sum_nonneg fun i _ => g.meanCount_nonneg p hp i
  rw [← hm] at hW
  have hwt : (g.K * g.halfLoss) * ENNReal.ofReal (∑ i, g.meanCount p i) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hw := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpe, hwt⟩) hW
  rw [ENNReal.toReal_ofReal hpc, ENNReal.toReal_add hpe hwt, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hmm] at hw
  unfold localF rowG
  unfold rowDirect at hd
  unfold S at hw
  linarith

theorem encode_F {n : ℕ} (L : Law n) (hD : MeasurableSet D)
    (M : ℕ) (hM : 0 < M) (hK : 3 * M ≤ g.K)
    (hmass : (volume.withDensity L.ρ) (D ∩ g.box z) ≤ M)
    (hfin : g.localLoss L.ρ (D ∩ g.box z) ≠ ∞) :
    ∃ p : g.Row → ℝ, (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
      ENNReal.ofReal (∑ i, g.meanCount p i) = (volume.withDensity L.ρ) (D ∩ g.box z) ∧
      ENNReal.ofReal (g.rowH p) ≤ (∫⁻ x in D ∩ g.box z, L.ρ x ^ (4/3 : ℝ)) ∧
      localF L (D ∩ g.box z) ≤ g.rowG p + (g.localLoss L.ρ (D ∩ g.box z)).toReal +
        (g.K * g.halfLoss.toReal) * (∑ i, g.meanCount p i) :=
  g.encode_F_of_cap z L hD M hM (min_le_of_left_le hK) hmass hfin

end ProofAtlas.LiebOxford.Grid
