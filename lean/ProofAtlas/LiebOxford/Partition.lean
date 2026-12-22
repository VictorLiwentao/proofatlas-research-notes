module

public import ProofAtlas.LiebOxford.Shift

/-!
# Partition and encode a bounded piece of an admissible law

The shift estimate supplies a finite family of boxes. Restricting to these
boxes drops all cross-box pair costs. Combining this with snapping and rounding
gives a total loss of at most 11/(2t) for normalized input.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Finset Transfer
open scoped ENNReal

variable {N : ℕ} {C : Type*} [Fintype C] {D : Set Point}

namespace Grid

variable (g : Grid)

def width : ℝ := g.h * g.side

theorem width_pos : 0 < g.width := mul_pos g.h_pos (by exact_mod_cast g.hside)

def origin (u : ℝ) (a : Fin 3 → ℤ) : Point :=
  WithLp.toLp 2 (fun k => u + a k * g.width)

theorem mem_box_origin (u : ℝ) (a : Fin 3 → ℤ) (x : Point) :
    x ∈ g.box (g.origin u a) ↔ address g.width u x = a := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  change x k ∈ Set.Ico (u + a k * g.width) (u + a k * g.width + g.width) ↔
    ⌊(x k - u) / g.width⌋ = a k
  rw [Int.floor_eq_iff, le_div_iff₀ g.width_pos, div_lt_iff₀ g.width_pos, Set.mem_Ico]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

private theorem finite_addresses (u : ℝ) (hb : Bornology.IsBounded D) :
    (address g.width u '' D).Finite := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  let s := Set.Icc ⌊(-r-u) / g.width⌋ ⌊(r-u) / g.width⌋
  have hs : s.Finite := Set.finite_Icc _ _
  refine (Set.Finite.pi' (t := fun _ : Fin 3 => s) (fun _ => hs)).subset ?_
  rintro _ ⟨x, hx, rfl⟩ k
  have hn : ‖x‖ ≤ r := by simpa using Metric.mem_closedBall.mp (hr hx)
  have h : |x k| ≤ r := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x k).trans hn
  refine ⟨Int.floor_mono (div_le_div_of_nonneg_right
    (sub_le_sub_right (abs_le.mp h).1 u) g.width_pos.le), ?_⟩
  exact Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right (abs_le.mp h).2 u)
    g.width_pos.le)

private theorem finite_cover (u : ℝ) (hb : Bornology.IsBounded D) :
    ∃ m : ℕ, ∃ z : Fin m → Point, Pairwise (Function.onFun Disjoint fun c => g.box (z c)) ∧
      (⋃ c, D ∩ g.box (z c)) = D ∧
      ∀ c x y, x ∈ g.box (z c) → address g.width u x = address g.width u y → y ∈ g.box (z c) := by
  let T := address g.width u '' D
  let _ : Fintype T := (g.finite_addresses u hb).fintype
  let e := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun i => g.origin u (e i), ?_, ?_, ?_⟩
  · intro i j h
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact h (e.injective (Subtype.ext (((g.mem_box_origin u _ x).mp hx).symm.trans
      ((g.mem_box_origin u _ x).mp hy))))
  · refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_left) ?_
    intro x hx
    obtain ⟨i, hi⟩ := e.surjective ⟨_, x, hx, rfl⟩
    refine Set.mem_iUnion.mpr ⟨i, hx, (g.mem_box_origin u _ x).mpr ?_⟩
    rw [hi]
  · intro c x y hx he
    exact (g.mem_box_origin u _ y).mpr (he.symm.trans ((g.mem_box_origin u _ x).mp hx))

private theorem pair_partition_point (S : C → Set Point)
    (hd : Pairwise (Function.onFun Disjoint S)) (hs : ∀ c, S c ⊆ D) (x : Configuration N) :
    ∑ c, pairEnergyAt (restrictConfig (S c) x) ≤ pairEnergyAt (restrictConfig D x) := by
  classical
  let s := fun c => univ.filter fun i => x i ∈ S c
  let d := univ.filter fun i => x i ∈ D
  let f := fun i j : Fin N => if i < j then (edist (x i) (x j))⁻¹ else 0
  have hsub (c) : s c ⊆ d := fun i hi =>
    mem_filter.mpr ⟨mem_univ _, hs c (mem_filter.mp hi).2⟩
  have hdis : (↑(univ : Finset C) : Set C).PairwiseDisjoint s := by
    intro i _ j _ h
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (hd h) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  change ∑ c, ∑ i ∈ s c, ∑ j ∈ s c, f i j ≤ ∑ i ∈ d, ∑ j ∈ d, f i j
  calc
    _ ≤ ∑ c, ∑ i ∈ s c, ∑ j ∈ d, f i j := sum_le_sum fun c _ =>
      sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (hsub c) (fun _ _ _ => zero_le)
    _ = ∑ i ∈ univ.biUnion s, ∑ j ∈ d, f i j := (sum_biUnion hdis).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => zero_le)
      intro i hi
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp hi
      exact hsub c hc

/-- Dropping cross-box interactions only decreases the expected pair cost. -/
theorem pair_partition (L : Law N) (hD : MeasurableSet D) (S : C → Set Point)
    (hm : ∀ c, MeasurableSet (S c)) (hd : Pairwise (Function.onFun Disjoint S))
    (hs : ∀ c, S c ⊆ D) :
    (∑ c, ∫⁻ z, pairEnergyAt z ∂restrictLaw L (S c)) ≤ ∫⁻ z, pairEnergyAt z ∂restrictLaw L D := by
  unfold restrictLaw
  simp_rw [lintegral_map measurable_pairEnergyAt (measurable_restrictConfig (hm _)),
    lintegral_map measurable_pairEnergyAt (measurable_restrictConfig hD)]
  have hme (c) (_ : c ∈ univ) :
      Measurable (fun x : Configuration N => pairEnergyAt (restrictConfig (S c) x)) :=
    measurable_pairEnergyAt.comp (measurable_restrictConfig (hm c))
  rw [← lintegral_finsetSum univ hme]
  exact lintegral_mono (pair_partition_point S hd hs)


private theorem split_integral {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ) (hD : MeasurableSet D) (u : ℝ)
    (S : Set Point) (hm : MeasurableSet S) (hs : S ⊆ D)
    (he : ∀ x y, x ∈ S → y ∈ D → address g.width u x = address g.width u y → y ∈ S) :
    (∫⁻ x in S, ∫⁻ y in D, ρ x * ρ y * coulomb x y) ≤
      (∫⁻ x in S, ∫⁻ y in S, ρ x * ρ y * coulomb x y) +
      ∫⁻ x in S, ∫⁻ y in D, cross ρ g.width u (x,y) := by
  let f := fun x y => ρ x * ρ y * coulomb x y
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f coulomb
    fun_prop
  have hi : Measurable (fun x => ∫⁻ y in S, ρ x * ρ y * coulomb x y) :=
    Measurable.lintegral_prod_right (f := f) hf
  rw [← lintegral_add_left hi]
  apply setLIntegral_mono' hm
  intro x hx
  have hx' : Measurable (S.indicator (f x)) :=
    (show Measurable (f x) from hf.comp measurable_prodMk_left).indicator hm
  have hEq : (∫⁻ y in S, ρ x * ρ y * coulomb x y) = ∫⁻ y in D, S.indicator (f x) y := by
    rw [lintegral_indicator hm, Measure.restrict_restrict_of_subset hs]
  rw [hEq, ← lintegral_add_left hx']
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hD] with y hyD
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]
    exact le_add_of_nonneg_right zero_le
  · rw [Set.indicator_of_notMem hy, zero_add]
    unfold cross
    split
    · rename_i h
      exact (hy (he x y hx hyD h)).elim
    · exact le_rfl

private theorem direct_partition {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ) (hD : MeasurableSet D)
    (u : ℝ) (S : C → Set Point) (hm : ∀ c, MeasurableSet (S c))
    (hd : Pairwise (Function.onFun Disjoint S)) (hc : (⋃ c, S c) = D)
    (he : ∀ c x y, x ∈ S c → y ∈ D →
      address g.width u x = address g.width u y → y ∈ S c) :
    localDirect ρ D ≤ (∑ c, localDirect ρ (S c)) +
      (∫⁻ x in D, ∫⁻ y in D, cross ρ g.width u (x,y)) / 2 := by
  have hsum (f : Point → ℝ≥0∞) : (∫⁻ x in D, f x) = ∑ c, ∫⁻ x in S c, f x := by
    rw [← hc, lintegral_iUnion hm hd, tsum_fintype]
  have hs (c) : S c ⊆ D := by rw [← hc]; exact Set.subset_iUnion S c
  unfold localDirect
  rw [← ENNReal.sum_div, ENNReal.div_add_div_same]
  apply ENNReal.div_le_div_right
  rw [hsum, hsum (fun x => ∫⁻ y in D, cross ρ g.width u (x,y)), ← sum_add_distrib]
  exact sum_le_sum fun c _ => g.split_integral hρ hD u (S c) (hm c) (hs c) (he c)

theorem localDirect_le (ρ : Point → ℝ≥0∞) (S : Set Point) :
    localDirect ρ S ≤ directEnergy ρ := by
  apply ENNReal.div_le_div_right
  refine le_trans ?_ (setLIntegral_le_lintegral S (fun x => ∫⁻ y, ρ x * ρ y * coulomb x y))
  exact lintegral_mono fun x => setLIntegral_le_lintegral S (fun y => ρ x * ρ y * coulomb x y)


/-- Separate the boxes using the integrated shift estimate. There is one
common translation for all positions and all pairs. -/
theorem partition_F (L : Law N) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (m : ℝ) (hm : 0 ≤ m) (hmass : (volume.withDensity L.ρ) D ≤ ENNReal.ofReal m) :
    ∃ k : ℕ, ∃ z : Fin k → Point, Pairwise (Function.onFun Disjoint fun c => g.box (z c)) ∧
      localF L D ≤ (∑ c, localF L (D ∩ g.box (z c))) + m^2 / g.width := by
  obtain ⟨u, hu⟩ := exists_shift g.width_pos L.measurable D
  obtain ⟨k, z, hdis, hc, he⟩ := g.finite_cover u hb
  let S := fun c => D ∩ g.box (z c)
  have hs (c) : S c ⊆ D := Set.inter_subset_left
  have hme (c) : MeasurableSet (S c) := hD.inter (g.measurableSet_box (z c))
  have hd : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ h => (hdis h).mono Set.inter_subset_right Set.inter_subset_right
  have hlocal := g.direct_partition L.measurable hD u S hme hd hc
    (fun c x y hx hy e => ⟨hy, he c x y hx.2 e⟩)
  rw [withDensity_apply _ hD] at hmass
  have hcross : (∫⁻ x in D, ∫⁻ y in D, cross L.ρ g.width u (x,y)) / 2 ≤
      ENNReal.ofReal (m^2 / g.width) := by
    refine (ENNReal.div_le_div_right (hu.trans
      (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ zero_le hmass 2) zero_le) _)) _).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos g.width_pos, ENNReal.ofReal_pow hm]
    simp only [div_eq_mul_inv]
    calc
      _ = ENNReal.ofReal m ^ 2 * (ENNReal.ofReal g.width)⁻¹ * (2 * (2 : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
  have hdFin (c) (_ : c ∈ univ) : localDirect L.ρ (S c) ≠ ∞ :=
    ne_top_of_le_ne_top L.direct_finite (localDirect_le _ _)
  have hdReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr hdFin, ENNReal.ofReal_ne_top⟩)
    (hlocal.trans (add_le_add le_rfl hcross))
  rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr hdFin) ENNReal.ofReal_ne_top,
    ENNReal.toReal_sum hdFin, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) g.width_pos.le)] at hdReal
  have hwReal := ENNReal.toReal_mono
    (ne_top_of_le_ne_top L.pair_finite (restrictLaw_pairEnergy_le L hD))
    (pair_partition L hD S hme hd hs)
  rw [ENNReal.toReal_sum (fun c _ =>
    ne_top_of_le_ne_top L.pair_finite (restrictLaw_pairEnergy_le L (hme c)))] at hwReal
  refine ⟨k, z, hdis, ?_⟩
  change localF L D ≤ (∑ c, localF L (S c)) + m^2 / g.width
  unfold localF
  rw [sum_sub_distrib]
  linarith

end Grid

theorem level_width (n : ℕ) : (level n).width = ((level n).t : ℝ)^7 := by
  let t := ((level n).t : ℝ)
  have ht : 0 < t := by unfold t; exact_mod_cast (level n).ht
  have hh : ((level n).h : ℝ) = 1 / (32 * t^11) := by simp [t, level]
  have hs : ((level n).side : ℝ) = 32 * t^18 := by simp [t, level]
  rw [Grid.width, hh, hs]
  change _ = t^7
  field_simp

/-- Encode a bounded piece of an arbitrary admissible law at level n.
The mass and moment hypotheses apply only on the piece, whose diameter
may be arbitrarily large. The output consists of actual finite words. -/
theorem encode_bounded_piece (n : ℕ) (L : Law N) (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) (hmass : (volume.withDensity L.ρ) D ≤ ((level n).t : ℝ≥0∞)^3)
    (hI : (∫⁻ x in D, L.ρ x ^ (4/3 : ℝ)) ≤ 1) :
    ∃ m : ℕ, ∃ w : Fin m → (level n).Word, (∑ c, (level n).H (w c)) ≤ 1 ∧
      Grid.localF L D ≤ (∑ c, ((level n).G (w c) : ℝ)) + 11 / (2 * (level n).t) := by
  have ht : (0 : ℝ) < (level n).t := by exact_mod_cast (level n).ht
  obtain ⟨m, z, hd, hF⟩ := (level n).partition_F L hD hb ((level n).t ^ 3) (by positivity)
    (by rw [ENNReal.ofReal_pow ht.le, ENNReal.ofReal_natCast]; exact hmass)
  obtain ⟨w, hw, hG⟩ := snap_and_round n L hD hmass hI z hd
  refine ⟨m, w, hw, (hF.trans (add_le_add hG le_rfl)).trans_eq ?_⟩
  rw [add_assoc, level_width]
  congr 1
  field_simp
  ring

end ProofAtlas.LiebOxford
