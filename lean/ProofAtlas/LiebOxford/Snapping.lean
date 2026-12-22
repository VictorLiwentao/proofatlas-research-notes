module

public import ProofAtlas.LiebOxford.EnergyLoss
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform estimates for encoding and rounding

Sections 6.2 and 6.3. The input is an admissible law and a measurable
piece with restricted mass at most t³ and density moment at most one.
The disjoint boxes may be arbitrarily numerous.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Finset
open scoped ENNReal

variable {N : ℕ} {C : Type*} [Fintype C] {D : Set Point}

/-- Sum the estimates on the restrictions of the original law to each box. -/
theorem Grid.encode_family_of_cap (g : Grid) (L : Law N) (hD : MeasurableSet D)
    (M : ℕ) (hM : 0 < M) (hK : min (3 * M) N ≤ g.K) (hmass : (volume.withDensity L.ρ) D ≤ M)
    (hI : (∫⁻ x in D, L.ρ x ^ (4/3 : ℝ)) ≤ 1)
    (z : C → Point) (hdis : Pairwise (Function.onFun Disjoint fun c => g.box (z c))) :
    ∃ p : C → g.Row → ℝ, (∀ c r, 0 ≤ p c r) ∧ (∀ c, (∑ r, p c r) = 1) ∧
      (∑ c, ∑ i, g.meanCount (p c) i) ≤ M ∧ (∑ c, g.rowH (p c)) ≤ 1 ∧
      (∑ c, localF L (D ∩ g.box (z c))) ≤ (∑ c, g.rowG (p c)) +
        Real.sqrt (4 * Real.pi * g.offset) / 2 + g.K * g.halfLoss.toReal * M := by
  let S := fun c => D ∩ g.box (z c)
  have hm (c) : MeasurableSet (S c) := hD.inter (g.measurableSet_box (z c))
  have hd : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ h => (hdis h).mono Set.inter_subset_right Set.inter_subset_right
  have hs (c) : S c ⊆ D := Set.inter_subset_left
  have ht := g.total_loss_on L.measurable hD S hm hd hs hI
  have hfin := ENNReal.sum_ne_top.mp (ne_top_of_le_ne_top
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)) ht)
  choose p hp hprob hi hH hF using fun c => g.encode_F_of_cap (z c) L hD M hM hK
    ((measure_mono (hs c)).trans hmass) (hfin c (mem_univ _))
  have hsum : (∑ c, ∑ i, g.meanCount (p c) i) ≤ M := by
    apply (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun c _ =>
      sum_nonneg fun i _ => g.meanCount_nonneg _ (hp c) i)]
    simp_rw [hi]
    have hv := measure_iUnion (μ := volume.withDensity L.ρ) hd hm
    rw [tsum_fintype] at hv
    exact hv.symm.trans_le ((measure_mono (Set.iUnion_subset hs)).trans hmass)
  refine ⟨p, hp, hprob, hsum, ?_, ?_⟩
  · apply ENNReal.ofReal_le_one.mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => g.rowH_nonneg _ (hp c))]
    refine (sum_le_sum fun c _ => hH c).trans ?_
    have hv := lintegral_iUnion (μ := volume) hm hd (fun x => L.ρ x ^ (4/3 : ℝ))
    rw [tsum_fintype] at hv
    exact hv.symm.trans_le ((lintegral_mono_set (Set.iUnion_subset hs)).trans hI)
  · have hl := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top
        (by norm_num : (2 : ℝ≥0∞) ≠ 0)) ht
    rw [ENNReal.toReal_sum hfin, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hl
    have hle := sum_le_sum (s := univ) fun c _ => hF c
    simp only [sum_add_distrib, ← mul_sum] at hle
    exact hle.trans (add_le_add (add_le_add le_rfl hl)
      (mul_le_mul_of_nonneg_left hsum (by positivity)))

theorem Grid.encode_family (g : Grid) (L : Law N) (hD : MeasurableSet D)
    (M : ℕ) (hM : 0 < M) (hK : 3 * M ≤ g.K) (hmass : (volume.withDensity L.ρ) D ≤ M)
    (hI : (∫⁻ x in D, L.ρ x ^ (4/3 : ℝ)) ≤ 1)
    (z : C → Point) (hdis : Pairwise (Function.onFun Disjoint fun c => g.box (z c))) :
    ∃ p : C → g.Row → ℝ, (∀ c r, 0 ≤ p c r) ∧ (∀ c, (∑ r, p c r) = 1) ∧
      (∑ c, ∑ i, g.meanCount (p c) i) ≤ M ∧ (∑ c, g.rowH (p c)) ≤ 1 ∧
      (∑ c, localF L (D ∩ g.box (z c))) ≤ (∑ c, g.rowG (p c)) +
        Real.sqrt (4 * Real.pi * g.offset) / 2 + g.K * g.halfLoss.toReal * M :=
  g.encode_family_of_cap L hD M hM (min_le_of_left_le hK) hmass hI z hdis

theorem level_sqrt_bound (n : ℕ) :
    Real.sqrt (4 * Real.pi * (level n).offset) / 2 ≤ 3 / ((level n).t : ℝ) := by
  let g := level n
  let t := (g.t : ℝ)
  have ht : 1 ≤ t := by unfold t; exact_mod_cast g.ht
  have ht0 : 0 < t := by linarith
  have h11 : t^2 ≤ t^11 := pow_le_pow_right₀ ht (by decide)
  have hh : (g.h : ℝ) = 1 / (32 * t^11) := by simp [t, g, level]
  have hs : (g.s : ℝ) = 1 / t^2 := by simp [t, g, level]
  have ho : g.offset ≤ 5 * (1 / (32 * t^2)) + 2 * (1 / t^2) := by
    rw [Grid.offset, hh, hs]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left h11 (by norm_num))) (by norm_num)) le_rfl
  change Real.sqrt (4 * Real.pi * g.offset) / 2 ≤ 3 / t
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  refine (mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by norm_num)) ho
    g.offset_pos.le (by norm_num)).trans ?_
  field_simp
  norm_num

theorem level_pair_bound (n : ℕ) :
    (level n).K * (level n).halfLoss.toReal * ((level n).t : ℝ)^3 ≤
      1 / ((level n).t : ℝ) := by
  let g := level n
  let t := (g.t : ℝ)
  have ht : 0 < t := by unfold t; exact_mod_cast g.ht
  have hh : (g.h : ℝ) = 1 / (32 * t^11) := by simp [t, g, level]
  have hs : (g.s : ℝ) = 1 / t^2 := by simp [t, g, level]
  have hk : (g.K : ℝ) = 3*t^3 := by simp [t, g, level]
  change (g.K : ℝ) * g.halfLoss.toReal * t^3 ≤ 1 / t
  rw [Grid.halfLoss, hk, hh, hs, ENNReal.toReal_ofReal (by positivity)]
  field_simp
  norm_num

/-- Lemma 6.1, including the construction of the row laws and the density
estimate in §6.2. The input law may have arbitrary N. -/
theorem snap_level (n : ℕ) (L : Law N) (hD : MeasurableSet D)
    (hmass : (volume.withDensity L.ρ) D ≤ ((level n).t : ℝ≥0∞)^3)
    (hI : (∫⁻ x in D, L.ρ x ^ (4/3 : ℝ)) ≤ 1)
    (z : C → Point) (hdis : Pairwise (Function.onFun Disjoint fun c => (level n).box (z c))) :
    ∃ p : C → (level n).Row → ℝ, (∀ c r, 0 ≤ p c r) ∧ (∀ c, (∑ r, p c r) = 1) ∧
      (∑ c, ∑ i, (level n).meanCount (p c) i) ≤ ((level n).t : ℝ)^3 ∧
      (∑ c, (level n).rowH (p c)) ≤ 1 ∧
      (∑ c, Grid.localF L (D ∩ (level n).box (z c))) ≤
        (∑ c, (level n).rowG (p c)) + 4 / (level n).t := by
  let g := level n
  obtain ⟨p, hp, hprob, hm, hH, hF⟩ := g.encode_family L hD (g.t^3)
    (pow_pos g.ht 3) le_rfl (by rw [Nat.cast_pow]; exact hmass) hI z hdis
  rw [Nat.cast_pow] at hm hF
  refine ⟨p, hp, hprob, hm, hH, hF.trans ?_⟩
  have ha := level_sqrt_bound n
  have hb := level_pair_bound n
  rw [add_assoc]
  exact add_le_add le_rfl ((add_le_add ha hb).trans_eq (by ring))

/-- Joint bound after snapping and equal-weight rounding. These are the
actual words entering the rational moment formula. -/
theorem snap_and_round (n : ℕ) (L : Law N) (hD : MeasurableSet D)
    (hmass : (volume.withDensity L.ρ) D ≤ ((level n).t : ℝ≥0∞)^3)
    (hI : (∫⁻ x in D, L.ρ x ^ (4/3 : ℝ)) ≤ 1)
    (z : C → Point) (hdis : Pairwise (Function.onFun Disjoint fun c => (level n).box (z c))) :
    ∃ w : C → (level n).Word, (∑ c, (level n).H (w c)) ≤ 1 ∧
      (∑ c, Grid.localF L (D ∩ (level n).box (z c))) ≤
        (∑ c, ((level n).G (w c) : ℝ)) + 9 / (2 * (level n).t) := by
  obtain ⟨p, hp, hprob, hm, hH, hF⟩ := snap_level n L hD hmass hI z hdis
  obtain ⟨w, hw, hG⟩ := round_level_family n p hp hprob hm
  refine ⟨w, hw.trans hH, hF.trans ?_⟩
  rw [show (4 : ℝ) / (level n).t = 8 / (2 * (level n).t) by ring]
  exact (add_le_add hG le_rfl).trans_eq (by rw [add_assoc, ← add_div]; norm_num)

end ProofAtlas.LiebOxford
