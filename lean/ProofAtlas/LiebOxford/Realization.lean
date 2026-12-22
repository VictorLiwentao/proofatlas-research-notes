module

public import ProofAtlas.LiebOxford.Padding
public import ProofAtlas.LiebOxford.Direct

/-!
# Realization of the finite scores by actual symmetric Coulomb laws

The rational score above the moment ratio pays for the remote cloud with
positive margin. This proves the finite-level sharpness direction, including
the exact particle count, for every n.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory
open scoped ENNReal

theorem directEnergy_finite {ρ : Point → ℝ≥0∞} (hρ : Measurable ρ)
    (hm : (∫⁻ x, ρ x) ≠ ∞) (hI : densityMoment ρ ≠ ∞) : directEnergy ρ ≠ ∞ := by
  refine ne_of_lt ((direct_scale_bound (a := 1) zero_lt_one hρ).trans_lt ?_)
  apply ENNReal.div_lt_top _ (by simp)
  apply ne_of_lt
  rw [ENNReal.add_lt_top]
  refine ⟨ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hI)
    ENNReal.ofReal_lt_top, ?_⟩
  simpa using (lt_top_iff_ne_top.mpr hm)

namespace Grid

variable (g : Grid) (w : g.Word) {T : ℝ}

private theorem slot_bound (hT : 0 < T) (i j : Option g.Cell) :
    mutualEnergy (g.slot T i) (g.slot T j) ≤
      g.activePair 0 i j + ENNReal.ofReal (2/T) := by
  have hp := cloud_prob (g.remote T) hT
  cases i <;> cases j
  · simp only [slot, activePair, zero_add]
    exact cloud_interaction _ hT _
  · simp only [slot, activePair, zero_add]
    rw [mutualEnergy_comm]
    exact cloud_interaction _ hT _
  · simp only [slot, activePair, zero_add]
    exact cloud_interaction _ hT _
  · exact le_add_of_nonneg_right zero_le

theorem padded_pair (hT : 0 < T) :
    pairEnergy (g.padded w T) ≤
      ENNReal.ofReal ((g.pairSum w : ℝ) / g.Q + 2 * (g.K : ℝ)^2 / T) := by
  have hp (a i) := g.slot_prob hT (w a i)
  have hq := Nat.zero_lt_of_lt g.hQ
  have hpair : 0 ≤ (g.pairSum w : ℝ) / g.Q := by
    apply div_nonneg _ (by positivity)
    apply Rat.cast_nonneg.mpr
    unfold pairSum
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_
    split
    · cases w a i <;> cases w a j <;> simp [pair, (g.B_pos _ _).le]
    · exact le_rfl
  rw [padded, symmProduct_energy, ENNReal.ofReal_add hpair (by positivity)]
  calc
    _ ≤ (∑ a, ∑ i, ∑ j,
          ((if i < j then g.activePair 0 (w a i) (w a j) else 0) + ENNReal.ofReal (2/T))) /
          (g.Q : ℝ≥0∞) := by
      apply ENNReal.div_le_div_right
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => ?_
      split
      · exact g.slot_bound hT _ _
      · exact zero_le
    _ = g.activeCost 0 w + ENNReal.ofReal (2 * (g.K : ℝ)^2 / T) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_add, activeCost]
      congr 1
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
      rw [show 2 * (g.K : ℝ)^2 / T = (g.K : ℝ) * (g.K * (2/T)) by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast]
    _ ≤ _ := add_le_add (g.activeCost_upper 0 w) le_rfl

theorem padded_direct (T : ℝ) :
    ENNReal.ofReal ((g.directSum w : ℝ) / (2 * (g.Q : ℝ)^2)) ≤
      directEnergy (g.paddedDensity w T) := by
  have he (x : Point) : g.wordDensity 0 w x ≤ g.paddedDensity w T x :=
    le_add_of_nonneg_right zero_le
  refine (g.word_direct_lower 0 w).trans ?_
  apply ENNReal.div_le_div_right
  exact lintegral_mono fun x => lintegral_mono fun y =>
    mul_le_mul_of_nonneg_right (mul_le_mul (he x) (he y) zero_le zero_le) zero_le

/-- A symmetric law on exactly K particles with finite terms. -/
def realize (T : ℝ) (hT : 0 < T) : Law g.K :=
  have hp := g.padded_prob w hT
  have hi : densityMoment (g.paddedDensity w T) ≠ ∞ :=
    ((g.padded_moment w hT).trans_lt ENNReal.ofReal_lt_top).ne
  have hm : (∫⁻ x, g.paddedDensity w T x) ≠ ∞ := by
    have he := g.padded_intensity w hT MeasurableSet.univ
    simp [withDensity_apply] at he
    rw [he]
    simp
  { P := g.padded w T
    prob := hp
    symmetric := symmProduct_symmetric _
    ρ := g.paddedDensity w T
    measurable := g.measurable_paddedDensity w T
    intensity := fun _ hA => g.padded_intensity w hT hA
    direct_finite := directEnergy_finite (g.measurable_paddedDensity w T) hm hi
    pair_finite := ((g.padded_pair w hT).trans_lt ENNReal.ofReal_lt_top).ne
    moment_finite := hi }

/-- Lemmas 4.2 and 5.1 combined, including the signs of both errors. -/
theorem realize_bounds (hT : 0 < T) :
    (g.realize w T hT).indirectEnergy ≤ -(g.G w : ℝ) + 2 * (g.K : ℝ)^2 / T ∧
    (densityMoment (g.realize w T hT).ρ).toReal ≤ (g.Hhat w : ℝ) + (g.K : ℝ)^2 / T := by
  constructor
  · have hd := ENNReal.toReal_mono (g.realize w T hT).direct_finite (g.padded_direct w T)
    have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top (g.padded_pair w hT)
    have hD : 0 ≤ (g.directSum w : ℝ) / (2 * (g.Q : ℝ)^2) := by
      apply div_nonneg _ (by positivity)
      apply Rat.cast_nonneg.mpr
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (by positivity) (g.A_pos i j).le
    have hP : 0 ≤ (g.pairSum w : ℝ) / g.Q + 2 * (g.K : ℝ)^2 / T := by
      apply add_nonneg _ (by positivity)
      apply div_nonneg _ (by positivity)
      apply Rat.cast_nonneg.mpr
      unfold pairSum
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => ?_
      split
      · cases w a i <;> cases w a j <;> simp [pair, (g.B_pos _ _).le]
      · exact le_rfl
    rw [ENNReal.toReal_ofReal hD] at hd
    rw [ENNReal.toReal_ofReal hP] at hp
    unfold Law.indirectEnergy G
    push_cast
    refine (sub_le_sub hp hd).trans ?_
    linarith
  · have hh := g.H_nonneg w
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (g.padded_moment w hT)).trans
      (add_le_add (g.density_bounds w).1 le_rfl)

theorem fixed_witness : ∃ L : Law g.K,
    L.indirectEnergy < -(g.quotient : ℝ) * (densityMoment L.ρ).toReal := by
  obtain ⟨u, hu⟩ := g.strict_witness
  have h := (Rat.cast_lt (K := ℝ)).mpr (g.padding_margin u hu)
  push_cast at h
  have hb : 0 < (g.quotient : ℝ) := by exact_mod_cast g.quotient_pos
  have hT : (0 : ℝ) < g.paddingRadius u := by
    unfold paddingRadius
    positivity
  obtain ⟨h₁, h₂⟩ := g.realize_bounds u hT
  refine ⟨g.realize u _ hT, ?_⟩
  have h₃ := mul_le_mul_of_nonneg_left h₂ hb.le
  rw [add_mul, add_div, mul_div_assoc (g.quotient : ℝ)] at h
  linarith

end Grid

/-- The lower witness required by Theorem 1.1, for all levels. -/
theorem fixed_particle_witness (n : ℕ) :
    ∃ L : Law (3 * 2^(3*n)), L.indirectEnergy < -(b n : ℝ) * (densityMoment L.ρ).toReal := by
  have hk : (level n).K = 3 * 2^(3*n) := by
    change 3 * (2^n)^3 = _
    rw [Nat.mul_comm 3 n, pow_mul]
  rw [← hk]
  exact (level n).fixed_witness

end ProofAtlas.LiebOxford
