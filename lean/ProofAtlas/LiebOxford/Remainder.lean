module

public import ProofAtlas.LiebOxford.Effective

/-!
# The unrounded remainder in the §7 error table

The encoding gives 11/2 from partition, kernels and rounding of rows,
and a further unit from density rounding and the moment quotient.
Localization contributes another 5, all in units of 1/t.
-/

@[expose] public noncomputable section
namespace ProofAtlas.LiebOxford

open MeasureTheory
open scoped ENNReal

theorem encode_local_sharp (n : ℕ) (hn : 1 ≤ n)
    (N : ℕ) (L : Law N) (A : Set Point) (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    (hm : (volume.withDensity L.ρ) A ≤ ENNReal.ofReal (((level n).t : ℝ)^3)) :
    Grid.localF L A ≤
      ((b n : ℝ) + (13/2) / (level n).t) * (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)).toReal := by
  let I := ∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)
  by_cases hz : I = 0
  · rw [show (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)) = 0 from hz, ENNReal.toReal_zero,mul_zero]
    exact local_zero_bound L hA hz
  have ht : (0 : ℝ) < (level n).t := by exact_mod_cast (level n).ht
  have hfin : I ≠ ∞ := local_moment_finite L A
  have hI := ENNReal.toReal_pos hz hfin
  have hmass : (volume.withDensity (L.dilate _ hI).ρ) (dilateSet I.toReal A) ≤
      ((level n).t : ℝ≥0∞)^3 := by
    rw [L.dilate_mass_on hI hA]
    rwa [ENNReal.ofReal_pow ht.le, ENNReal.ofReal_natCast] at hm
  have hnorm : (∫⁻ x in dilateSet I.toReal A, (L.dilate _ hI).ρ x ^ (4/3 : ℝ)) ≤ 1 := by
    rw [L.dilate_moment_on hI hA, ENNReal.ofReal_toReal hfin]
    exact (ENNReal.inv_mul_cancel hz hfin).le
  obtain ⟨m,w,hw,hf⟩ := encode_bounded_piece n (L.dilate _ hI)
    (measurable_dilateSet _ hA) (bounded_dilateSet hI hb) hmass hnorm
  rw [L.dilate_localF hI hA] at hf
  apply (div_le_iff₀ hI).mp
  refine (hf.trans (add_le_add (level_family_upper valid_eight n hn w hw) le_rfl)).trans_eq ?_
  rw [add_assoc,← div_div]
  ring

theorem universal_bound_sharp (n : ℕ) (hn : 1 ≤ n) :
    ValidConstant ((b n : ℝ) + (23/2) / 2^n) := by
  have ht : (0 : ℝ) < (level n).t := by exact_mod_cast (level n).ht
  have h := local_to_global (((level n).t : ℝ)^3) (by positivity) _ (encode_local_sharp n hn)
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul ht.le,
    show ((↑(3:ℕ) : ℝ) * (1/3)) = 1 by norm_num, Real.rpow_one,
    ← div_eq_mul_inv, add_assoc, ← add_div] at h
  have he : ((level n).t : ℝ) = 2^n := by change ((2^n:ℕ) : ℝ) = _; push_cast; rfl
  rwa [he,show (13:ℝ)/2 + 5 = 23/2 by norm_num] at h

theorem sharp_remainder (n : ℕ) (hn : 1 ≤ n) :
    0 < sharp - (b n : ℝ) ∧ sharp - (b n : ℝ) ≤ (23/2) / 2^n :=
  ⟨sub_pos.mpr (ValidConstant.above_b sharp_least.1 n),
    sub_le_iff_le_add'.mpr (sharp_least.2 (universal_bound_sharp n hn))⟩

end ProofAtlas.LiebOxford
