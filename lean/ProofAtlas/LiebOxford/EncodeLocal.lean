module

public import ProofAtlas.LiebOxford.ScoreBound
public import ProofAtlas.LiebOxford.Dilation
public import ProofAtlas.LiebOxford.Partition

/-!
# Encoding an arbitrary bounded piece of small mass

The law itself can have unbounded support and arbitrarily many particles.
The estimate only restricts the expected mass in A. In particular there
is no normalization assumption on the 4/3 moment.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory
open scoped ENNReal

/-- End of §6, with all grid and moment parameters fixed by n. -/
theorem encode_local (h8 : ValidConstant 8) (n : ℕ) (hn : 1 ≤ n)
    (N : ℕ) (L : Law N) (A : Set Point) (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    (hm : (volume.withDensity L.ρ) A ≤ ENNReal.ofReal (((level n).t : ℝ)^3)) :
    Grid.localF L A ≤
      ((b n : ℝ) + 7 / (level n).t) * (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)).toReal := by
  let I := ∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)
  by_cases hz : I = 0
  · rw [show (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)) = 0 from hz, ENNReal.toReal_zero, mul_zero]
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
  obtain ⟨m, w, hw, hf⟩ := encode_bounded_piece n (L.dilate _ hI)
    (measurable_dilateSet _ hA) (bounded_dilateSet hI hb) hmass hnorm
  rw [L.dilate_localF hI hA] at hf
  apply (div_le_iff₀ hI).mp
  refine (hf.trans (add_le_add (level_family_upper h8 n hn w hw) le_rfl)).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  field_simp
  norm_num

end ProofAtlas.LiebOxford
