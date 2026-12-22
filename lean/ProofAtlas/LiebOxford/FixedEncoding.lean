module

public import ProofAtlas.LiebOxford.FixedArrays
public import ProofAtlas.LiebOxford.Partition

/-!
# Encoding with an actual count bound

For laws of N particles with N ≤ t³, the law can be encoded directly
with rows of length N. The numbers of cells, rows and bits for the
moment quotient remain those of the original level.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Finset
open scoped ENNReal

variable {N : ℕ}

theorem level_slots (n : ℕ) (h : N ≤ (level n).t^3) : N ≤ (level n).K :=
  h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))

private theorem round_fixed_loss (n : ℕ) (hN : 0 < N) (h : N ≤ (level n).t^3)
    {m : ℝ} (hm : m ≤ ((level n).t : ℝ)^3) :
    m * (((level n).resize hN).K * (((level n).side : ℝ)^3 + 1)) /
      (2 * (level n).s * (level n).Q) ≤ 1 / (2 * (level n).t) := by
  let g := level n
  have hq := Nat.zero_lt_of_lt g.hQ
  have hs := g.s_pos
  have hk : (((level n).resize hN).K : ℝ) ≤ g.K := by exact_mod_cast level_slots n h
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hm (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity)
      (by positivity)) (by positivity)).trans_eq ?_
  have heQ : (g.Q : ℝ) = (g.K : ℝ) * ((g.side : ℝ)^3 + 1) * (g.t : ℝ)^6 := by
    simp [g, level]
  have hes : (g.s : ℝ) = 1 / (g.t : ℝ)^2 := by simp [g, level]
  have hk0 := g.hK
  have ht := g.ht
  rw [heQ, hes]
  change (g.t : ℝ)^3 * _ / _ = 1 / (2 * g.t)
  field_simp
  rfl

/-- The original restriction fits in the shorter rows, even before support
reduction. Compression therefore uses only row types of count at most N. -/
theorem encode_fixed_piece (n : ℕ) (hN : 0 < N) (h : N ≤ (level n).t^3)
    (L : Law N) {D : Set Point} (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (hI : (∫⁻ x in D, L.ρ x ^ (4/3 : ℝ)) ≤ 1) :
    let f := (level n).resize hN
    ∃ m : ℕ, ∃ w : Fin m → f.Word, (∑ c, f.H (w c)) ≤ 1 ∧
      Grid.localF L D ≤ (∑ c, (f.G (w c) : ℝ)) + 11 / (2 * f.t) := by
  let g := level n
  intro f
  have ht : (0 : ℝ) < g.t := by exact_mod_cast g.ht
  have hmass : (volume.withDensity L.ρ) D ≤ ↑(g.t^3) := by
    rw [withDensity_apply _ hD]
    exact (setLIntegral_le_lintegral _ _).trans
      (L.mass.trans_le (Nat.cast_le.mpr h))
  obtain ⟨m, z, hd, hF⟩ := g.partition_F L hD hb ((g.t : ℝ)^3) (by positivity) (by
    rw [ENNReal.ofReal_pow ht.le, ENNReal.ofReal_natCast]
    exact hmass.trans_eq (Nat.cast_pow _ _))
  obtain ⟨p, hp, hprob, hm, hH, hG⟩ := f.encode_family_of_cap L hD (g.t^3) (pow_pos g.ht 3)
    (min_le_right _ N) hmass hI z hd
  rw [Nat.cast_pow] at hm hG
  obtain ⟨w, hw, hR⟩ := f.round_family p hp hprob
  have hE := hR.trans (add_le_add le_rfl (round_fixed_loss n hN h hm))
  have hk : (f.K : ℝ) ≤ g.K := by exact_mod_cast level_slots n h
  have hP : f.K * f.halfLoss.toReal * (g.t : ℝ)^3 ≤ 1 / (g.t : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg)
      (by positivity)).trans (level_pair_bound n)
  refine ⟨m, w, hw.trans hH, hF.trans ?_⟩
  have hs := hG.trans (add_le_add (add_le_add hE (level_sqrt_bound n)) hP)
  refine (add_le_add hs le_rfl).trans_eq ?_
  rw [level_width, show level n = g from rfl]
  change _ + (((g.t : ℝ)^3)^2 / (g.t : ℝ)^7) = _ + 11 / (2 * (g.t : ℝ))
  field_simp
  ring

end ProofAtlas.LiebOxford
