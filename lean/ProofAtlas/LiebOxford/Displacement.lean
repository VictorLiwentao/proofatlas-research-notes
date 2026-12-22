module

public import ProofAtlas.LiebOxford.Newton
public import ProofAtlas.LiebOxford.Kernels

/-!
# Coulomb energy of independently displaced pairs

The estimate for a pair of slots holds at every pair of locations in the
input cells, including coincident locations and repeated labels.
-/

@[expose] public section

namespace ProofAtlas.LiebOxford

open MeasureTheory
open scoped ENNReal

theorem newton_upper {a : ℝ} (ha : 0 < a) (x : Point) :
    (∫⁻ z, coulomb z x ∂uniformBall a) ≤
      min (coulomb 0 x) (ENNReal.ofReal (3 / (2*a))) := by
  rw [newton ha, coulomb, edist_dist, dist_zero_left]
  split
  next hx =>
    apply le_min
    · rcases (norm_nonneg x).eq_or_lt with h₀ | h₀
      · rw [← h₀, ENNReal.ofReal_zero, ENNReal.inv_zero]
        exact le_top
      rw [← ENNReal.ofReal_inv_of_pos h₀]
      apply ENNReal.ofReal_le_ofReal
      have h : 0 ≤ (a - ‖x‖)^2 * (2*a + ‖x‖) := by positivity
      field_simp
      linarith
    · exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
  next hx =>
    have h₀ := ha.trans (not_le.mp hx)
    apply le_min
    · rw [one_div, ENNReal.ofReal_inv_of_pos h₀]
    · apply ENNReal.ofReal_le_ofReal
      field_simp
      linarith

theorem displaced_one {a : ℝ} (ha : 0 < a) (x y : Point) :
    (∫⁻ z, coulomb (x+z) y ∂uniformBall a) ≤
      min (coulomb x y) (ENNReal.ofReal (3 / (2*a))) := by
  have he (z : Point) : coulomb z (y-x) = coulomb (x+z) y := by
    simp only [coulomb, edist_eq_enorm_sub, show z - (y-x) = (x+z)-y by abel]
  have h := newton_upper ha (y-x)
  simp_rw [he, add_zero] at h
  exact h

theorem displaced_pair {a : ℝ} (ha : 0 < a) (x y : Point) :
    (∫⁻ u, ∫⁻ v, coulomb (x+u) (y+v) ∂uniformBall a ∂uniformBall a) ≤
      min (coulomb x y) (ENNReal.ofReal (3 / (2*a))) := by
  have he (u v : Point) : coulomb (x+u) (y+v) = coulomb (y+v) (x+u) := by
    rw [coulomb, coulomb, edist_comm]
  have hc (u : Point) : coulomb y (x+u) = coulomb (x+u) y := by
    rw [coulomb, coulomb, edist_comm]
  simp_rw [he]
  refine le_trans (lintegral_mono (fun u => displaced_one ha y (x+u))) ?_
  simp_rw [hc]
  apply le_trans _ (displaced_one ha x y)
  exact lintegral_mono (fun u => min_le_left _ _)

/-- Pair bound in Lemma 5.1 on the actual rational grid. -/
theorem Grid.pair_realization {g : Grid} {i j : g.Cell} {z x y : Point}
    (hx : x ∈ g.cube z i) (hy : y ∈ g.cube z j) :
    (∫⁻ u, ∫⁻ v, coulomb (x+u) (y+v) ∂uniformBall g.s ∂uniformBall g.s) ≤
      ENNReal.ofReal (g.B i j) := by
  refine (displaced_pair g.s_pos x y).trans ?_
  by_cases h : x = y
  · subst y
    have hd := (Grid.cell_dist hx hy).1
    rw [dist_self] at hd
    refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hs := g.s_pos
    unfold B
    push_cast
    rw [max_eq_left (by linarith)]
    field_simp
    norm_num
  · rw [coulomb, edist_dist, ← ENNReal.ofReal_inv_of_pos (dist_pos.mpr h),
      ← ENNReal.ofReal_min, ← one_div]
    exact ENNReal.ofReal_le_ofReal (Grid.B_bounds hx hy h).1

/-- Direct lower bound integrated over independent displacements. -/
theorem Grid.direct_realization {g : Grid} {i j : g.Cell} {z x y : Point}
    (hx : x ∈ g.cube z i) (hy : y ∈ g.cube z j) :
    ENNReal.ofReal (g.A i j) ≤
      (∫⁻ u, ∫⁻ v, coulomb (x+u) (y+v) ∂uniformBall g.s ∂uniformBall g.s) := by
  have hp := uniformBall_prob g.s_pos
  have he : ENNReal.ofReal (g.A i j) =
      ∫⁻ _u, ∫⁻ _v, ENNReal.ofReal (g.A i j) ∂uniformBall g.s ∂uniformBall g.s := by simp
  rw [he]
  apply lintegral_mono_ae
  filter_upwards [uniformBall_support g.s] with u hu
  apply lintegral_mono_ae
  filter_upwards [uniformBall_support g.s] with v hv
  apply Grid.A_displaced hx hy
  · simpa [dist_eq_norm] using hu.le
  · simpa [dist_eq_norm] using hv.le

end ProofAtlas.LiebOxford
