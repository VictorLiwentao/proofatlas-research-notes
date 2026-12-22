module

public import ProofAtlas.Nirenberg.ProfileLimit
public import ProofAtlas.Nirenberg.GauntBound
public import ProofAtlas.Nirenberg.MetricSelection

/-! # Theorem 1.1, lower estimate for the actual sphere spectral sequence -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Spectral.Series
open Surface Harmonic Filter Topology

theorem eventual_lower {K : Sphere → ℝ} (hK : Smooth K) {b : ℝ} (hb : b < beta K) :
    ∀ᶠ n in atTop, b < spectralScore K n := by
  rcases lt_or_ge b 0 with h | h
  · exact Eventually.of_forall fun _ => h.trans_le (le_max_left _ _)
  obtain ⟨a,w,ha,hw,he⟩ := (lt_beta_iff_profile hK h).mp hb
  obtain ⟨P,hP⟩ := products_gaunt
  let C := pairing (w - lapSphere w) (w - lapSphere w)
  have h₁ := lowerValue_le gaunt_supported a (h2_bound hw) hP (profile_coeff_tendsto hw he)
  have h₂ := lowerValue_tendsto a (1+a^2+C) (216*P + 2*(4*P*(2*(a^2+C))^3*C))
  filter_upwards [h₁, h₂.eventually_const_lt ha] with n hn hn'
  exact hn'.trans_le (hn.trans (le_max_right _ _))

theorem beta_le_liminf {K : Sphere → ℝ} (hK : Smooth K) :
    beta K ≤ liminf (spectralScore K) atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (spectralScore K) :=
    ⟨7 + 6 * pairing K K, (eventually_gt_atTop 0).mono fun _ hn => (score_bounded hK hn).le⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  exact le_liminf_of_le hu.isCoboundedUnder_ge ((eventual_lower hK hb).mono fun _ h => h.le)

end ProofAtlas.Nirenberg.Spectral.Series
