module

public import ProofAtlas.LiebOxford.BallStep
public import ProofAtlas.LiebOxford.Adaptive
public import ProofAtlas.LiebOxford.Limit

/-!
# Stopping the localization process

We use the same enclosing radius r/2 for all children of a piece of radius
r. The volume bound and the budget inequality are valid with this choice.
A common depth follows from absolute continuity of the density integral.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford
namespace Local

open MeasureTheory Metric Set
open scoped ENNReal

variable {N : ℕ} {M C r : ℝ} {A : Set Point}

def vol (r : ℝ) := 4 * Real.pi / 3 * r^3

theorem volume_child {r : ℝ} (hr : 0 < r) (p : Layer) :
    volume (child r p) ≤ ENNReal.ofReal (vol (r/2)) := by
  refine (measure_mono (μ := volume) (child_subset hr p)).trans_eq ?_
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (half_pos hr).le,
    ← ENNReal.ofReal_mul (by positivity)]
  unfold vol
  congr 1
  ring

theorem volume_bound (hb : Bornology.IsBounded A) :
    ∃ r : ℝ, 0 < r ∧ volume A ≤ ENNReal.ofReal (vol r) := by
  obtain ⟨s, hs⟩ := (isBounded_iff_subset_ball (0 : Point)).mp hb
  refine ⟨max s 1, by positivity, ?_⟩
  have hh : A ⊆ ball (0 : Point) (max s 1) :=
    hs.trans (ball_subset_ball (le_max_left _ _))
  refine (measure_mono (μ := volume) hh).trans_eq ?_
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  unfold vol
  congr 1
  ring

theorem child_integrals (hA : MeasurableSet A) (hr : 0 < r) {f : Point → ℝ}
    (hf : Integrable f (volume.restrict A)) :
    Integrable (fun p => ∫ x in A ∩ child r p, f x) (cover r) ∧
      (∫ p, ∫ x in A ∩ child r p, f x ∂volume ∂cover r) = ∫ x in A, f x := by
  have h := integrate_children (ν := cover r) (measurable_child r) (cover_point hr) hf
  simpa only [mem_ofPred_eq, ofPred_mem_eq, Measure.restrict_restrict' hA,
    inter_comm _ A] using h

def rho (L : Law N) (x : Point) := (L.ρ x).toReal

theorem rho_int (L : Law N) : Integrable (rho L) volume :=
  integrable_toReal_of_lintegral_ne_top L.measurable.aemeasurable (by rw [L.mass]; simp)

theorem moment_int (L : Law N) : Integrable (fun x => rho L x ^ (4/3:ℝ)) volume := by
  simp only [rho, ENNReal.toReal_rpow]
  exact integrable_toReal_of_lintegral_ne_top (L.measurable.pow_const _).aemeasurable L.moment_finite

theorem moment_eq (L : Law N) (A : Set Point) :
    (∫ x in A, rho L x ^ (4/3:ℝ)) = (∫⁻ x in A, L.ρ x ^ (4/3:ℝ)).toReal := by
  simp only [rho, ENNReal.toReal_rpow]
  apply integral_toReal (L.measurable.pow_const _).aemeasurable
  filter_upwards [ae_restrict_of_ae L.density_finite] with x hx
  exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx.ne)

theorem mass_le (L : Law N) (hA : MeasurableSet A) (hM : 0 < M)
    (h : (∫ x in A, rho L x) ≤ M) : (volume.withDensity L.ρ) A ≤ ENNReal.ofReal M := by
  let _ := isFiniteMeasure_withDensity (show (∫⁻ x, L.ρ x) ≠ ∞ by rw [L.mass]; simp)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hM.le, withDensity_apply _ hA,
    ← integral_toReal L.measurable.aemeasurable (ae_restrict_of_ae L.density_finite)]
  exact h

def estimate (L : Law N) (C M r : ℝ) (A : Set Point) : Prop :=
  Grid.localF L A ≤ C * (∫ x in A, rho L x ^ (4/3:ℝ)) +
    ∫ x in A, budget M r (rho L x)

theorem join (L : Law N) (hA : MeasurableSet A) (hM : 0 < M) (hr : 0 < r)
    (hv : volume A ≤ ENNReal.ofReal (vol r)) (hm : M ≤ ∫ x in A, rho L x)
    (sub : ∀ p, estimate L C M (r/2) (A ∩ child r p)) : estimate L C M r A := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  let _ := isFiniteMeasure_restrict.mpr hfin
  have hρ : Integrable (rho L) (volume.restrict A) := (rho_int L).integrableOn
  have hI : Integrable (fun x => rho L x ^ (4/3:ℝ)) (volume.restrict A) :=
    (moment_int L).integrableOn
  have hv' : (volume.restrict A).real univ ≤ vol r := by
    rw [Measure.real, Measure.restrict_apply_univ]
    exact (ENNReal.le_ofReal_iff_toReal_le hfin (by unfold vol; positivity)).mp hv
  have hd := budget_drop hM hr (fun _ => ENNReal.toReal_nonneg) hρ hI hv' hm
  obtain ⟨hi, he⟩ := child_integrals hA hr hI
  obtain ⟨bi, be⟩ := child_integrals hA hr (budget_integrable M (r/2) hρ hI)
  obtain ⟨fi, fe⟩ := ball_localization L hA hr
  have h := integral_mono fi ((hi.const_mul C).add bi) sub
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.const_mul C) bi, integral_const_mul, he, be] at h
  unfold estimate
  exact fe.trans ((add_le_add h hd).trans_eq (by unfold rho; ring))

/-- At depth zero, the common bound on the mass ensures stopping. An earlier
stop is allowed at each piece, independent of all other pieces. -/
theorem stop (L : Law N) (hM : 0 < M)
    (h : ∀ A : Set Point, MeasurableSet A → Bornology.IsBounded A →
      (volume.withDensity L.ρ) A ≤ ENNReal.ofReal M →
      Grid.localF L A ≤ C * (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)).toReal)
    (j : ℕ) (hr : 0 < r) (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    (hv : volume A ≤ ENNReal.ofReal (vol r))
    (depth : ∀ B : Set Point, volume B ≤ ENNReal.ofReal (vol r * (1/8 : ℝ)^j) →
      (∫ x in B, rho L x) ≤ M) : estimate L C M r A := by
  have early (B : Set Point) (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
      (s : ℝ) (hm : (∫ x in B, rho L x) ≤ M) : estimate L C M s B := by
    unfold estimate
    rw [moment_eq]
    exact (h B hB hb (mass_le L hB hM hm)).trans
      (le_add_of_nonneg_right (integral_nonneg fun x => le_max_right _ _))
  induction j generalizing A r with
  | zero =>
    exact early A hA hb r (depth A (by simpa using hv))
  | succ j ih =>
    rcases le_total (∫ x in A, rho L x) M with hm | hm
    · exact early A hA hb r hm
    refine join L hA hM hr hv hm fun p =>
      ih (half_pos hr) (hA.inter measurableSet_ball) (hb.subset inter_subset_left)
        ((measure_mono inter_subset_right).trans (volume_child hr p)) ?_
    intro B hB
    apply depth
    rw [show vol r * (1/8:ℝ)^(j+1) = vol (r/2) * (1/8:ℝ)^j by unfold vol; ring]
    exact hB

end Local

open MeasureTheory Set Local
open scoped ENNReal

/-- Proposition 3.2 and the passage to unbounded support. The hypothesis only
concerns the restrictions where the algorithm stops. -/
theorem local_to_global (M : ℝ) (hM : 0 < M) (C : ℝ)
    (h : ∀ (N : ℕ) (L : Law N) (A : Set Point), MeasurableSet A → Bornology.IsBounded A →
      (volume.withDensity L.ρ) A ≤ ENNReal.ofReal M →
      Grid.localF L A ≤ C * (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)).toReal) :
    ValidConstant (C + 5 * M ^ (-(1/3:ℝ))) := by
  apply valid_of_bounded
  intro N L A hA hb
  obtain ⟨r, hr, hv⟩ := volume_bound hb
  obtain ⟨j, hj⟩ := uniform_depth (rho_int L) hM (vol r)
  have hi := stop L hM (h N L) j hr hA hb hv hj
  have ht := budget_total hM hr (ρ := rho L) (μ := volume.restrict A)
    (fun _ => ENNReal.toReal_nonneg) (rho_int L).integrableOn (moment_int L).integrableOn
  unfold estimate at hi
  rw [← moment_eq, add_mul, Real.rpow_neg hM.le, ← div_eq_mul_inv]
  exact hi.trans (add_le_add le_rfl ht)

end ProofAtlas.LiebOxford
