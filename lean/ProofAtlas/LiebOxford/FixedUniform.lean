module

public import ProofAtlas.LiebOxford.FixedEncoding
public import ProofAtlas.LiebOxford.FixedPadding
public import ProofAtlas.LiebOxford.Truncation

/-!
# Corollary 7.1, approximation uniform in the particle number

The lower bound uses arbitrary padding radii for each retained score.
For the upper bound at small N, both compression and rounding take place
on rows of length N. Only the comparison with the moment quotient uses
the full-length arrays.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal

variable {N : ℕ} {C : ℝ}

theorem Grid.quotient_lt_validAt (g : Grid) (hc : ValidAt g.K C) :
    (g.quotient : ℝ) < C := by
  have h := (hc g.witnessLaw).trans_lt g.witnessLaw_strict
  exact neg_lt_neg_iff.mp (lt_of_mul_lt_mul_right h (g.witnessLaw.moment_pos g.hK).le)

theorem Grid.score_le_validAt (g : Grid) (w : g.Word) (hc : ValidAt g.K C) :
    (g.score w : ℝ) ≤ C := by
  have hc' : 0 < C := lt_trans (by exact_mod_cast g.quotient_pos) (g.quotient_lt_validAt hc)
  have hH : (0 : ℝ) ≤ g.Hhat w := by exact_mod_cast g.Hhat_nonneg w
  rw [Grid.score, Rat.cast_div, Rat.cast_max, Rat.cast_zero]
  rcases hH.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hc'.le
  rw [div_le_iff₀ h, max_le_iff]
  refine ⟨?_, by positivity⟩
  have ht : Tendsto (fun T : ℝ => C * (g.Hhat w : ℝ) + (2+C) * g.K^2 / T) atTop
      (𝓝 (C * (g.Hhat w : ℝ))) := by
    simpa using (tendsto_const_nhds (x := C * (g.Hhat w : ℝ))).add
      ((tendsto_const_nhds (x := (2+C)*(g.K : ℝ)^2)).div_atTop tendsto_id)
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  obtain ⟨h₁, h₂⟩ := g.realize_bounds w hT
  have h₃ := (hc (g.realize w T hT)).trans h₁
  rw [add_mul, add_div, mul_div_assoc C]
  linarith [mul_le_mul_of_nonneg_left h₂ hc'.le]

theorem ValidAt.above_bFixed (hc : ValidAt N C) (hN : 0 < N) (n : ℕ) :
    (bFixed n N : ℝ) < C := by
  unfold bFixed
  split
  next h => exact (level n).quotient_lt_validAt (hc.mono_number (level n).hK h)
  next =>
    let g := level (n+1)
    obtain ⟨w, hw⟩ := g.restricted_strict hN
    have hl := (g.resize hN).score_le_validAt (g.repack hN w) hc
    rw [g.repack_score hN] at hl
    exact lt_of_lt_of_le (by exact_mod_cast hw) hl

private theorem fixed_G_bound (n : ℕ) (hn : 1 ≤ n) (hN : 0 < N)
    (h : N ≤ (level n).t^3) (w : ((level n).resize hN).Word) :
    let g := level n
    let f := g.resize hN
    (f.G w : ℝ) ≤ ((g.restrictedQuotient N : ℝ) + 1 / g.t) * f.H w := by
  intro g f
  obtain ⟨v, hv⟩ := g.exists_restricted_score hN (level_slots n h) w
  have hs := f.score_le_valid w valid_eight
  have hs' : (0 : ℝ) ≤ f.score w := by exact_mod_cast f.score_nonneg w
  have ht : 0 < (g.t : ℝ) := by exact_mod_cast g.ht
  have hm : (f.score w : ℝ) * (1 - 1 / (16 * (g.t : ℝ))) ≤ (g.restrictedQuotient N : ℝ) := by
    have he := (Rat.cast_le (K := ℝ)).mpr (g.restricted_lower hN v)
    rw [hv] at he
    push_cast at he
    exact he
  have h' : (f.G w : ℝ) ≤ (f.score w : ℝ) * (f.Hhat w : ℝ) := by
    exact_mod_cast f.G_le_score_mul w
  refine (h'.trans (mul_le_mul_of_nonneg_left (f.density_bounds w).2 hs')).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (f.H_nonneg w)
  have hl : (f.Q : ℝ)^(-2/3 : ℝ) ≤ 1 / (16 * g.t) := level_density_error n hn
  have hle := mul_le_mul_of_nonneg_left hl hs'
  have he := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 1 / (16 * g.t))
  rw [show (1 : ℝ) / g.t = 16 * (1 / (16 * (g.t : ℝ))) by ring]
  linarith

theorem encode_fixed_local (n : ℕ) (hn : 1 ≤ n) (hN : 0 < N)
    (h : N ≤ (level n).t^3) (L : Law N) (A : Set Point)
    (hA : MeasurableSet A) (hb : Bornology.IsBounded A) :
    Grid.localF L A ≤ ((level n).restrictedQuotient N + 7 / ((level n).t : ℝ)) *
      (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)).toReal := by
  let g := level n
  let f := g.resize hN
  let I := ∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)
  by_cases hz : I = 0
  · rw [show (∫⁻ x in A, L.ρ x ^ (4/3 : ℝ)) = 0 from hz, ENNReal.toReal_zero, mul_zero]
    exact local_zero_bound L hA hz
  have ht : (0 : ℝ) < g.t := by exact_mod_cast g.ht
  have hfin : I ≠ ∞ := local_moment_finite L A
  have hI := ENNReal.toReal_pos hz hfin
  have hnorm : (∫⁻ x in dilateSet I.toReal A, (L.dilate _ hI).ρ x ^ (4/3 : ℝ)) ≤ 1 := by
    rw [L.dilate_moment_on hI hA, ENNReal.ofReal_toReal hfin]
    exact (ENNReal.inv_mul_cancel hz hfin).le
  obtain ⟨m, w, hw, hf⟩ := encode_fixed_piece n hN h (L.dilate _ hI)
    (measurable_dilateSet _ hA) (bounded_dilateSet hI hb) hnorm
  have hq : (0 : ℝ) < g.restrictedQuotient N := by exact_mod_cast g.restrictedQuotient_pos hN
  have hu : (∑ c, (f.G (w c) : ℝ)) ≤ (g.restrictedQuotient N : ℝ) + 1 / g.t := by
    refine (Finset.sum_le_sum fun c _ => fixed_G_bound n hn hN h (w c)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) hw
  rw [L.dilate_localF hI hA] at hf
  apply (div_le_iff₀ hI).mp
  refine (hf.trans (add_le_add hu le_rfl)).trans ?_
  change _ + 11 / (2 * (g.t : ℝ)) ≤ (g.restrictedQuotient N : ℝ) + 7 / g.t
  rw [add_assoc]
  apply add_le_add le_rfl
  field_simp
  norm_num

theorem restricted_valid (n : ℕ) (hn : 1 ≤ n) (hN : 0 < N)
    (h : N ≤ (level n).t^3) :
    ValidAt N ((level n).restrictedQuotient N + 7 / ((level n).t : ℝ)) := by
  intro L
  let A := fun i : ℕ => ball (0 : Point) i
  have hb : Monotone A := fun _ _ he => ball_subset_ball (Nat.cast_le.mpr he)
  let f := fun x => L.ρ x ^ (4/3 : ℝ)
  have ht := tendsto_atTop_iSup (f := fun i => ∫⁻ x in A i, f x)
    (fun _ _ he => lintegral_mono_set (hb he))
  rw [← setLIntegral_iUnion_of_directed f hb.directed_le, show (⋃ i, A i) = univ from
    iUnion_ball_nat _, Measure.restrict_univ] at ht
  have hi := ((ENNReal.tendsto_toReal L.moment_finite).comp ht).const_mul
    ((level n).restrictedQuotient N + 7 / ((level n).t : ℝ))
  rw [neg_mul]
  exact neg_le.mp (le_of_tendsto_of_tendsto' (tendsto_localF L) hi fun i =>
    encode_fixed_local n hn hN h L (A i) measurableSet_ball isBounded_ball)

/-- Upper certificate at every particle number, uniform even as N → ∞. -/
theorem valid_bFixed (n : ℕ) (hn : 1 ≤ n) (hN : 0 < N) :
    ValidAt N ((bFixed n N : ℝ) + 12 / 2^n) := by
  unfold bFixed
  split
  next => exact (universal_bound n hn).at_number hN
  next hsmall =>
    have h : N ≤ (level (n+1)).t^3 := by
      have he : (level (n+1)).t = (level n).t * 2 := pow_succ 2 n
      rw [he, mul_pow]
      change ¬3 * (level n).t^3 ≤ N at hsmall
      omega
    have hv := restricted_valid (n+1) (by omega) hN h
    have he : ((level (n+1)).t : ℝ) = 2^n * 2 := by
      change ((2^(n+1) : ℕ) : ℝ) = _
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    rw [he] at hv
    have hl : (7:ℝ) / (2^n * 2) ≤ 12 / 2^n := by field_simp; norm_num
    exact fun L => (mul_le_mul_of_nonneg_right (neg_le_neg (add_le_add le_rfl hl))
      ENNReal.toReal_nonneg).trans (hv L)

/-- Corollary 7.1. Both constants are defined by the original formulas. -/
theorem uniform_fixed (n N : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt N c} Λ ∧
      0 ≤ Λ - (bFixed n N : ℝ) ∧ Λ - (bFixed n N : ℝ) ≤ 12 / 2^n := by
  obtain ⟨Λ, hΛ⟩ := least_validAt hN
  have hl := ValidAt.above_bFixed hΛ.1 hN n
  have hu := hΛ.2 (valid_bFixed n hn hN)
  exact ⟨Λ, hΛ, sub_nonneg.mpr hl.le, by linarith⟩

end ProofAtlas.LiebOxford
