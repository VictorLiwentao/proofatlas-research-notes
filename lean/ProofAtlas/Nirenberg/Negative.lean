module

public import ProofAtlas.Nirenberg.Interpolation
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Strong negative Sobolev closure on the round sphere

We use the isometric coordinates fᵢ / √((1+λᵢ)^s) in Mathlib's ℓ².
The closure below uses the norm topology on the entire sequence space.
Arbitrary elements are limits of rescaled finite harmonic polynomials.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Surface Filter Topology

variable {s b C : ℝ} {F K v : Sphere → ℝ} {L : ℕ}

/-- Coordinates in H⁻ˢ after the isometric change of scale. -/
abbrev Negative := lp (fun _ : Mode => ℝ) 2

def negative (hs : 0 ≤ s) (hK : Smooth K) : Negative :=
  ⟨fun i => coefficient K i / Real.sqrt (weight i ^ s), by
    apply memℓp_gen
    norm_num [Real.norm_eq_abs]
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (bessel_l2 hK).summable
    · positivity
    · simp only [div_pow, sq_abs, Real.sq_sqrt (Real.rpow_nonneg (weight_pos i).le s)]
      exact div_le_self (sq_nonneg _) (Real.one_le_rpow (weight_ge_one _) hs)⟩

theorem negative_apply (hs : 0 ≤ s) (hK : Smooth K) (i : Mode) :
    negative hs hK i = coefficient K i / Real.sqrt (weight i ^ s) := rfl

theorem negative_hasSum (hs : 0 ≤ s) (hF : Smooth F) (hK : Smooth K) :
    HasSum (fun i => (coefficient F i - coefficient K i)^2 / (weight i ^ s))
      (‖negative hs hF - negative hs hK‖^2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (negative hs hF - negative hs hK)
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
  exact h.congr_fun fun i => by
    rw [lp.coeFn_sub, Pi.sub_apply, negative_apply, negative_apply, ← sub_div,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Real.rpow_nonneg (weight_pos _).le _)]

/-- Curvatures of actual smooth reciprocal factors above the prescribed floor. -/
def atFloor (hs : 0 ≤ s) (b : ℝ) : Set Negative :=
  {x | ∃ F v, ∃ h : Solves F v, (∀ q, b ≤ v q) ∧ negative hs h.realizes.smooth_target = x}

theorem closure_one (hK : Smooth K) (hb : 0 < b) :
    negative zero_le_one hK ∈ closure (atFloor zero_le_one b) ↔
      ∃ v, Solves K v ∧ ∀ q, b ≤ v q := by
  constructor
  · intro h
    by_cases hβ : b ≤ beta K
    · obtain ⟨v,hv,hm⟩ := beta_attained hK (hb.trans_le hβ)
      exact ⟨v,hv,fun q => (hβ.trans hm.ge).trans (hv.1.minimum_le q)⟩
    obtain ⟨δ,hδ,hd⟩ := dual_gap hK (lt_of_not_ge hβ)
    obtain ⟨x,⟨F,v,hv,hf,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp h _ hδ
    have ht := (negative_hasSum zero_le_one hv.realizes.smooth_target hK).tsum_eq
    simp only [Real.rpow_one] at ht
    have hle := hd F v hv hf
    rw [dist_comm,dist_eq_norm] at hx
    rw [dualSq] at hle
    simp only [Pi.sub_apply,ht] at hle
    exact (hle.not_gt (pow_lt_pow_left₀ hx (norm_nonneg _) (by decide))).elim
  · rintro ⟨v,hv,hf⟩
    exact subset_closure ⟨K,v,hv,hf,rfl⟩

theorem negative_dense (hs : 0 ≤ s) (x : Negative) :
    ∃ f : ℕ → Sphere → ℝ, ∃ h : ∀ k, Smooth (f k),
      Tendsto (fun k => negative hs (h k)) atTop (𝓝 x) := by
  let a : Coeff := fun i => x i * Real.sqrt (weight i ^ s)
  refine ⟨fun k => synth k a, fun k => smooth_synth k _, ?_⟩
  have h := (lp.hasSum_single (p := 2) (by norm_num) x).comp modes_exhaust
  apply h.congr
  intro k
  ext i
  simp only [Function.comp_apply,lp.coeFn_sum, Finset.sum_apply,lp.coeFn_single,
    Finset.sum_pi_single, negative_apply, coefficient_synth, proj, a]
  by_cases hi : i ∈ modes k
  · simp [hi, (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (weight_pos i) s)).ne']
  · simp [hi]

theorem Match.negative_tail (hm : Match K b L F v) (hK : Smooth K) (hs : 0 ≤ s)
    (hL : 1 ≤ L) :
    ‖negative hs hm.1.realizes.smooth_target - negative hs hK‖^2 ≤
      (roundNorm F + roundNorm K)^2 / (((L:ℝ)^2)^s) := by
  have hF := hm.1.realizes.smooth_target
  have he : Smooth (F-K) := hF.sub hK
  have h := bessel_l2 he
  rw [coefficient_sub hF hK, ← roundNorm_sq] at h
  have hd : 0 < ((L:ℝ)^2)^s := by positivity
  have ha := negative_hasSum hs hF hK
  rw [← ha.tsum_eq]
  refine ha.summable.tsum_le_of_sum_le fun t => ?_
  rw [le_div_iff₀ hd, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) ((h t).trans
    (pow_le_pow_left₀ (roundNorm_nonneg _) (roundNorm_sub hF hK) 2))
  intro i _
  by_cases hi : i ∈ modes L
  · simp [hm.2.2 i hi]
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (weight_pos i) _), Pi.sub_apply]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.rpow_le_rpow (sq_nonneg _) _ hs
  apply le_trans _ (tailWeight_le hi)
  unfold tailWeight
  linarith [Nat.cast_nonneg (α := ℝ) L]

/-- The squared version of the O(L^(1−s)) approximation in Corollary 6.2. -/
theorem Match.negative_rate (hm : Match K b L F v) (hK : Smooth K) (hs : 1 < s)
    (hL : 1 ≤ L) (hc : roundNorm F ≤ C * L) :
    ‖negative (zero_le_one.trans hs.le) hm.1.realizes.smooth_target -
      negative (zero_le_one.trans hs.le) hK‖^2 ≤
      (C + roundNorm K)^2 / (((L:ℝ)^2)^(s-1)) := by
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl : 0 < (L:ℝ)^2 := by positivity
  have hh : roundNorm F + roundNorm K ≤ (C + roundNorm K) * L := by
    linarith [mul_le_mul_of_nonneg_left h₁ (roundNorm_nonneg K)]
  refine (hm.negative_tail hK (zero_le_one.trans hs.le) hL).trans ?_
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg (roundNorm_nonneg _) (roundNorm_nonneg _)) hh 2)
    (Real.rpow_nonneg hl.le _)).trans ?_
  rw [mul_pow, show ((L:ℝ)^2)^s = ((L:ℝ)^2)^(s-1) * (L:ℝ)^2 by
    rw [← Real.rpow_add_one hl.ne', sub_add_cancel], mul_div_mul_right _ _ hl.ne']

/-- Linear growth of the matching cost for all sufficiently large cutoffs. -/
def LinearMatches (K : Sphere → ℝ) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in atTop, ∃ F v, Match K b L F v ∧ roundNorm F ≤ C * L

theorem LinearMatches.all_linear_matches (h : LinearMatches K b) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ F v, Match K b L F v ∧ roundNorm F ≤ C * (L + 1) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨C * (N+1), by positivity, fun L => ?_⟩
  obtain ⟨F,v,hv,hr⟩ := hN (N+L) (Nat.le_add_right _ _)
  refine ⟨F,v,⟨hv.1,hv.2.1,fun i hi => hv.2.2 i (mem_modes.mpr
    ((mem_modes.mp hi).trans (Nat.le_add_left _ _)))⟩, hr.trans ?_⟩
  rw [Nat.cast_add, mul_assoc]
  have hmul := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) L)
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

theorem LinearMatches.mem_closure (h : LinearMatches K b) (hK : Smooth K) (hs : 1 < s) :
    negative (zero_le_one.trans hs.le) hK ∈ closure (atFloor (zero_le_one.trans hs.le) b) := by
  obtain ⟨C,_,h⟩ := h
  have hl : Tendsto (fun L : ℕ => (L:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun L : ℕ => (C + roundNorm K)^2 / (((L:ℝ)^2)^(s-1))) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hs)).comp hl).const_div_atTop _
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨L,⟨F,v,hm,hc⟩,hL,he⟩ :=
    (h.and ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds (pow_pos hε 2))))).exists
  refine ⟨_,⟨F,v,hm.1,hm.2.1,rfl⟩,?_⟩
  rw [dist_comm, dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((hm.negative_rate hK hs hL hc).trans_lt he)

theorem dense_of_linear_matches (hs : 1 < s) (h : ∀ K, Smooth K → LinearMatches K b) :
    closure (atFloor (zero_le_one.trans hs.le) b) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨f,hf,ht⟩ := negative_dense (zero_le_one.trans hs.le) x
  exact isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall fun k => (h _ (hf k)).mem_closure (hf k) hs)

end ProofAtlas.Nirenberg.Interpolation
