module

public import ProofAtlas.Nirenberg.Closure

/-!
# Separation in H⁻¹ and the lower cost of interpolation

The feasible costs are stored as a set. Its infimum is used only when
there is a match, or in the realizable case where we supply a match.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg
open Harmonic Surface Filter Topology

variable {K F v : Sphere → ℝ} {b : ℝ}

/-- A strictly positive distance from an unrealizable target to every
metric satisfying a fixed floor. -/
theorem dual_gap (hK : Smooth K) (h : beta K < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F v, Solves F v → (∀ s, b ≤ v s) →
      δ^2 ≤ dualSq (coefficient F - coefficient K) := by
  by_contra! hn
  let d (n : ℕ) := 1 / ((n:ℝ)+1)
  choose G w hw hf hd using fun n => hn (d n) (by unfold d; positivity)
  have hb := hK.beta_nonneg.trans_lt h
  have ht : Tendsto (fun n => dualSq (coefficient (G n) - coefficient K)) atTop (𝓝 0) := by
    have hl : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have he := hl.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => tsum_nonneg fun i => div_nonneg (sq_nonneg _) (weight_pos i).le)
      (fun n => (hd n).le)
  obtain ⟨v,hv,hf',_⟩ := metric_compactness hK hw hb hf ht
  obtain ⟨s,hs⟩ := hv.1.minimum_attained
  exact h.not_ge ((hf' s).trans (hs.le.trans (hv.minimum_le_beta hK)))

/-- Upper semicontinuity in the H⁻¹ topology, last paragraph of §2. -/
theorem beta_upper_semicontinuous (hK : Smooth K) (h : beta K < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F, Smooth F →
      dualSq (coefficient F - coefficient K) < δ^2 → beta F < b := by
  obtain ⟨δ,hδ,hd⟩ := dual_gap hK h
  refine ⟨δ,hδ,fun F hF he => ?_⟩
  by_contra! hb
  obtain ⟨v,hv,hm⟩ := beta_attained hF ((hK.beta_nonneg.trans_lt h).trans_le hb)
  exact he.not_ge (hd F v hv fun s => (hb.trans hm.ge).trans (hv.1.minimum_le s))

namespace Interpolation

def roundNorm (F : Sphere → ℝ) : ℝ := Real.sqrt (pairing F F)

def curvature (v : Sphere → ℝ) :=
  v*v + (2:ℝ) • (v*lapSphere v) - (1/2:ℝ) • lapSphere (v*v)

theorem smooth_curvature (hv : Smooth v) : Smooth (curvature v) := by
  have hs : Smooth (v*v) := hv.mul hv
  exact (hs.add ((hv.mul (smooth_lapSphere hv)).scale 2)).sub ((smooth_lapSphere hs).scale _)

theorem curvature_chart (hv : Smooth v) (c : Bool) (p : Plane) :
    Q (v ∘ chart c) p = curvature v (chart c p) := by
  rw [Q_lap hv]
  change _ + _ - L (v*v) c p / 2 = _
  rw [isLap hv, isLap (show Smooth (v*v) from hv.mul hv)]
  simp only [curvature, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem curvature_mem {n : ℕ} (hv : v ∈ space n) : curvature v ∈ space (2*n) := by
  obtain ⟨G,hG,he⟩ := Q_mem hv
  have h : curvature v = G := by
    ext s
    obtain ⟨c,p,rfl⟩ := chart_covers s
    rw [← curvature_chart (smooth_mem hv), he]
  exact h.symm ▸ hG

def Match (K : Sphere → ℝ) (b : ℝ) (L : ℕ) (F v : Sphere → ℝ) : Prop :=
  Solves F v ∧ (∀ s, b ≤ v s) ∧ ∀ i ∈ modes L, coefficient F i = coefficient K i

def costs (K : Sphere → ℝ) (b : ℝ) (L : ℕ) : Set ℝ :=
  {r | ∃ F v, Match K b L F v ∧ roundNorm F = r}

def cost (K : Sphere → ℝ) (b : ℝ) (L : ℕ) : ℝ := sInf (costs K b L)

variable {L : ℕ}

theorem roundNorm_nonneg (F : Sphere → ℝ) : 0 ≤ roundNorm F := Real.sqrt_nonneg _

theorem roundNorm_sq (F : Sphere → ℝ) : roundNorm F ^ 2 = pairing F F :=
  Real.sq_sqrt (pairing_nonneg _)

theorem roundNorm_sub (hF : Smooth F) (hK : Smooth K) :
    roundNorm (F-K) ≤ roundNorm F + roundNorm K := by
  have hh := pairing_cauchy hK hF
  rw [← roundNorm_sq K, ← roundNorm_sq F, ← mul_pow] at hh
  have hp := (neg_le_abs (pairing K F)).trans
    (abs_le_of_sq_le_sq hh (mul_nonneg (roundNorm_nonneg _) (roundNorm_nonneg _)))
  apply (sq_le_sq₀ (roundNorm_nonneg _) (add_nonneg (roundNorm_nonneg _) (roundNorm_nonneg _))).mp
  rw [roundNorm_sq, pairing_difference hF hK, ← roundNorm_sq F, ← roundNorm_sq K]
  nlinarith

theorem Match.dual_control (hm : Match K b L F v) (hK : Smooth K) :
    dualSq (coefficient F - coefficient K) ≤ (roundNorm F + roundNorm K)^2 / tailWeight L := by
  have hF := hm.1.realizes.smooth_target
  have hl := bessel_l2 (show Smooth (F-K) from hF.sub hK)
  rw [coefficient_sub hF hK, ← roundNorm_sq] at hl
  have hd := hl.dual_tail L (fun i hi => by rw [Pi.sub_apply, hm.2.2 i hi, sub_self])
  exact (hd.summable.tsum_le_of_sum_le hd).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (roundNorm_nonneg _) (roundNorm_sub hF hK) 2)
      (tailWeight_pos L).le)

theorem costs_bddBelow (K : Sphere → ℝ) (b : ℝ) (L : ℕ) : BddBelow (costs K b L) :=
  ⟨0,fun _ ⟨_,_,_,he⟩ => he ▸ roundNorm_nonneg _⟩

theorem cost_le_of_match (hm : Match K b L F v) : cost K b L ≤ roundNorm F :=
  csInf_le (costs_bddBelow _ _ _) ⟨F,v,hm,rfl⟩

theorem match_self (hK : Smooth K) (hb : 0 < b) (h : b ≤ beta K) (L : ℕ) :
    ∃ v, Match K b L K v := by
  obtain ⟨v,hv,he⟩ := beta_attained hK (hb.trans_le h)
  exact ⟨v,hv,fun s => (h.trans he.ge).trans (hv.1.minimum_le s),fun _ _ => rfl⟩

theorem cost_sandwich (hK : Smooth K) (hb : 0 < b) (h : b ≤ beta K) (L : ℕ) :
    Real.sqrt (∑ i ∈ modes L, coefficient K i ^ 2) ≤ cost K b L ∧
      cost K b L ≤ roundNorm K := by
  obtain ⟨v,hm⟩ := match_self hK hb h L
  refine ⟨le_csInf ⟨_,K,v,hm,rfl⟩ ?_, cost_le_of_match hm⟩
  rintro _ ⟨F,w,hw,rfl⟩
  refine Real.sqrt_le_sqrt (le_trans ?_ (bessel_l2 hw.1.realizes.smooth_target (modes L)))
  exact Finset.sum_le_sum (fun i hi => by rw [hw.2.2 i hi])

/-- The realizable case in Theorem 1.2. -/
theorem cost_tendsto (hK : Smooth K) (hb : 0 < b) (h : b ≤ beta K) :
    Tendsto (cost K b) atTop (𝓝 (roundNorm K)) := by
  have he : Tendsto (fun L => ∑ i ∈ modes L, coefficient K i ^ 2) atTop (𝓝 (pairing K K)) := by
    rw [parseval hK]
    exact (bessel_l2 hK).summable.hasSum.comp modes_exhaust
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le he.sqrt tendsto_const_nhds
    (fun L => (cost_sandwich hK hb h L).1) (fun L => (cost_sandwich hK hb h L).2)

/-- The quantitative lower bound at every feasible level, §6.1. -/
theorem lower (hK : Smooth K) (h : beta K < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L r, r ∈ costs K b L →
      δ * Real.sqrt (tailWeight L) - roundNorm K ≤ r := by
  obtain ⟨δ,hδ,hd⟩ := dual_gap hK h
  refine ⟨δ,hδ,?_⟩
  rintro L _ ⟨F,v,hv,rfl⟩
  have hh := (hd F v hv.1 hv.2.1).trans (hv.dual_control hK)
  rw [le_div_iff₀ (tailWeight_pos L)] at hh
  rw [sub_le_iff_le_add]
  apply (sq_le_sq₀ (by positivity) (add_nonneg (roundNorm_nonneg F) (roundNorm_nonneg K))).mp
  rw [mul_pow, Real.sq_sqrt (tailWeight_pos L).le]
  exact hh

theorem eventual_linear_lower (hK : Smooth K) (h : beta K < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop, (costs K b L).Nonempty → c * L ≤ cost K b L := by
  obtain ⟨δ,hδ,hd⟩ := lower hK h
  refine ⟨δ/2,half_pos hδ,?_⟩
  have ht : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * roundNorm K / δ))] with L hL hn
  have hh := (div_le_iff₀ hδ).mp hL
  have hl : (L:ℝ) ≤ Real.sqrt (tailWeight L) := by
    apply (Real.le_sqrt (by positivity) (tailWeight_pos _).le).mpr
    unfold tailWeight
    nlinarith
  refine le_csInf hn (fun r hr => le_trans ?_ (hd L r hr))
  nlinarith

end Interpolation
end ProofAtlas.Nirenberg
