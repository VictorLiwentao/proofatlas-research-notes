module

public import ProofAtlas.Nirenberg.Reciprocal
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Bounds for the reciprocal floor

Compactness of the two closed coordinate disks gives extrema of every smooth
function. Evaluating the curvature at a minimum of a positive reciprocal factor
bounds its squared minimum by the maximum prescribed curvature. This supplies
a direct bound for the supremum in (1.2) without negative Sobolev estimates.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg
open Set Filter Topology

theorem Smooth.compact_range {u : Sphere → ℝ} (hu : Smooth u) :
    IsCompact (range u) := by
  let B := Metric.closedBall (0 : Plane) 1
  have hc (c : Bool) : IsCompact ((u ∘ chart c) '' B) :=
    (isCompact_closedBall (0 : Plane) 1).image ((smooth_iff_reg _).mp hu c 0).cont
  have h : range u = ((u ∘ chart true) '' B) ∪ ((u ∘ chart false) '' B) := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨c, p, hp, rfl⟩ := chart_covers_ball s
      have hB : p ∈ B := by simpa [B, Metric.mem_closedBall] using hp
      cases c
      · exact Or.inr ⟨p, hB, rfl⟩
      · exact Or.inl ⟨p, hB, rfl⟩
    · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩)
      · exact ⟨chart true p, rfl⟩
      · exact ⟨chart false p, rfl⟩
  rw [h]
  exact (hc true).union (hc false)

theorem range_nonempty (u : Sphere → ℝ) : (range u).Nonempty :=
  ⟨_, chart true (0,0), rfl⟩

def minimum (u : Sphere → ℝ) : ℝ := sInf (range u)

theorem Smooth.minimum_attained {u : Sphere → ℝ} (hu : Smooth u) :
    ∃ s, u s = minimum u := hu.compact_range.sInf_mem (range_nonempty u)

theorem Smooth.minimum_le {u : Sphere → ℝ} (hu : Smooth u) (s : Sphere) :
    minimum u ≤ u s :=
  csInf_le hu.compact_range.bddBelow (mem_range_self s)

theorem Reg.line_diff {f : Plane → ℝ} {n : ℕ} (hf : Reg n f) (a : Bool) (p : Plane) :
    Differentiable ℝ (fun t => f (step a p t)) := by
  intro t
  have h := (hf.diff a (step a p t)).differentiableAt
  simp only [← step_add] at h
  have h' : DifferentiableAt ℝ (fun x => f (step a p (x+t))) 0 := by
    simpa only [add_comm t] using h
  simpa using (differentiableAt_comp_add_const
    (f := fun x => f (step a p x)) (a := 0) (b := t)).mp h'

theorem deriv_step (f : Plane → ℝ) (a : Bool) (p : Plane) (t : ℝ) :
    deriv (fun x => f (step a p x)) t = D a f (step a p t) := by
  simpa only [D, step_add, add_zero] using
    (deriv_comp_const_add (fun x => f (step a p x)) t 0).symm

/-- The second derivative is nonnegative at a minimum. A negative derivative
of the first derivative would contradict the mean value theorem to the right. -/
theorem second_nonneg {f : ℝ → ℝ} {d : ℝ} (hf : Differentiable ℝ f)
    (hmin : ∀ t, f 0 ≤ f t) (h2 : HasDerivAt (deriv f) d 0) : 0 ≤ d := by
  have h0 : deriv f 0 = 0 := (show IsLocalMin f 0 from Eventually.of_forall hmin).deriv_eq_zero
  by_contra! hd
  obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope_zero.mp h2) (-d) (neg_pos.mpr hd)
  have hδ' : 0 < δ / 2 := by positivity
  obtain ⟨t, ⟨ht, ht'⟩, hs⟩ := exists_deriv_eq_slope f hδ'
    hf.continuous.continuousOn hf.differentiableOn
  have htδ : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith
  have hl := hlim (x := t) ht.ne' htδ
  rw [Real.dist_eq, abs_lt, smul_eq_mul, zero_add, h0, sub_zero] at hl
  have hq : 0 ≤ deriv f t := by
    rw [hs, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hmin _)) hδ'.le
  linarith [mul_nonneg (inv_nonneg.mpr ht.le) hq]

theorem Q_at_minimum {v : Sphere → ℝ} (hv : Smooth v) (c : Bool) (p : Plane)
    (hmin : v (chart c p) = minimum v) (hp : 0 ≤ v (chart c p)) :
    minimum v ^ 2 ≤ Q (v ∘ chart c) p := by
  let f := v ∘ chart c
  have hf : Reg 1 f := (smooth_iff_reg v).mp hv c 1
  have hm (a : Bool) (t : ℝ) : f (step a p 0) ≤ f (step a p t) := by
    rw [step_zero]
    exact hmin.le.trans (hv.minimum_le _)
  have h1 (a : Bool) : D a f p = 0 :=
    (show IsLocalMin (fun t => f (step a p t)) 0 from
      Eventually.of_forall (hm a)).deriv_eq_zero
  have h2 (a : Bool) : 0 ≤ D a (D a f) p := by
    refine second_nonneg (hf.line_diff a p) (hm a) ?_
    have e : deriv (fun t => f (step a p t)) = fun t => D a f (step a p t) :=
      funext (deriv_step f a p)
    rw [e]
    exact (hf.deriv (Nat.zero_lt_succ 0) a).diff a p
  have hgrad : gradSq f p = 0 := by simp [gradSq, h1]
  have hlap : 0 ≤ lap f p :=
    mul_nonneg (by positivity) (add_nonneg (h2 true) (h2 false))
  change minimum v ^ 2 ≤ Q f p
  rw [Q, hgrad, sub_zero, ← hmin]
  exact le_add_of_nonneg_right (mul_nonneg hp hlap)

theorem Solves.minimum_pos {K v : Sphere → ℝ} (h : Solves K v) : 0 < minimum v := by
  obtain ⟨s,hs⟩ := h.1.minimum_attained
  exact hs ▸ h.2.1 s

theorem Solves.minimum_bound {K v : Sphere → ℝ} (h : Solves K v) :
    ∃ s, minimum v ^ 2 ≤ K s := by
  obtain ⟨s,hs⟩ := h.1.minimum_attained
  obtain ⟨c,p,rfl⟩ := chart_covers s
  refine ⟨chart c p, ?_⟩
  rw [← h.2.2 c p]
  exact Q_at_minimum h.1 c p hs (h.2.1 _).le

theorem Prescribable.positive_somewhere {K : Sphere → ℝ} (h : Prescribable K) :
    ∃ s, 0 < K s := by
  obtain ⟨v,hv⟩ := (prescribable_iff_solves _).mp h
  obtain ⟨s,hs⟩ := hv.minimum_bound
  exact ⟨s, (pow_pos hv.minimum_pos 2).trans_le hs⟩

/-- The floors in equation (1.2), with zero included. -/
def floors (K : Sphere → ℝ) : Set ℝ :=
  insert 0 {t | ∃ v, Solves K v ∧ minimum v = t}

/-- Equation (1.2). -/
def beta (K : Sphere → ℝ) : ℝ := sSup (floors K)

theorem zero_mem_floors (K : Sphere → ℝ) : 0 ∈ floors K := Or.inl rfl

theorem Smooth.floors_bddAbove {K : Sphere → ℝ} (hK : Smooth K) :
    BddAbove (floors K) := by
  refine ⟨Real.sqrt (sSup (range K)), ?_⟩
  rintro t (rfl | ⟨v, hv, rfl⟩)
  · exact Real.sqrt_nonneg _
  obtain ⟨s,hs⟩ := hv.minimum_bound
  have hb := hs.trans (le_csSup hK.compact_range.bddAbove (mem_range_self s))
  exact (Real.le_sqrt hv.minimum_pos.le ((sq_nonneg _).trans hb)).mpr hb

theorem Smooth.beta_nonneg {K : Sphere → ℝ} (hK : Smooth K) : 0 ≤ beta K :=
  le_csSup hK.floors_bddAbove (zero_mem_floors _)

theorem Solves.minimum_le_beta {K v : Sphere → ℝ} (h : Solves K v) (hK : Smooth K) :
    minimum v ≤ beta K :=
  le_csSup hK.floors_bddAbove (Or.inr ⟨v,h,rfl⟩)

theorem lt_beta_iff {K : Sphere → ℝ} (hK : Smooth K) {t : ℝ} (ht : 0 ≤ t) :
    t < beta K ↔ ∃ v, Solves K v ∧ t < minimum v := by
  rw [beta, lt_csSup_iff hK.floors_bddAbove ⟨_, zero_mem_floors _⟩]
  constructor
  · rintro ⟨b, rfl | ⟨v,hv,rfl⟩, hb⟩
    · exact False.elim ((not_lt.mpr ht) hb)
    · exact ⟨v,hv,hb⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨_, Or.inr ⟨v,hv,rfl⟩, h⟩

theorem prescribable_iff_beta_pos {K : Sphere → ℝ} (hK : Smooth K) :
    Prescribable K ↔ 0 < beta K := by
  rw [prescribable_iff_solves, lt_beta_iff hK le_rfl]
  exact ⟨fun ⟨v,hv⟩ => ⟨v,hv,hv.minimum_pos⟩, fun ⟨v,hv,_⟩ => ⟨v,hv⟩⟩

@[simp] theorem D_const (a : Bool) (b : ℝ) : D a (fun _ => b) = fun _ => 0 :=
  funext fun _ => (hasDerivAt_const _ _).deriv

theorem smooth_const (b : ℝ) : Smooth (fun _ => b) := by
  rw [smooth_iff_reg]
  intro c n
  change Reg n (fun _ => b)
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    refine Reg.of_derivs continuous_const (fun _ _ => (hasDerivAt_const _ _).differentiableAt) ?_
    intro m hm a
    rw [D_const]
    exact ih m hm _

theorem solves_const {k : ℝ} (hk : 0 < k) :
    Solves (fun _ => k) (fun _ => Real.sqrt k) := by
  refine ⟨smooth_const _, fun _ => Real.sqrt_pos.mpr hk, fun c p => ?_⟩
  change Q (fun _ => Real.sqrt k) p = k
  simp [Q, lap, gradSq, Real.sq_sqrt hk.le]

theorem prescribable_const_iff (k : ℝ) : Prescribable (fun _ => k) ↔ 0 < k :=
  ⟨fun h => h.positive_somewhere.choose_spec,
    fun hk => (prescribable_iff_solves _).mpr ⟨_, solves_const hk⟩⟩

theorem beta_const (k : ℝ) : beta (fun _ => k) = Real.sqrt k := by
  apply le_antisymm
  · refine csSup_le ⟨_, zero_mem_floors _⟩ ?_
    rintro t (rfl | ⟨v,hv,rfl⟩)
    · exact Real.sqrt_nonneg _
    obtain ⟨s,hs⟩ := hv.minimum_bound
    exact (Real.le_sqrt hv.minimum_pos.le ((sq_nonneg _).trans hs)).mpr hs
  · rcases lt_or_ge 0 k with hk | hk
    · obtain ⟨s,hs⟩ := (smooth_const (Real.sqrt k)).minimum_attained
      exact hs.le.trans ((solves_const hk).minimum_le_beta (smooth_const k))
    · rw [Real.sqrt_eq_zero_of_nonpos hk]
      exact (smooth_const k).beta_nonneg

end ProofAtlas.Nirenberg
