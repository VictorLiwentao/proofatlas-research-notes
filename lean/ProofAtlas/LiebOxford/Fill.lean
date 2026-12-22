module

public import ProofAtlas.LiebOxford.Fixed
public import ProofAtlas.LiebOxford.Realization
public import Mathlib.Data.Finset.Sort

/-!
# Padding general configurations

Sample an independent cloud of K points, overwrite its first entries with
the active positions in increasing label order, and permute uniformly. This
works for correlated inputs with random counts.
-/

@[expose] public noncomputable section

namespace ProofAtlas.LiebOxford.Transfer

open Finset MeasureTheory
open scoped ENNReal

variable {n K : ℕ}

def put (s : Finset (Fin n)) (hs : s.card ≤ K) : s ↪o Fin K :=
  (s.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb hs)

def source (s : Finset (Fin n)) (i : Fin K) : Option (Fin n) :=
  if h : s.card ≤ K then Function.extend (put s h) (fun a => some a.val) (fun _ => none) i
  else none

private theorem sum_source (s : Finset (Fin n)) (hs : s.card ≤ K)
    (f : Fin K → Option (Fin n) → ℝ≥0∞) (hf : ∀ u, f u none = 0) :
    ∑ u, f u (source s u) = ∑ a : s, f (put s hs a) (some a.1) := by
  let e := put s hs
  have hnot (u) (_ : u ∈ univ) (hu : u ∉ univ.image e) : f u (source s u) = 0 := by
    have h : ¬∃ a, e a = u := by simpa using hu
    rw [source, dite_eq_left hs, Function.extend_apply' _ _ _ h, hf]
  rw [← sum_subset (subset_univ (univ.image e)) hnot, sum_image e.injective.injOn]
  refine sum_congr rfl fun a _ => ?_
  rw [source, dite_eq_left hs, e.injective.extend_apply]

def restore (c : Config Point n) (y : Configuration K) : Configuration K :=
  fun i => (source c.1 i).elim (y i) c.2

theorem measurable_restore :
    Measurable (fun p : Config Point n × Configuration K => restore p.1 p.2) := by
  let f := fun q : Finset (Fin n) × (Configuration n × Configuration K) =>
    restore (q.1, q.2.1) q.2.2
  have h : Measurable f := by
    apply measurable_from_prod_countable_right
    intro s
    apply measurable_pi_iff.mpr
    intro i
    simp only [f, restore]
    cases source s i with
    | none => exact (measurable_pi_apply i).comp measurable_snd
    | some j => exact (measurable_pi_apply j).comp measurable_fst
  exact h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

def missing (K : ℕ) (c : Config Point n) : ℝ≥0∞ :=
  ∑ i : Fin K, if source c.1 i = none then 1 else 0

theorem measurable_missing (K : ℕ) : Measurable (missing (n := n) K) :=
  (measurable_of_finite (fun s : Finset (Fin n) =>
    ∑ i : Fin K, if source s i = none then (1 : ℝ≥0∞) else 0)).comp measurable_fst

theorem missing_le (K : ℕ) (c : Config Point n) : missing K c ≤ K := by
  calc
    _ ≤ ∑ _ : Fin K, (1:ℝ≥0∞) := sum_le_sum fun _ _ => by split <;> simp
    _ = _ := by simp

variable (z : Point) {T : ℝ}

def samples (K : ℕ) (z : Point) (T : ℝ) :=
  Measure.pi (fun _ : Fin K => cloudLaw z T)

theorem samples_prob (K : ℕ) (hT : 0 < T) : IsProbabilityMeasure (samples K z T) := by
  have h (_i : Fin K) := cloud_prob z hT
  unfold samples
  infer_instance

private theorem eval_cloud (hT : 0 < T) (i : Fin K) (f : Point → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f (y i) ∂samples K z T) = ∫⁻ x, f x ∂cloudLaw z T := by
  have h := cloud_prob z hT
  exact (measurePreserving_eval (fun _ : Fin K => cloudLaw z T) i).lintegral_comp hf

theorem restore_test (hT : 0 < T) (c : Config Point n) (hc : c.1.card ≤ K)
    (f : Point → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ∑ i, f (restore c y i) ∂samples K z T) =
      test f c + missing K c * (∫⁻ x, f x ∂cloudLaw z T) := by
  have hp := samples_prob z K hT
  have hme (i : Fin K) (_ : i ∈ univ) :
      Measurable (fun y : Configuration K => f (restore c y i)) :=
    hf.comp ((measurable_pi_apply i).comp (measurable_restore.comp measurable_prodMk_left))
  let a : Option (Fin n) → ℝ≥0∞ := fun v => v.elim 0 (f ∘ c.2)
  have he (i : Fin K) :
      (∫⁻ y, f (restore c y i) ∂samples K z T) =
      a (source c.1 i) + (if source c.1 i = none then 1 else 0) * (∫⁻ x, f x ∂cloudLaw z T) := by
    unfold restore
    cases source c.1 i with
    | none => simpa [a] using eval_cloud z hT i f hf
    | some j => simp [a]
  rw [lintegral_finsetSum univ hme]
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, sum_source c.1 hc (fun _ v => a v) (fun _ => rfl)]
  exact congrArg (· + _) (c.1.sum_attach fun i => f (c.2 i))

def activeKernel (c : Config Point n) (i j : Option (Fin n)) : ℝ≥0∞ :=
  i.elim 0 fun a => j.elim 0 fun b => coulomb (c.2 a) (c.2 b)

theorem activeKernel_sum (c : Config Point n) (hc : c.1.card ≤ K) :
    (∑ i : Fin K, ∑ j : Fin K, if i < j then activeKernel c (source c.1 i) (source c.1 j)
      else 0) = pairEnergyAt c := by
  rw [sum_source c.1 hc (fun i a =>
    ∑ j : Fin K, if i < j then activeKernel c a (source c.1 j) else 0)
      (by simp [activeKernel]), pairEnergyAt, ← c.1.sum_attach]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_source c.1 hc (fun j b =>
    if put c.1 hc a < j then activeKernel c (some a.val) b else 0)
    (by simp [activeKernel]), ← c.1.sum_attach]
  exact sum_congr rfl fun b _ => by simp [activeKernel, coulomb]

private theorem pair_restore_aux (hT : 0 < T) (c : Config Point n) {i j : Fin K}
    (hij : i ≠ j) (a b : Option (Fin n)) :
    (∫⁻ y, coulomb (a.elim (y i) c.2) (b.elim (y j) c.2) ∂samples K z T) ≤
      activeKernel c a b + ENNReal.ofReal (2 / T) := by
  have hp := samples_prob z K hT
  have hq := cloud_prob z hT
  have hm (x : Point) : Measurable (coulomb x) := (measurable_const.edist measurable_id).inv
  have hx (x : Point) : (∫⁻ y, coulomb x y ∂cloudLaw z T) ≤ ENNReal.ofReal (2/T) := by
    have h := cloud_interaction z hT (Measure.dirac x)
    simpa [mutualEnergy] using h
  cases a with
  | none =>
    cases b with
    | none =>
      have h (_ : Fin K) := hq
      simpa only [samples, Option.elim, activeKernel, zero_add] using
        (product_pair (fun _ : Fin K => cloudLaw z T) hij).trans_le
          (cloud_interaction z hT (cloudLaw z T))
    | some k =>
      simp only [activeKernel, Option.elim, zero_add]
      simp_rw [show ∀ y, coulomb y (c.2 k) = coulomb (c.2 k) y from
        fun y => congrArg (·⁻¹) (edist_comm y (c.2 k))]
      exact (eval_cloud z hT i _ (hm _)).trans_le (hx _)
  | some k =>
    cases b with
    | none =>
      simp only [activeKernel, Option.elim, zero_add]
      exact (eval_cloud z hT j _ (hm _)).trans_le (hx _)
    | some l => simp [activeKernel]

theorem restore_pairCost (hT : 0 < T) (c : Config Point n) (hc : c.1.card ≤ K) :
    (∫⁻ y, pairCost (restore c y) ∂samples K z T) ≤
      pairEnergyAt c + ENNReal.ofReal (2 * (K : ℝ)^2 / T) := by
  let d := fun i j : Fin K => fun y : Configuration K =>
    if i < j then coulomb (restore c y i) (restore c y j) else 0
  have hm : Measurable (restore (K := K) c) := measurable_restore.comp measurable_prodMk_left
  have hd (i j) : Measurable (d i j) := by
    by_cases h : i < j
    · simp only [d, h, ite_true]
      exact (((measurable_pi_apply i).comp hm).edist ((measurable_pi_apply j).comp hm)).inv
    simp [d, h]
  have hpair (i j : Fin K) :
      (∫⁻ y, d i j y ∂samples K z T) ≤
        (if i < j then activeKernel c (source c.1 i) (source c.1 j) else 0) +
          ENNReal.ofReal (2/T) := by
    by_cases h : i < j
    · simpa only [d, h, ite_true, restore] using
        pair_restore_aux z hT c h.ne (source c.1 i) (source c.1 j)
    simp [d, h]
  unfold pairCost
  rw [lintegral_finsetSum _ (f := fun i y => ∑ j, d i j y)
    (fun i _ => Finset.measurable_fun_sum _ fun j _ => hd i j)]
  simp_rw [lintegral_finsetSum _ (f := d _) (fun j _ => hd _ j)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j).trans_eq ?_
  simp only [sum_add_distrib, activeKernel_sum c hc, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [show 2 * (K : ℝ)^2 / T = (K : ℝ) * (K * (2/T)) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

end ProofAtlas.LiebOxford.Transfer
