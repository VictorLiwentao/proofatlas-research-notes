module

public import ProofAtlas.Nirenberg.Compactness
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Duality and energy convergence for the coefficient model of §2

Pairing a strongly vanishing H⁻¹ sequence with a uniformly H¹ bounded,
possibly moving, sequence tends to zero. For the strong H¹ upgrade we use
the parallelogram identity and lower semicontinuity of the squared norm.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic
open Filter Topology

def h1Sq (f : Coeff) : ℝ := ∑' i, weight i * f i ^ 2
def dualSq (f : Coeff) : ℝ := ∑' i, f i ^ 2 / weight i
def pair (f g : Coeff) : ℝ := ∑' i, f i * g i

variable {f g : Coeff} {B C : ℝ}

theorem DualBound.nonneg (h : DualBound f B) : 0 ≤ B := by simpa using h ∅

theorem DualBound.sharp (h : DualBound f B) : DualBound f (dualSq f) :=
  fun s => h.summable.sum_le_tsum s fun i _ => div_nonneg (sq_nonneg _) (weight_pos i).le

theorem H1Bound.sharp (h : H1Bound f C) : H1Bound f (h1Sq f) :=
  fun s => h.summable.sum_le_tsum s fun i _ => mul_nonneg (weight_pos i).le (sq_nonneg _)

theorem dual_sum (hf : DualBound f B) (hg : H1Bound g C) (s : Finset Mode) :
    ∑ i ∈ s, |f i * g i| ≤ Real.sqrt (B * C) := by
  let x := fun i => |f i| / Real.sqrt (weight i)
  let y := fun i => Real.sqrt (weight i) * |g i|
  have hx (i : Mode) : x i ^ 2 = f i ^ 2 / weight i := by
    rw [show x i = _ from rfl, div_pow, sq_abs, Real.sq_sqrt (weight_pos _).le]
  have hy (i : Mode) : y i ^ 2 = weight i * g i ^ 2 := by
    simp only [y, mul_pow, sq_abs, Real.sq_sqrt (weight_pos _).le]
  have hxy (i : Mode) : x i * y i = |f i * g i| := by
    have hw := Real.sqrt_pos.mpr (weight_pos i)
    simp only [x, y, abs_mul]
    field_simp
  have hs := Finset.sum_mul_sq_le_sq_mul_sq s x y
  simp only [hx, hy, hxy] at hs
  apply (Real.le_sqrt (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg hf.nonneg hg.nonneg)).mpr
  exact hs.trans (mul_le_mul (hf s) (hg s)
    (Finset.sum_nonneg fun i _ => mul_nonneg (weight_pos i).le (sq_nonneg _)) hf.nonneg)

theorem pair_summable (hf : DualBound f B) (hg : H1Bound g C) :
    Summable (fun i => f i * g i) :=
  summable_abs_iff.mp (summable_of_sum_le (fun _ => abs_nonneg _) (dual_sum hf hg))

theorem abs_pair_le (hf : DualBound f B) (hg : H1Bound g C) :
    |pair f g| ≤ Real.sqrt (B * C) := by
  have ht : Tendsto (fun s : Finset Mode => ∑ i ∈ s, f i * g i) atTop (𝓝 (pair f g)) :=
    (pair_summable hf hg).hasSum
  exact le_of_tendsto ht.abs (Eventually.of_forall fun s =>
    (Finset.abs_sum_le_sum_abs _ _).trans (dual_sum hf hg s))

variable {u v : ℕ → Coeff}

/-- H⁻¹ convergence controls the pairing even when the tests vary with n. -/
theorem pair_tendsto_zero (hu : ∀ n, ∃ b, DualBound (u n) b)
    (ht : Tendsto (fun n => dualSq (u n)) atTop (𝓝 0))
    (hv : ∀ n, H1Bound (v n) C) :
    Tendsto (fun n => pair (u n) (v n)) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => Real.sqrt (dualSq (u n) * C)) ?_ (fun _ => abs_nonneg _) ?_
  · simpa only [zero_mul, Real.sqrt_zero] using (ht.mul_const C).sqrt
  · intro n
    obtain ⟨b,hb⟩ := hu n
    exact abs_pair_le hb.sharp (hv n)

theorem H1Bound.parallelogram (hf : H1Bound f C) (hg : H1Bound g C) :
    HasSum (fun i => weight i * (f i + g i) ^ 2)
      (2 * h1Sq f + 2 * h1Sq g - h1Sq (f - g)) := by
  have hs := ((hf.summable.hasSum.mul_left 2).add
    (hg.summable.hasSum.mul_left 2)).sub (hf.sub hg).summable.hasSum
  apply hs.congr_fun
  intro i
  simp only [Pi.sub_apply]
  ring

/-- The energy identity in Proposition 2.2 is used to prove the final hypothesis.
The conclusion needs neither a pointwise majorant nor convergence of every tail
before passing to the subsequence. -/
theorem strong_of_energy (hu : ∀ n, H1Bound (u n) C) (ht : Tendsto u atTop (𝓝 f))
    (he : Tendsto (fun n => h1Sq (u n)) atTop (𝓝 (h1Sq f))) :
    Tendsto (fun n => h1Sq (u n - f)) atTop (𝓝 0) := by
  have hf := H1Bound.limit hu ht
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le ((hu n).sub hf).sharp.nonneg
  intro ε hε
  have hfin : Tendsto (fun s : Finset Mode => ∑ i ∈ s, weight i * (f i + f i) ^ 2)
      atTop (𝓝 (4 * h1Sq f)) := by
    apply HasSum.congr_fun (hf.summable.hasSum.mul_left 4)
    intro i
    ring
  obtain ⟨s,hs⟩ := ((tendsto_order.mp hfin).1 (4 * h1Sq f - ε/4) (by linarith)).exists
  have hlow : Tendsto (fun n => ∑ i ∈ s, weight i * (u n i + f i) ^ 2)
      atTop (𝓝 (∑ i ∈ s, weight i * (f i + f i) ^ 2)) :=
    tendsto_finsetSum s fun i _ =>
      (((tendsto_pi_nhds.mp ht i).add_const (f i)).pow 2).const_mul (weight i)
  filter_upwards [(tendsto_order.mp hlow).1 _ hs,
    (tendsto_order.mp he).2 (h1Sq f + ε / 4) (by linarith)] with n hn hn'
  have hp := (hu n).parallelogram hf
  have hb := hp.summable.sum_le_tsum s
    (fun i _ => mul_nonneg (weight_pos i).le (sq_nonneg _))
  rw [hp.tsum_eq] at hb
  linarith

def proj (L : ℕ) (f : Coeff) : Coeff := fun i => if i ∈ modes L then f i else 0

theorem modes_exhaust : Tendsto modes atTop atTop := by
  refine tendsto_atTop_finset_of_monotone ?_ (fun i => ⟨i.1, mem_modes.mpr le_rfl⟩)
  exact fun _ _ h _ hi => mem_modes.mpr ((mem_modes.mp hi).trans h)

theorem DualBound.remainder (hf : DualBound f B) (L : ℕ) :
    DualBound (f - proj L f) (dualSq f - ∑ i ∈ modes L, f i ^ 2 / weight i) := by
  intro s
  let t := s ∪ modes L
  have ht : modes L ⊆ t := Finset.subset_union_right
  calc
    _ ≤ ∑ i ∈ t, (f - proj L f) i ^ 2 / weight i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun i _ _ => div_nonneg (sq_nonneg _) (weight_pos i).le)
    _ = ∑ i ∈ t \ modes L, f i ^ 2 / weight i := by
      rw [← Finset.sum_sdiff ht]
      have hz : ∑ i ∈ modes L, (f - proj L f) i ^ 2 / weight i = 0 :=
        Finset.sum_eq_zero fun i hi => by simp only [Pi.sub_apply, proj, ite_eq_left hi,
          sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      rw [hz, add_zero]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [Pi.sub_apply, proj, ite_eq_right (Finset.mem_sdiff.mp hi).2, sub_zero]
    _ ≤ _ := by
      rw [Finset.sum_sdiff_eq_sub ht]
      exact sub_le_sub (hf.sharp t) le_rfl

theorem DualBound.proj_tendsto (hf : DualBound f B) :
    Tendsto (fun L => dualSq (f - proj L f)) atTop (𝓝 0) := by
  have hs : Tendsto (fun s : Finset Mode => ∑ i ∈ s, f i ^ 2 / weight i)
      atTop (𝓝 (dualSq f)) := hf.summable.hasSum
  have ht := (hs.comp modes_exhaust).const_sub (dualSq f)
  rw [sub_self] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · exact fun L => (hf.remainder L).sharp.nonneg
  · exact fun L => (hf.remainder L).summable.tsum_le_of_sum_le (hf.remainder L)

theorem pair_sub_left (hf : DualBound f B) {g : Coeff} {D : ℝ} (hg : DualBound g D)
    {v : Coeff} (hv : H1Bound v C) : pair (f - g) v = pair f v - pair g v := by
  unfold pair
  rw [← (pair_summable hf hv).tsum_sub (pair_summable hg hv)]
  simp only [Pi.sub_apply, sub_mul]

theorem pair_sub_right (hf : DualBound f B) (hg : H1Bound g C)
    {v : Coeff} (hv : H1Bound v C) : pair f (g - v) = pair f g - pair f v := by
  unfold pair
  rw [← (pair_summable hf hg).tsum_sub (pair_summable hf hv)]
  simp only [Pi.sub_apply, mul_sub]

theorem DualBound.proj (hf : DualBound f B) (L : ℕ) : DualBound (proj L f) B := by
  intro s
  refine le_trans (Finset.sum_le_sum ?_) (hf s)
  intro i _
  by_cases h : i ∈ modes L
  · simp only [Nirenberg.Harmonic.proj, ite_eq_left h, le_refl]
  · simp only [Nirenberg.Harmonic.proj, ite_eq_right h, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div]
    exact div_nonneg (sq_nonneg _) (weight_pos _).le

theorem pair_proj (L : ℕ) (f g : Coeff) :
    pair (proj L f) g = ∑ i ∈ modes L, f i * g i := by
  unfold pair
  rw [tsum_eq_sum (s := modes L)]
  · exact Finset.sum_congr rfl fun i hi => by simp only [proj, ite_eq_left hi]
  · exact fun i hi => by simp only [proj, ite_eq_right hi, zero_mul]

/-- Bounded H¹ energy and coordinate convergence imply weak H¹ convergence,
tested against every H⁻¹ coefficient vector. -/
theorem weak_of_coord (hu : ∀ n, H1Bound (u n) C) (ht : Tendsto u atTop (𝓝 g))
    (hf : DualBound f B) :
    Tendsto (fun n => pair f (u n)) atTop (𝓝 (pair f g)) := by
  have hg := H1Bound.limit hu ht
  have hd (n : ℕ) := (hu n).sub hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh : Tendsto (fun L => Real.sqrt (dualSq (f - proj L f) * (4*C))) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using (hf.proj_tendsto.mul_const (4*C)).sqrt
  obtain ⟨L,hL⟩ := ((tendsto_order.mp hh).2 (ε/2) (by positivity)).exists
  have hp : Tendsto (fun n => pair (proj L f) (u n)) atTop (𝓝 (pair (proj L f) g)) := by
    simp only [pair_proj]
    exact tendsto_finsetSum (modes L) fun i _ => (tendsto_pi_nhds.mp ht i).const_mul _
  filter_upwards [Metric.tendsto_nhds.mp hp (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq, ← pair_sub_right hf (hu n) hg]
  rw [Real.dist_eq, ← pair_sub_right (hf.proj L) (hu n) hg] at hn
  have hb := (abs_pair_le (hf.remainder L).sharp (hd n)).trans_lt hL
  rw [pair_sub_left hf (hf.proj L) (hd n)] at hb
  rw [abs_lt] at hn hb ⊢
  constructor <;> linarith

theorem DualBound.add (hf : DualBound f B) (hg : DualBound g C) :
    DualBound (f + g) (2 * B + 2 * C) := by
  intro s
  calc
    _ ≤ ∑ i ∈ s, (2 * (f i ^ 2 / weight i) + 2 * (g i ^ 2 / weight i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.add_apply, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (f i - g i)]) (weight_pos i).le
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [hf s, hg s]

theorem DualBound.neg (hf : DualBound f B) : DualBound (-f) B := by
  intro s
  simpa only [Pi.neg_apply, neg_sq] using hf s

/-- The moving pairings in the mean, weak equation and energy tests of §2. -/
theorem pair_tendsto (hf : DualBound f B) (hu : ∀ n, ∃ b, DualBound (u n - f) b)
    (ht : Tendsto (fun n => dualSq (u n - f)) atTop (𝓝 0))
    (hv : ∀ n, H1Bound (v n) C) (hv' : Tendsto v atTop (𝓝 g)) :
    Tendsto (fun n => pair (u n) (v n)) atTop (𝓝 (pair f g)) := by
  have h := (pair_tendsto_zero (u := fun n => u n - f) hu ht hv).add (weak_of_coord hv hv' hf)
  rw [zero_add] at h
  refine h.congr (fun n => ?_)
  obtain ⟨b,hb⟩ := hu n
  have h' := hb.add hf
  rw [sub_add_cancel] at h'
  rw [pair_sub_left h' hf (hv n), sub_add_cancel]

/-- Strong H⁻¹ convergence of the full coefficients once the residual
against the expanding projection tends to zero, as in Proposition 3.2. -/
theorem full_residual_subseq (hf : DualBound f B) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hu : ∀ n, ∃ b, DualBound (u n - proj (4*φ n) f) b)
    (ht : Tendsto (fun n => dualSq (u n - proj (4*φ n) f)) atTop (𝓝 0)) :
    Tendsto (fun n => dualSq (u n - f)) atTop (𝓝 0) := by
  have h4 : Tendsto (fun n : ℕ => 4*φ n) atTop atTop :=
    tendsto_atTop_mono (fun n => show φ n ≤ 4*φ n by omega) hφ
  have h := (ht.const_mul 2).add ((hf.proj_tendsto.comp h4).const_mul 2)
  simp only [mul_zero, add_zero, Function.comp_apply] at h
  have hb (n : ℕ) : DualBound (u n - f) (2 * dualSq (u n - proj (4*φ n) f) +
      2 * dualSq (f - proj (4*φ n) f)) := by
    obtain ⟨b,hb⟩ := hu n
    have h' := hb.sharp.add (hf.remainder (4*φ n)).sharp.neg
    rwa [← sub_eq_add_neg, sub_sub_sub_cancel_right] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (hb n).sharp.nonneg) (fun n => (hb n).summable.tsum_le_of_sum_le (hb n))

theorem full_residual (hf : DualBound f B)
    (hu : ∀ n, ∃ b, DualBound (u n - proj (4*n) f) b)
    (ht : Tendsto (fun n => dualSq (u n - proj (4*n) f)) atTop (𝓝 0)) :
    Tendsto (fun n => dualSq (u n - f)) atTop (𝓝 0) :=
  full_residual_subseq hf (φ := id) tendsto_id hu ht

end ProofAtlas.Nirenberg.Harmonic
