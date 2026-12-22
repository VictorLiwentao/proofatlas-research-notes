module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Compactness of spherical harmonic coefficients

The eigenspace at degree ℓ has 2ℓ+1 slots, all with weight 1+ℓ(ℓ+1).
The coefficient bounds use arbitrary finite sums. This prevents a divergent
series, whose `tsum` would be zero, from satisfying a Sobolev bound.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic
open Set Filter Topology

abbrev Mode := Σ l : ℕ, Fin (2*l+1)
abbrev Coeff := Mode → ℝ

def modes (L : ℕ) : Finset Mode :=
  (Finset.range (L + 1)).sigma (fun _ => Finset.univ)

@[simp] theorem mem_modes {i : Mode} {L : ℕ} : i ∈ modes L ↔ i.1 ≤ L := by
  simp [modes]

def eigen (i : Mode) : ℝ := (i.1 : ℝ) * (i.1 + 1)
def weight (i : Mode) : ℝ := 1 + eigen i

theorem weight_ge_one (i : Mode) : 1 ≤ weight i := by
  simp only [weight, eigen]
  exact le_add_of_nonneg_right (by positivity)

theorem weight_pos (i : Mode) : 0 < weight i :=
  zero_lt_one.trans_le (weight_ge_one i)

/-- Bound on the squared H¹ norm. -/
def H1Bound (f : Coeff) (C : ℝ) : Prop :=
  ∀ s : Finset Mode, ∑ i ∈ s, weight i * f i ^ 2 ≤ C

/-- Bound on the squared L² norm. -/
def L2Bound (f : Coeff) (C : ℝ) : Prop :=
  ∀ s : Finset Mode, ∑ i ∈ s, f i ^ 2 ≤ C

/-- Bound on the squared H⁻¹ norm. -/
def DualBound (f : Coeff) (C : ℝ) : Prop :=
  ∀ s : Finset Mode, ∑ i ∈ s, f i ^ 2 / weight i ≤ C

variable {f g : Coeff} {C : ℝ}

theorem H1Bound.nonneg (h : H1Bound f C) : 0 ≤ C := by simpa using h ∅

theorem H1Bound.l2 (h : H1Bound f C) : L2Bound f C := by
  intro s
  refine le_trans (Finset.sum_le_sum ?_) (h s)
  intro i _
  exact le_mul_of_one_le_left (sq_nonneg _) (weight_ge_one _)

theorem H1Bound.summable (h : H1Bound f C) :
    Summable (fun i => weight i * f i ^ 2) :=
  summable_of_sum_le (fun i => mul_nonneg (weight_pos i).le (sq_nonneg _)) h

theorem L2Bound.summable (h : L2Bound f C) : Summable (fun i => f i ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) h

theorem DualBound.summable (h : DualBound f C) : Summable (fun i => f i ^ 2 / weight i) :=
  summable_of_sum_le (fun i => div_nonneg (sq_nonneg _) (weight_pos i).le) h

theorem H1Bound.sub (hf : H1Bound f C) (hg : H1Bound g C) :
    H1Bound (f - g) (4 * C) := by
  intro s
  calc
    _ ≤ ∑ i ∈ s, (2 * (weight i * f i ^ 2) + 2 * (weight i * g i ^ 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      nlinarith [mul_nonneg (weight_pos i).le (sq_nonneg (f i + g i))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [hf s, hg s]

def tailWeight (L : ℕ) : ℝ := 1 + ((L : ℝ) + 1) * (L + 2)

theorem tailWeight_pos (L : ℕ) : 0 < tailWeight L := by
  unfold tailWeight
  positivity

theorem tailWeight_le {i : Mode} {L : ℕ} (h : i ∉ modes L) : tailWeight L ≤ weight i := by
  have h' : L + 1 ≤ i.1 := by simpa [Nat.succ_le_iff] using h
  have h'' : (L : ℝ) + 1 ≤ i.1 := by exact_mod_cast h'
  unfold tailWeight weight eigen
  nlinarith

theorem H1Bound.tail (h : H1Bound f C) (L : ℕ) (s : Finset Mode)
    (hs : ∀ i ∈ s, i ∉ modes L) :
    ∑ i ∈ s, f i ^ 2 ≤ C / tailWeight L := by
  rw [le_div_iff₀ (tailWeight_pos _), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (h s)
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (tailWeight_le (hs i hi)) (sq_nonneg _)

/-- The first nonzero eigenvalue is two. -/
theorem poincare (f : Coeff) (s : Finset Mode) :
    2 * ∑ i ∈ s with 0 < i.1, f i ^ 2 ≤ ∑ i ∈ s, eigen i * f i ^ 2 := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ s) (fun i _ _ => by unfold eigen; positivity))
  intro i hi
  have h : (1 : ℝ) ≤ i.1 := by
    have hn : 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
    exact_mod_cast hn
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold eigen
  nlinarith

/-- The high-frequency dual bound used for exact interpolation in §6. -/
theorem L2Bound.dual_tail (h : L2Bound f C) (L : ℕ) (hz : ∀ i ∈ modes L, f i = 0) :
    DualBound f (C / tailWeight L) := by
  intro s
  rw [le_div_iff₀ (tailWeight_pos _), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (h s)
  intro i _
  by_cases hi : i ∈ modes L
  · simp [hz i hi]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (weight_pos i)]
    exact mul_le_mul_of_nonneg_left (tailWeight_le hi) (sq_nonneg _)

variable {u : ℕ → Coeff}

theorem H1Bound.limit (hu : ∀ n, H1Bound (u n) C)
    (ht : Tendsto u atTop (𝓝 f)) : H1Bound f C := by
  intro s
  refine le_of_tendsto (x := atTop) (f := fun n => ∑ i ∈ s, weight i * u n i ^ 2) ?_
    (Eventually.of_forall fun n => hu n s)
  exact tendsto_finsetSum s fun i _ => ((tendsto_pi_nhds.mp ht i).pow 2).const_mul _

theorem H1Bound.coord (h : H1Bound f C) (i : Mode) :
    |f i| ≤ Real.sqrt C := by
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h.nonneg]
  simpa using h.l2 {i}

/-- Product compactness gives coordinate convergence with no loss in the H¹ bound. -/
theorem H1Bound.subseq (hu : ∀ n, H1Bound (u n) C) :
    ∃ f : Coeff, ∃ φ : ℕ → ℕ, StrictMono φ ∧ H1Bound f C ∧ Tendsto (u ∘ φ) atTop (𝓝 f) := by
  have hc : IsCompact (univ.pi (fun _ : Mode => Icc (-Real.sqrt C) (Real.sqrt C))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨f,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := u)
    (fun n => mem_univ_pi.mpr fun i => abs_le.mp ((hu n).coord i))
  exact ⟨f,φ,hφ,H1Bound.limit (fun n => hu (φ n)) ht,ht⟩

theorem H1Bound.strong (hu : ∀ n, H1Bound (u n) C)
    (ht : Tendsto u atTop (𝓝 f)) :
    Tendsto (fun n => ∑' i, (u n i - f i) ^ 2) atTop (𝓝 0) := by
  have hg := H1Bound.limit hu ht
  have hd (n : ℕ) := (hu n).sub hg
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (tsum_nonneg fun _ => sq_nonneg _)
  intro ε hε
  obtain ⟨L, hL⟩ := exists_nat_gt (4 * C / (ε / 2))
  have htail : 4 * C / tailWeight L < ε / 2 := by
    rw [div_lt_iff₀ (tailWeight_pos _)]
    rw [div_lt_iff₀ (by positivity : 0 < ε / 2)] at hL
    have hL' : (L : ℝ) ≤ tailWeight L := by unfold tailWeight; nlinarith
    nlinarith
  have hfin : Tendsto (fun n => ∑ i ∈ modes L, (u n i - f i) ^ 2) atTop (𝓝 0) := by
    have ht' (i : Mode) : Tendsto (fun n => (u n i - f i) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_pi_nhds.mp ht i).sub_const (f i)).pow 2
    simpa using tendsto_finsetSum (modes L) (fun i _ => ht' i)
  filter_upwards [(tendsto_order.mp hfin).2 (ε/2) (by positivity)] with n hn
  refine lt_of_le_of_lt
    ((hd n).l2.summable.tsum_le_of_sum_le
      (a₂ := ε/2 + 4*C / tailWeight L) ?_) (by linarith)
  intro s
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i ∈ modes L)]
  apply add_le_add
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => sq_nonneg _)) hn.le
    exact fun i hi => (Finset.mem_filter.mp hi).2
  · exact (hd n).tail L _ (fun i hi => (Finset.mem_filter.mp hi).2)

/-- Rellich compactness for the coefficient model of spherical H¹. -/
theorem rellich (hu : ∀ n, H1Bound (u n) C) :
    ∃ f : Coeff, ∃ φ : ℕ → ℕ, StrictMono φ ∧ H1Bound f C ∧
      Tendsto (u ∘ φ) atTop (𝓝 f) ∧
      Tendsto (fun n => ∑' i, (u (φ n) i - f i) ^ 2) atTop (𝓝 0) := by
  obtain ⟨f,φ,hφ,hf,ht⟩ := H1Bound.subseq hu
  exact ⟨f,φ,hφ,hf,ht,H1Bound.strong (fun n => hu (φ n)) ht⟩

end ProofAtlas.Nirenberg.Harmonic
