module

public import ProofAtlas.Nirenberg.Polar
public import ProofAtlas.Nirenberg.Approximation

/-! # Higher Sobolev orders and uniform multiplication constants -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Sobolev

open Surface Filter Topology

variable {f g : Sphere → ℝ} {n m k a b : ℕ} {C D : ℝ}

/-- A bound on every finite partial sum. No convergence of the synthesis
is included in this condition on coefficients. -/
def OrderBound (k : ℕ) (f : Sphere → ℝ) (C : ℝ) : Prop :=
  ∀ s : Finset Mode, ∑ i ∈ s, weight i ^ k * coefficient f i ^ 2 ≤ C

theorem OrderBound.nonneg (h : OrderBound k f C) : 0 ≤ C := by simpa using h ∅

theorem OrderBound.lower (h : OrderBound k f C) (ha : a ≤ k) : OrderBound a f C := by
  intro s
  refine le_trans (Finset.sum_le_sum ?_) (h s)
  exact fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (weight_ge_one _) ha) (sq_nonneg _)

theorem OrderBound.trunc (h : OrderBound k f C) (n : ℕ) :
    normSq k n (truncation f n) ≤ C := by
  rw [normSq,truncation,coefficient_synth]
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => by
    simp only [proj,ite_eq_left hi])) (h (modes n))

theorem OrderBound.of_mem (hf : f ∈ space n) (h : normSq k n f ≤ C) : OrderBound k f C := by
  intro s
  have e : ∑ i ∈ modes n ∪ s, weight i ^ k * coefficient f i ^ 2 = normSq k n f := by
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro i _ hi
    rw [coefficient_zero hf (lt_of_not_ge (mt mem_modes.mpr hi)),sq,zero_mul,mul_zero]
  rw [← e] at h
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    fun _ _ _ => mul_nonneg (pow_nonneg (weight_pos _).le _) (sq_nonneg _)).trans h

theorem OrderBound.limit {u : ℕ → Sphere → ℝ}
    (hu : ∀ n, OrderBound k (u n) C)
    (ht : ∀ i, Tendsto (fun n => coefficient (u n) i) atTop (𝓝 (coefficient f i))) :
    OrderBound k f C := by
  intro s
  apply le_of_tendsto (tendsto_finsetSum s (fun i _ => ((ht i).pow 2).const_mul (weight i^k)))
  exact Eventually.of_forall fun n => hu n s

theorem smooth_orders (hf : Smooth f) (k : ℕ) : ∃ C, OrderBound k f C := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    by_cases hk : k ≤ 2
    · have h : OrderBound 2 f _ := h2_bound hf
      exact ⟨_,h.lower hk⟩
    obtain ⟨D,hD⟩ := ih (k-2) (by omega)
      (show Smooth (f - lapSphere f) from hf.sub (smooth_lapSphere hf))
    refine ⟨D, fun s => le_trans (le_of_eq ?_) (hD s)⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coefficient_sub hf (smooth_lapSphere hf), lapSphere_coeff hf, Pi.sub_apply,
      lapCoeffs, show k = k-2+2 by omega]
    rw [Nat.add_sub_cancel, pow_add, weight]
    ring

theorem MulLe.raise_left (h : MulLe a b k C) (hc : 0 ≤ C) : MulLe (a+1) b k C := by
  intro n m f g hf hg
  exact (h hf hg).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (normSq_le_succ hf _) hc) (normSq_nonneg _ _ _))

theorem MulLe.raise_right (h : MulLe a b k C) (hc : 0 ≤ C) : MulLe a (b+1) k C :=
  MulLe.flip (MulLe.raise_left (MulLe.flip h) hc)

theorem multiplier (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ MulLe (k+2) (k+1) (k+1) M := by
  induction k with
  | zero => exact ⟨3328,by norm_num,strong_weak⟩
  | succ k ih =>
    obtain ⟨M,hM,h⟩ := ih
    exact ⟨13*M,by positivity,MulLe.upgrade (a := k+2) (b := k+1)
      (h.raise_right hM) (h.raise_left hM) hM⟩

theorem algebra (hk : 2 ≤ k) : ∃ M : ℝ, 0 ≤ M ∧ MulLe k k k M := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2,by omega⟩
  obtain ⟨M,hM,h⟩ := multiplier l
  exact ⟨13*M,by positivity,MulLe.upgrade (a := l+1) (b := l+1) h.flip h hM⟩

theorem approx_fixed (hf : Smooth f) : Approximates (fun _ => f) f := by
  obtain ⟨D,hD,hb⟩ := bound_function hf
  refine ⟨fun _ => hf,hf,⟨D^2,sq_nonneg _, fun _ s => ?_⟩,?_⟩
  · exact sq_le_sq.mpr ((hb s).trans (le_abs_self _))
  · simpa only [sub_self, pairing, Surface.average, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero,
      zero_div] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))

theorem smooth_mul_poly (hf : Smooth f) (hF : OrderBound k f C) (hg : g ∈ space n)
    (hG : normSq k n g ≤ D) {M : ℝ} (hM : 0 ≤ M) (hm : MulLe k k k M) :
    OrderBound k (f*g) (M*C*D) := by
  have ha := (truncation_approximates hf).mul (approx_fixed (smooth_mem hg))
  apply OrderBound.limit (u := fun m => truncation f m * g) _ ha.coeff
  intro m
  apply OrderBound.of_mem (mul_mem (synth_mem m _) hg)
  exact (hm (synth_mem m _) hg).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hF.trunc m) hM) hG (normSq_nonneg _ _ _)
    (mul_nonneg hM hF.nonneg))

end ProofAtlas.Nirenberg.Harmonic.Sobolev
