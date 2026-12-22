module

public import ProofAtlas.Nirenberg.LowerLimit
public import ProofAtlas.Nirenberg.Coercivity

/-! # Extracting approximate coefficient profiles from the spectral scores -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Series

open Harmonic Filter Topology

variable {n : ℕ} {G : Triple} {K : Coeff} {B : ℝ}

def unpack (n : ℕ) (z : Option (Coherent.Mode n) → ℝ) (i : Mode) : ℝ :=
  if h : i.1 ≤ n then
    (n * weight i)⁻¹ * z (some ⟨⟨i.1, Nat.lt_succ_of_le h⟩,i.2⟩)
  else 0

theorem unpack_proj (z : Option (Coherent.Mode n) → ℝ) : proj n (unpack n z) = unpack n z := by
  funext i
  by_cases h : i.1 ≤ n <;> simp [proj, unpack, h]

theorem unpack_translation (z : Option (Coherent.Mode n) → ℝ) (hn : 0 < n) :
    translation (Data.a n z) (unpack n z) n = z := by
  funext i
  cases i with
  | none => simp only [translation, Data.a, smul_eq_mul]; field_simp
  | some i =>
    have hi := mem_modes.mp (incl_mem i)
    rw [translation, unpack, dite_eq_left hi]
    have := weight_pos (incl i)
    change n * weight (incl i) * ((n * weight (incl i))⁻¹ * z (some i)) = _
    field_simp

theorem R_zero (hG : Supported G) (a : ℝ) (f : Coeff)
    {i : Mode} (hi : i ∉ modes (4*n)) : R G a f n i = 0 := by
  rw [mem_modes] at hi
  unfold R
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  rw [mem_modes] at hp hq
  rw [hG i p q (by omega), mul_zero, zero_mul]

theorem finite_dual {f : Coeff} {s : Finset Mode} (hz : ∀ i ∉ s, f i = 0) :
    DualBound f (dualSq f) := by
  intro t
  unfold dualSq
  rw [tsum_eq_sum (s := s) (fun i hi => by simp [hz i hi])]
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := t) (s₂ := s))
    (f := fun i => f i ^ 2 / weight i) (fun i hi h =>
      by simp [hz i (by intro his; exact h (Finset.mem_inter.mpr ⟨hi,his⟩))])]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun i _ _ => div_nonneg (sq_nonneg _) (weight_pos i).le)

theorem R_dual (hG : Supported G) (a : ℝ) (f : Coeff) (n : ℕ) :
    DualBound (R G a f n) (dualSq (R G a f n)) :=
  finite_dual (s := modes (4*n)) fun _ hi => R_zero hG a f hi

theorem residual_zero (hG : Supported G) (a : ℝ) (f : Coeff)
    {i : Mode} (hi : i ∉ modes (4*n)) :
    (R G a f n - proj (4*n) K) i = 0 := by
  simp [R_zero hG a f hi, proj, hi]

theorem residual_identity (hG : Supported G) (K : Coeff) (a : ℝ) (f : Coeff) (hn : 0 < n) :
    dualSq (R G a f n - proj (4*n) K) =
      (table G K n).centerError (translation a f n) := by
  rw [table_error _ _ _ _ hn, dualSq]
  rw [tsum_eq_sum (s := modes (4*n)) (fun i hi => by
    simp only [residual_zero hG a f hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div])]
  exact Finset.sum_congr rfl fun i hi => by simp [proj, hi]

theorem score_identity (hG : Supported G) (K : Coeff)
    (z : Option (Coherent.Mode n) → ℝ) (hn : 0 < n) :
    (table G K n).score n z = (Data.a n z)^2 -
      n * dualSq (R G (Data.a n z) (unpack n z) n - proj (4*n) K) := by
  rw [residual_identity hG K _ _ hn, unpack_translation _ hn]
  unfold Data.score Data.centerError Product.size Data.dual
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, div_eq_mul_inv, mul_comm]

/-- Selection at a positive level. The selected profile has finite support and
its actual squared residual occurs in the bound. -/
theorem select (hG : Supported G) (hn : 0 < n) (h : 0 < score G K n) :
    ∃ a f, proj n f = f ∧
      score G K n ≤ a^2 - n * dualSq (R G a f n - proj (4*n) K) := by
  obtain ⟨k,hk⟩ := (table G K n).exists_node_ge_rho n
  let z := Data.node n k
  refine ⟨Data.a n z, unpack n z, unpack_proj z, ?_⟩
  have h' : 0 < (table G K n).rho n := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  rw [score, max_eq_right_of_lt h', ← score_identity hG K z hn]
  exact hk

theorem select_control (hG : Supported G) (hK : DualBound K B) (hn : 0 < n)
    (h : 0 < score G K n) :
    ∃ a f, proj n f = f ∧ score G K n ≤ a^2 ∧
      ((a^2)^4 ≤ 3 * dualSq (R G a f n) →
       a^2 < 7 + 6*B ∧ dualSq (R G a f n - proj (4*n) K) < (7+6*B) / n) := by
  obtain ⟨a,f,hp,hs⟩ := select hG hn h
  have hr := finite_dual (f := R G a f n - proj (4*n) K) (s := modes (4*n))
    fun i hi => residual_zero hG a f hi
  refine ⟨a, f, hp, hs.trans (sub_le_self _ (mul_nonneg (by positivity) hr.nonneg)), ?_⟩
  exact fun ht => score_control hK (R_dual hG a f n) hn ht (sub_pos.mp (h.trans_le hs))


/-- The subsequence in the upper estimate. The missing geometric estimate is
isolated precisely on the selected points, where the input floor is positive. -/
theorem select_subseq (hG : Supported G) (hK : DualBound K B) {b : ℝ} (hb : 0 ≤ b)
    (h : ∃ᶠ n in atTop, b < score G K n) :
    ∃ (φ : ℕ → ℕ) (a : ℕ → ℝ) (f : ℕ → Coeff), StrictMono φ ∧
      (∀ i, proj (φ i) (f i) = f i ∧ b < score G K (φ i) ∧ score G K (φ i) ≤ (a i)^2) ∧
      ((∀ i, ((a i)^2)^4 ≤ 3 * dualSq (R G (a i) (f i) (φ i))) →
        Tendsto (fun i => dualSq (R G (a i) (f i) (φ i) - K)) atTop (𝓝 0)) := by
  have h' := h.and_eventually (eventually_ge_atTop 1)
  obtain ⟨φ,hφ,hscore⟩ := extraction_of_frequently_atTop h'
  choose a f hf ha hc using fun i =>
    select_control hG hK (hscore i).2 (hb.trans_lt (hscore i).1)
  refine ⟨φ,a,f,hφ,fun i => ⟨hf i,(hscore i).1,ha i⟩,fun ht => ?_⟩
  let F := fun i => R G (a i) (f i) (φ i)
  have hres (i : ℕ) : DualBound (F i - proj (4*φ i) K) (dualSq (F i - proj (4*φ i) K)) :=
    finite_dual (s := modes (4*φ i)) fun j hj => residual_zero hG (a i) (f i) hj
  refine full_residual_subseq (u := F) hK hφ.tendsto_atTop (fun i => ⟨_,hres i⟩) ?_
  have hzero : Tendsto (fun i => (7 + 6*B)/(φ i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun i => (hres i).nonneg) (fun i => (hc i (ht i)).2.le)

end ProofAtlas.Nirenberg.Spectral.Series
