module

public import ProofAtlas.Nirenberg.Products
public import ProofAtlas.Nirenberg.Duality

/-! # Harmonic truncation and the finite tables

The transfer between singly indexed coefficient functions and the three finite
tables is explicit. Only the degree support of the triple products is needed
for padding a truncated input by zero.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic

def H2Bound (f : Coeff) (C : ℝ) : Prop :=
  ∀ s : Finset Mode, ∑ i ∈ s, weight i ^ 2 * f i ^ 2 ≤ C

variable {f : Coeff} {C : ℝ}

theorem H2Bound.nonneg (hf : H2Bound f C) : 0 ≤ C := by simpa using hf ∅

theorem H2Bound.proj (hf : H2Bound f C) (n : ℕ) : H2Bound (proj n f) C := by
  intro s
  apply le_trans _ (hf s)
  refine Finset.sum_le_sum fun i _ => ?_
  unfold Harmonic.proj
  split
  · exact le_rfl
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

theorem H2Bound.tail (hf : H2Bound f C) {n : ℕ} (hn : 0 < n) :
    H1Bound (f - Harmonic.proj n f) (C / (n:ℝ)^2) := by
  intro s
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2), Finset.sum_mul]
  apply le_trans _ (hf s)
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply, Harmonic.proj]
  split
  next h =>
    rw [sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
    positivity
  next h =>
    have h' : (n:ℝ)^2 ≤ weight i := by
      apply le_trans _ (tailWeight_le h)
      unfold tailWeight
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [sub_zero]
    have hi := mul_le_mul_of_nonneg_left h' (mul_nonneg (weight_pos i).le (sq_nonneg (f i)))
    linarith

end ProofAtlas.Nirenberg.Harmonic

namespace ProofAtlas.Nirenberg.Spectral.Series

open Harmonic Product

variable {n m : ℕ}

def incl (i : Coherent.Mode n) : Mode := ⟨i.1.val, i.2⟩

theorem incl_mem (i : Coherent.Mode n) : incl i ∈ modes n := mem_modes.mpr (Nat.le_of_lt_succ i.1.isLt)

theorem incl_injective : Function.Injective (incl (n := n)) := by
  rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ h
  simp only [incl, Sigma.mk.injEq] at h
  obtain ⟨rfl,hab⟩ := h
  cases eq_of_heq hab
  rfl

theorem sum_modes (g : Mode → ℝ) :
    ∑ i : Coherent.Mode n, g (incl i) = ∑ i ∈ modes n, g i := by
  refine Finset.sum_bij (fun i _ => incl i) (fun i _ => incl_mem i)
    (fun _ _ _ _ h => incl_injective h) ?_ (fun _ _ => rfl)
  rintro ⟨j,b⟩ hj
  exact ⟨⟨⟨j,Nat.lt_succ_of_le (mem_modes.mp hj)⟩,b⟩, Finset.mem_univ _, rfl⟩

abbrev Triple := Mode → Mode → Mode → ℝ

def Supported (G : Triple) : Prop := ∀ i p q, p.1 + q.1 < i.1 → G i p q = 0

def table (G : Triple) (K : Coeff) (n : ℕ) :
    Data (Coherent.Mode n) (Coherent.Mode (2*n)) (Coherent.Mode (4*n)) where
  zeroMode := ⟨0,0⟩
  eig₁ := eigen ∘ incl
  eig₂ := eigen ∘ incl
  eig₄ := eigen ∘ incl
  triple₂ i p q := G (incl i) (incl p) (incl q)
  triple₄ i p q := G (incl i) (incl p) (incl q)
  target := K ∘ incl

def translation (a : ℝ) (f : Coeff) (n : ℕ) : Option (Coherent.Mode n) → ℝ
  | none => n * a
  | some i => (n * weight (incl i)) * f (incl i)

theorem translation_a (a : ℝ) (f : Coeff) (hn : 0 < n) :
    Data.a n (translation a f n) = a := by
  simp only [Data.a, translation, smul_eq_mul]
  field_simp

theorem translation_c (G : Triple) (K : Coeff) (a : ℝ) (f : Coeff) (hn : 0 < n)
    (i : Coherent.Mode n) :
    (table G K n).c n (translation a f n) i = f (incl i) := by
  change ((n : ℝ) * weight (incl i))⁻¹ * ((n * weight (incl i)) * f (incl i)) = _
  have := weight_pos (incl i)
  field_simp

theorem translation_strong (a : ℝ) (f : Coeff) (hn : 0 < n) :
    size (Coherent.strongWeight n) (translation a f n) =
      a^2 + ∑ i ∈ modes n, weight i^2 * f i^2 := by
  unfold size
  rw [Fintype.sum_option, ← sum_modes (n := n) (fun i => weight i^2 * f i^2)]
  congr 1
  · simp only [Coherent.strongWeight, translation]
    field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Coherent.strongWeight, translation]
    field_simp

theorem translation_weak_diff (a : ℝ) (f g : Coeff) (hn : 0 < n) :
    size (Coherent.weakWeight n) (translation a f n - translation a g n) =
      ∑ i ∈ modes n, weight i * (f i - g i)^2 := by
  unfold size
  rw [Fintype.sum_option, ← sum_modes (n := n) (fun i => weight i * (f i - g i)^2)]
  have h : (translation a f n - translation a g n) none = 0 := sub_self _
  rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (weight (incl i))⁻¹ / (n:ℝ)^2 *
    (n * weight (incl i) * f (incl i) - n * weight (incl i) * g (incl i))^2 =
    weight (incl i) * (f (incl i) - g (incl i))^2
  rw [← mul_sub]
  have := weight_pos (incl i)
  field_simp


def V (G : Triple) (a : ℝ) (f : Coeff) (n : ℕ) (i : Mode) : ℝ :=
  (if i.1 = 0 then a^2 else 0) +
    ∑ p ∈ modes n, ∑ q ∈ modes n, G i p q * (f p * f q)

def R (G : Triple) (a : ℝ) (f : Coeff) (n : ℕ) (i : Mode) : ℝ :=
  ∑ p ∈ modes (2*n), ∑ q ∈ modes (2*n),
    ((1 + eigen i / 2 - eigen p - eigen q) * G i p q) *
      (V G a f n p * V G a f n q)

theorem zeroMode_iff (G : Triple) (K : Coeff) (i : Coherent.Mode (2*n)) :
    i = (table G K n).zeroMode ↔ (incl i).1 = 0 := by
  constructor
  · rintro rfl
    rfl
  · rcases i with ⟨⟨l,h⟩,k⟩
    change l = 0 → _
    rintro rfl
    have : k = 0 := by
      ext
      change k.val = 0
      have hk : k.val < 1 := k.isLt
      omega
    subst k
    rfl

theorem table_V (G : Triple) (K : Coeff) (a : ℝ) (f : Coeff)
    (hn : 0 < n) (i : Coherent.Mode (2*n)) :
    (table G K n).V n (translation a f n) i = V G a f n (incl i) := by
  let F := fun p q => G (incl i) p q * (f p * f q)
  rw [Data.V, V, translation_a _ _ hn]
  simp only [translation_c G K a f hn, zeroMode_iff G K i]
  congr 1
  change (∑ p : Coherent.Mode n, ∑ q : Coherent.Mode n, F (incl p) (incl q)) = _
  rw [← sum_modes (n := n) (fun p => ∑ q ∈ modes n, F p q)]
  exact Finset.sum_congr rfl fun i _ => sum_modes (F (incl i))

theorem table_R (G : Triple) (K : Coeff) (a : ℝ) (f : Coeff)
    (hn : 0 < n) (i : Coherent.Mode (4*n)) :
    (table G K n).R n (translation a f n) i = R G a f n (incl i) := by
  let F := fun p q => ((1 + eigen (incl i) / 2 - eigen p - eigen q) * G (incl i) p q) *
      (V G a f n p * V G a f n q)
  rw [Data.R, R]
  simp only [table_V G K a f hn]
  change (∑ p : Coherent.Mode (2*n), ∑ q : Coherent.Mode (2*n), F (incl p) (incl q)) = _
  rw [← sum_modes (n := 2*n) (fun p => ∑ q ∈ modes (2*n), F p q)]
  exact Finset.sum_congr rfl fun i _ => sum_modes (F (incl i))

theorem V_zero {G : Triple} (hG : Supported G)
    (a : ℝ) (f : Coeff) {i : Mode} (hi : i ∉ modes (2*n)) : V G a f n i = 0 := by
  rw [mem_modes] at hi
  rw [V, ite_eq_right (by omega), zero_add]
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  rw [mem_modes] at hp hq
  rw [hG i p q (by omega), zero_mul]

theorem modes_subset (hnm : n ≤ m) : modes n ⊆ modes m :=
  fun _ h => mem_modes.mpr ((mem_modes.mp h).trans hnm)

theorem V_padding (G : Triple) (a : ℝ) (f : Coeff) (hnm : n ≤ m) (i : Mode) :
    V G a (proj n f) m i = V G a f n i := by
  unfold V
  congr 1
  rw [← Finset.sum_subset (modes_subset hnm)
    (f := fun p => ∑ q ∈ modes m, G i p q * (proj n f p * proj n f q))
    (fun p _ hp => by simp [proj, hp])]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_subset (modes_subset hnm)
    (f := fun q => G i p q * (proj n f p * proj n f q))
    (fun q _ hq => by simp [proj, hq])]
  exact Finset.sum_congr rfl fun q hq => by simp [proj, hp, hq]

theorem R_padding {G : Triple} (hG : Supported G) (a : ℝ)
    (f : Coeff) (hnm : n ≤ m) (i : Mode) :
    R G a (proj n f) m i = R G a f n i := by
  unfold R
  simp_rw [V_padding G a f hnm]
  let F := fun p q => ((1 + eigen i / 2 - eigen p - eigen q) * G i p q) *
      (V G a f n p * V G a f n q)
  have hs : modes (2*n) ⊆ modes (2*m) := modes_subset (by omega)
  rw [← Finset.sum_subset hs (f := fun p => ∑ q ∈ modes (2*m), F p q)
    (fun p _ hp => by simp [F, V_zero hG a f hp])]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (Finset.sum_subset hs (f := F p) (fun q _ hq => by simp [F, V_zero hG a f hq])).symm


theorem eigen_nonneg (i : Mode) : 0 ≤ eigen i := by unfold eigen; positivity

theorem table_error (G : Triple) (K : Coeff) (a : ℝ) (f : Coeff) (hn : 0 < n) :
    (table G K n).centerError (translation a f n) =
      ∑ i ∈ modes (4*n), (R G a f n i - K i)^2 / weight i := by
  rw [Data.centerError, size, ← sum_modes (n := 4*n)
    (fun i => (R G a f n i - K i)^2 / weight i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, table_R _ _ _ _ hn, div_eq_mul_inv, mul_comm]
  rfl

theorem table_difference (G : Triple) (K : Coeff) (a : ℝ) (f g : Coeff) (hn : 0 < n) :
    size (table G K n).dual
        ((table G K n).R n (translation a f n) - (table G K n).R n (translation a g n)) =
      ∑ i ∈ modes (4*n), (R G a f n i - R G a g n i)^2 / weight i := by
  rw [size, ← sum_modes (n := 4*n) (fun i => (R G a f n i - R G a g n i)^2 / weight i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, table_R _ _ _ _ hn, table_R _ _ _ _ hn, div_eq_mul_inv, mul_comm]
  rfl

theorem truncation_error {G : Triple} (hG : Supported G) (K : Coeff)
    (a : ℝ) {f : Coeff} {C : ℝ} (hf : H2Bound f C)
    (hn : 0 < n) (hnm : n ≤ m) :
    ∑ i ∈ modes (4*m), (R G a f m i - R G a f n i)^2 / weight i ≤
      4 * (table G K m).productConstant * (2*(a^2+C))^3 * (C/(n:ℝ)^2) := by
  have hm := hn.trans_le hnm
  let d := table G K m
  have he : R G a f n = R G a (proj n f) m := funext fun i => (R_padding hG a f hnm i).symm
  rw [he, ← table_difference G K _ _ _ hm]
  have hp := d.curvature_product m d.dual (Data.strong_pos hm) (Data.weak_pos hm)
    (d.midStrong_pos (fun j => eigen_nonneg (incl j)))
    (d.midWeak_pos (fun j => eigen_nonneg (incl j))) (translation a f m) (translation a (proj n f) m)
  have hd := d.productConstant_nonneg hm (fun j => eigen_nonneg (incl j))
  have hF := size_nonneg (fun i => (Data.strong_pos hm i).le) (translation a f m)
  have hP := size_nonneg (fun i => (Data.strong_pos hm i).le) (translation a (proj n f) m)
  have hS := add_nonneg hF hP
  have hS' : size (Coherent.strongWeight m) (translation a f m) +
      size (Coherent.strongWeight m) (translation a (proj n f) m) ≤ 2*(a^2+C) := by
    rw [translation_strong a f hm, translation_strong _ _ hm]
    linarith [hf (modes m), hf.proj n (modes m)]
  have hw := size_nonneg (fun i => (Data.weak_pos hm i).le)
    (translation a f m - translation a (proj n f) m)
  have hw' : size (Coherent.weakWeight m) (translation a f m - translation a (proj n f) m) ≤
      C/(n:ℝ)^2 := by
    rw [translation_weak_diff _ _ _ hm]
    exact hf.tail hn (modes m)
  apply hp.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS hS' 3)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd)) hw' hw
    (mul_nonneg (mul_nonneg (by norm_num) hd) (pow_nonneg (hS.trans hS') _))


/-- The operator norms are determined by the multiplication tables alone. -/
def products (G : Triple) (n : ℕ) : ℝ := (table G 0 n).productConstant

theorem products_eq (G : Triple) (K : Coeff) (n : ℕ) :
    (table G K n).productConstant = products G n := rfl

open Filter Topology

variable {G : Triple} {f K : Coeff} {C P : ℝ}

/-- Cauchy estimate for arbitrary fixed-triangle coefficient arrays. -/
theorem truncation_uniform (hG : Supported G) (a : ℝ) (hf : H2Bound f C)
    (hn : 0 < n) (hnm : n ≤ m) (hp : products G m ≤ P) :
    ∑ i ∈ modes (4*m), (R G a f m i - R G a f n i)^2 / weight i ≤
      4 * P * (2*(a^2+C))^3 * C / (n:ℝ)^2 := by
  apply (truncation_error hG 0 a hf hn hnm).trans
  rw [products_eq, mul_div_assoc]
  have hc := hf.nonneg
  gcongr

theorem curvature_converges (hG : Supported G) (a : ℝ) (hf : H2Bound f C)
    (hp : ∀ᶠ m in atTop, products G m ≤ P) :
    ∃ K : Coeff, Tendsto (R G a f) atTop (𝓝 K) := by
  have hcoord (i : Mode) : CauchySeq (fun m => R G a f m i) := by
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε hε
    let B := 4 * P * (2*(a^2+C))^3 * C
    have ht : Tendsto (fun k : ℕ => B / (k:ℝ)^2 * weight i) atTop (𝓝 0) := by
      have hs : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := B) |>.div_atTop hs).mul_const (weight i)
    obtain ⟨l,hl⟩ := eventually_atTop.1 hp
    obtain ⟨k, hk, hki, hkl, hkk⟩ :=
      ((ht.eventually_lt_const (sq_pos_of_pos hε)).and ((eventually_ge_atTop i.1).and
       ((eventually_ge_atTop l).and (eventually_ge_atTop 1)))).exists
    refine ⟨k, fun m hkm => ?_⟩
    have hi : i ∈ modes (4*m) := mem_modes.mpr (by omega)
    have h₀ := truncation_uniform hG a hf hkk hkm (hl m (by omega))
    have h' : (R G a f m i - R G a f k i)^2 / weight i ≤ B / (k:ℝ)^2 :=
      (Finset.single_le_sum (f := fun j => (R G a f m j - R G a f k j)^2 / weight j)
        (fun j _ => div_nonneg (sq_nonneg _) (weight_pos j).le) hi).trans h₀
    rw [Real.dist_eq, abs_lt]
    exact abs_lt_of_sq_lt_sq' (((div_le_iff₀ (weight_pos i)).mp h').trans_lt hk) hε.le
  choose K hK using fun i => cauchySeq_tendsto_of_complete (hcoord i)
  exact ⟨K, tendsto_pi_nhds.mpr hK⟩

theorem center_rate (hG : Supported G) (a : ℝ) (hf : H2Bound f C)
    (hp : ∀ᶠ m in atTop, products G m ≤ P) (hK : Tendsto (R G a f) atTop (𝓝 K))
    (hn : 0 < n) :
    (table G K n).centerError (translation a f n) ≤
      4 * P * (2*(a^2+C))^3 * C / (n:ℝ)^2 := by
  rw [table_error _ _ _ _ hn]
  have ht : Tendsto (fun m => ∑ i ∈ modes (4*n),
      (R G a f n i - R G a f m i)^2 / weight i) atTop
      (𝓝 (∑ i ∈ modes (4*n), (R G a f n i - K i)^2 / weight i)) :=
    tendsto_finsetSum _ fun i _ =>
      (((tendsto_pi_nhds.mp hK i).const_sub _).pow 2).div_const _
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n, hp] with m hm hpm
  apply le_trans _ (truncation_uniform hG a hf hn hm hpm)
  have he (i : Mode) : (R G a f n i - R G a f m i)^2 = (R G a f m i - R G a f n i)^2 := by ring
  simp_rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (modes_subset (by omega))
    (fun i _ _ => div_nonneg (sq_nonneg _) (weight_pos _).le)

end ProofAtlas.Nirenberg.Spectral.Series
