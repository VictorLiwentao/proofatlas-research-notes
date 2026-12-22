module

public import ProofAtlas.Nirenberg.Lower
public import Mathlib.Tactic.FunProp

/-! # Separating product constants from the spectral residual

Use finite bilinear forms and weighted Euclidean balls. The constants in this
file can be taken at each level without any analytic assumptions.
-/

@[expose] public noncomputable section

open Set

namespace ProofAtlas.Nirenberg.Spectral

namespace Product

variable {I J : Type*} [Fintype I] [Fintype J]

def size (w x : I → ℝ) : ℝ := ∑ i, w i * x i^2

theorem size_nonneg {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (x : I → ℝ) :
    0 ≤ size w x := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem size_add_le {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : I → ℝ) :
    size w (x+y) ≤ 2 * (size w x + size w y) := by
  unfold size
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply, ← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x i - y i)]) (hw i)

theorem size_nonzero {w : I → ℝ} (hw : ∀ i, 0 < w i) {x : I → ℝ} (hx : x ≠ 0) :
    0 < size w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    ⟨j, Finset.mem_univ j, mul_pos (hw j) (sq_pos_of_ne_zero hj)⟩

theorem size_scale (w x : I → ℝ) (c : ℝ) : size w (c • x) = c^2 * size w x := by
  simp only [size, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_size (w : I → ℝ) : Continuous (size w) := by
  exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).pow 2)

theorem compact_ellipsoid {w : I → ℝ} (hw : ∀ i, 0 < w i) :
    IsCompact {x | size w x ≤ 1} := by
  have box := isCompact_pi_infinite (s := fun i =>
    Set.Icc (-Real.sqrt (1 / w i)) (Real.sqrt (1 / w i))) (fun _ => isCompact_Icc)
  refine box.of_isClosed_subset (isClosed_le (continuous_size _) continuous_const) ?_
  intro x hx i
  have hs : w i * x i^2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => w j * x j^2)
      (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (Finset.mem_univ i)).trans hx
  have h : |x i| ≤ Real.sqrt (1 / w i) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ (hw i)).mpr (by rwa [mul_comm]))
  exact abs_le.mp h

structure Pairing (I J : Type*) where
  apply : (I → ℝ) → (I → ℝ) → J → ℝ
  continuous : Continuous (fun z : (I → ℝ) × (I → ℝ) => apply z.1 z.2)
  scale : ∀ c d : ℝ, ∀ x y, apply (c • x) (d • y) = (c*d) • apply x y

namespace Pairing

variable (B : Pairing I J) (u v : I → ℝ) (w : J → ℝ)

/-- Squared operator norm of a pairing in three weighted Euclidean norms. -/
def bound : ℝ :=
  sSup ((fun z : (I → ℝ) × (I → ℝ) => size w (B.apply z.1 z.2)) ''
    ({x | size u x ≤ 1} ×ˢ {y | size v y ≤ 1}))

theorem on_balls (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    {x y : I → ℝ} (hx : size u x ≤ 1) (hy : size v y ≤ 1) :
    size w (B.apply x y) ≤ B.bound u v w := by
  have h := ((compact_ellipsoid hu).prod (compact_ellipsoid hv)).image
    ((continuous_size w).comp B.continuous)
  exact le_csSup h.bddAbove ⟨(x,y), ⟨hx,hy⟩, rfl⟩

theorem bound_nonneg (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 ≤ B.bound u v w := by
  have z : B.apply 0 0 = 0 := by simpa using B.scale 0 0 0 0
  simpa [z, size] using B.on_balls u v w hu hv
    (x := 0) (y := 0) (by simp [size]) (by simp [size])

theorem estimate (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (x y : I → ℝ) :
    size w (B.apply x y) ≤ B.bound u v w * size u x * size v y := by
  by_cases hx : x = 0
  · subst x
    have z : B.apply 0 y = 0 := by simpa using B.scale 0 1 0 y
    simp [z, size]
  by_cases hy : y = 0
  · subst y
    have z : B.apply x 0 = 0 := by simpa using B.scale 1 0 x 0
    simp [z, size]
  have hx' := size_nonzero hu hx
  have hy' := size_nonzero hv hy
  have hxu : size u ((Real.sqrt (size u x))⁻¹ • x) ≤ 1 := by
    rw [size_scale, inv_pow, Real.sq_sqrt hx'.le, inv_mul_cancel₀ hx'.ne']
  have hyv : size v ((Real.sqrt (size v y))⁻¹ • y) ≤ 1 := by
    rw [size_scale, inv_pow, Real.sq_sqrt hy'.le, inv_mul_cancel₀ hy'.ne']
  have h := B.on_balls u v w hu hv hxu hyv
  rw [B.scale, size_scale, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hx'.le,
    Real.sq_sqrt hy'.le, ← mul_inv, inv_mul_le_iff₀ (mul_pos hx' hy')] at h
  exact h.trans_eq (by ring)

end Pairing
end Product


open Product

namespace Data

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L] [DecidableEq J]
    (d : Data I J L) (n : ℕ)

def vPair (x y : Option I → ℝ) (i : J) : ℝ :=
  (if i = d.zeroMode then a n x * a n y else 0) +
    ∑ p, ∑ q, d.triple₂ i p q *
      ((d.c n x p * d.c n y q + d.c n x q * d.c n y p)/2)

def rPair (x y : J → ℝ) (i : L) : ℝ :=
  ∑ p, ∑ q, ((1 + d.eig₄ i / 2 - d.eig₂ p - d.eig₂ q) * d.triple₄ i p q) *
    ((x p * y q + x q * y p)/2)

def vProduct : Pairing (Option I) J where
  apply := d.vPair n
  continuous := by
    apply continuous_pi
    intro i
    unfold vPair a c
    split_ifs <;> fun_prop
  scale := by
    intro b e x y
    funext i
    simp only [vPair, a, c, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · split <;> ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def rProduct : Pairing J L where
  apply := d.rPair
  continuous := by unfold rPair; fun_prop
  scale := by
    intro b e x y
    funext i
    simp only [rPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype J] [Fintype L] in
theorem v_diagonal (x : Option I → ℝ) :
    (d.vProduct n).apply x x = d.V n x := by
  funext i
  simp only [vProduct, vPair, V, smul_eq_mul, pow_two]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype J] [Fintype L] in
theorem v_difference (x y : Option I → ℝ) :
    (d.vProduct n).apply (x+y) (x-y) = d.V n x - d.V n y := by
  funext i
  simp only [vProduct, vPair, V, a, c, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  · split <;> ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype L] in
theorem r_difference (x y : Option I → ℝ) :
    d.rProduct.apply (d.V n x + d.V n y) (d.V n x - d.V n y) = d.R n x - d.R n y := by
  funext i
  simp only [rProduct, rPair, R, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring


/-- Product of three squared operator norms. The first two govern multiplication
of profiles at different regularities. The third governs the polarized curvature. -/
def productBound (u v : Option I → ℝ) (b c : J → ℝ) (w : L → ℝ) : ℝ :=
  d.rProduct.bound b c w * (d.vProduct n).bound u u b * (d.vProduct n).bound u v c

theorem productBound_nonneg {u v : Option I → ℝ} {b c : J → ℝ} (w : L → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    0 ≤ d.productBound n u v b c w :=
  mul_nonneg (mul_nonneg (d.rProduct.bound_nonneg b c w hb hc)
    ((d.vProduct n).bound_nonneg u u b hu hu)) ((d.vProduct n).bound_nonneg u v c hu hv)

/-- Polarization at the two multiplication stages. All constants refer to finite
arrays and are defined by the weighted Euclidean balls above. -/
theorem curvature_product {u v : Option I → ℝ} {b c : J → ℝ} (w : L → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (x y : Option I → ℝ) :
    size w (d.R n x - d.R n y) ≤
      4 * d.productBound n u v b c w * (size u x + size u y)^3 * size v (x-y) := by
  let A := d.vProduct n
  let B := d.rProduct
  let S := size u x + size u y
  have hx := size_nonneg (fun i => (hu i).le) x
  have hy := size_nonneg (fun i => (hu i).le) y
  have h1 := size_nonneg (fun i => (hv i).le) (x-y)
  have hA := A.bound_nonneg u u b hu hu
  have hA' := A.bound_nonneg u v c hu hv
  have hB := B.bound_nonneg b c w hb hc
  have hdiag (z : Option I → ℝ) :
      size b (d.V n z) ≤ A.bound u u b * size u z * size u z := by
    rw [← d.v_diagonal n z]
    exact A.estimate u u b hu hu z z
  have hp : size b (d.V n x + d.V n y) ≤ 2 * A.bound u u b * S^2 := by
    apply (size_add_le (fun i => (hb i).le) _ _).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (hdiag x) (hdiag y)) (by norm_num : (0:ℝ) ≤ 2)).trans
    unfold S
    linarith [mul_nonneg hA (mul_nonneg hx hy)]
  have hm : size c (d.V n x - d.V n y) ≤ A.bound u v c * (2*S) * size v (x-y) := by
    rw [← d.v_difference n x y]
    apply (A.estimate u v c hu hv (x+y) (x-y)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (size_add_le (fun i => (hu i).le) _ _) hA') h1
  rw [← d.r_difference n x y]
  apply (B.estimate b c w hb hc _ _).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hp hB) hm
    (size_nonneg (fun i => (hc i).le) _) (by positivity)).trans
  unfold productBound S A B
  exact le_of_eq (by ring)

end Data


open Coherent

namespace Data

variable {n : ℕ} {J L : Type*} [Fintype J] [Fintype L] [DecidableEq J]
    (d : Data (Mode n) J L) (μ : Option (Mode n) → ℝ)

def dual (i : L) := (1 + d.eig₄ i)⁻¹

def centerError := size d.dual (d.R n μ - d.target)

/-- Strong and weak product weights on intermediate harmonics. -/
def midStrong (j : J) : ℝ := (1 + d.eig₂ j)^2

def midWeak (j : J) : ℝ := 1 + d.eig₂ j

def productConstant : ℝ :=
  d.productBound n (strongWeight n) (weakWeight n) d.midStrong d.midWeak d.dual

theorem strong_pos (hn : 0 < n) (i : Option (Mode n)) : 0 < strongWeight n i := by
  unfold strongWeight
  positivity

theorem weak_pos (hn : 0 < n) (i : Option (Mode n)) : 0 < weakWeight n i := by
  cases i <;> unfold weakWeight <;> positivity

omit [Fintype J] [Fintype L] [DecidableEq J] in
theorem midStrong_pos (h : ∀ j, 0 ≤ d.eig₂ j) (j : J) : 0 < d.midStrong j := by
  have := h j
  unfold midStrong
  positivity

omit [Fintype J] [Fintype L] [DecidableEq J] in
theorem midWeak_pos (h : ∀ j, 0 ≤ d.eig₂ j) (j : J) : 0 < d.midWeak j := by
  have := h j
  unfold midWeak
  positivity

omit [Fintype J] [Fintype L] [DecidableEq J] in
theorem dual_pos (h : ∀ i, 0 ≤ d.eig₄ i) (i : L) : 0 < d.dual i := by
  have := h i
  unfold dual
  positivity

theorem productConstant_nonneg (hn : 0 < n) (h₂ : ∀ j, 0 ≤ d.eig₂ j) :
    0 ≤ d.productConstant :=
  d.productBound_nonneg n d.dual (strong_pos hn) (weak_pos hn)
    (d.midStrong_pos h₂) (d.midWeak_pos h₂)

theorem centerError_nonneg (h₄ : ∀ i, 0 ≤ d.eig₄ i) :
    0 ≤ d.centerError μ := size_nonneg (fun i => (d.dual_pos h₄ i).le) _

theorem strong_sum_le (hn : 0 < n) {C : ℝ} (hμ : size (strongWeight n) μ ≤ C)
    (k : Box (Mode n) n) :
    size (strongWeight n) (node n k) + size (strongWeight n) μ ≤
      3 * (C + energy (strongWeight n) μ k) := by
  have h := size_add_le (fun i => (strong_pos hn i).le) (node n k - μ) μ
  rw [sub_add_cancel] at h
  change _ ≤ 3 * (C + size (strongWeight n) (node n k - μ))
  linarith [size_nonneg (fun i => (strong_pos hn i).le) (node n k - μ)]

theorem translated_product (hn : 0 < n) (h₂ : ∀ j, 0 ≤ d.eig₂ j)
    {C : ℝ} (hC : 1 ≤ C) (hμ : size (strongWeight n) μ ≤ C) (k : Box (Mode n) n) :
    size d.dual (d.R n (node n k) - d.R n μ) ≤
    108 * d.productConstant * profile μ C k := by
  have hp := d.productConstant_nonneg hn h₂
  have hx := size_nonneg (fun i => (strong_pos hn i).le) (node n k)
  have hy := size_nonneg (fun i => (strong_pos hn i).le) μ
  have hz := size_nonneg (fun i => (weak_pos hn i).le) (node n k - μ)
  have hc : 0 < C := by linarith
  have h₁ := d.curvature_product n d.dual (strong_pos hn) (weak_pos hn)
    (d.midStrong_pos h₂) (d.midWeak_pos h₂) (node n k) μ
  apply h₁.trans
  change 4 * d.productConstant * (size (strongWeight n) (node n k) +
    size (strongWeight n) μ)^3 * size (weakWeight n) (node n k - μ) ≤ _
  calc
    _ ≤ 4 * d.productConstant * (3 * (C + energy (strongWeight n) μ k))^3 *
        (C/(n:ℝ)^2 + size (weakWeight n) (node n k - μ)) := by
      have hs := strong_sum_le μ hn hμ k
      have he : 0 ≤ energy (strongWeight n) μ k :=
        size_nonneg (fun i => (strong_pos hn i).le) (node n k - μ)
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    _ = _ := by
      change 4 * d.productConstant * (3 * (C + energy (strongWeight n) μ k))^3 *
        (C/(n:ℝ)^2 + energy (weakWeight n) μ k) = _
      unfold profile
      ring


theorem profile_floor (hn : 0 < n) {C : ℝ} (hC : 1 ≤ C) (k : Box (Mode n) n) :
    1 ≤ (n:ℝ)^2 * profile μ C k := by
  have hs : 0 ≤ energy (strongWeight n) μ k :=
    size_nonneg (fun i => (strong_pos hn i).le) (node n k - μ)
  have hw : 0 ≤ energy (weakWeight n) μ k :=
    size_nonneg (fun i => (weak_pos hn i).le) (node n k - μ)
  have hnn : (0:ℝ) < (n:ℝ)^2 := by positivity
  rw [← div_le_iff₀' hnn]
  unfold profile
  apply le_trans _ (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by linarith : 1 ≤ C + energy (strongWeight n) μ k)))
  exact (div_le_div_of_nonneg_right hC hnn.le).trans (le_add_of_nonneg_right hw)

theorem discrepancy_le (hn : 0 < n) (h₂ : ∀ j, 0 ≤ d.eig₂ j) (h₄ : ∀ i, 0 ≤ d.eig₄ i)
    {C : ℝ} (hC : 1 ≤ C) (hμ : size (strongWeight n) μ ≤ C) (k : Box (Mode n) n) :
    d.discrepancy k ≤
      (216 * d.productConstant + 2 * (n:ℝ)^2 * d.centerError μ) * profile μ C k := by
  have h := size_add_le (fun i => (d.dual_pos h₄ i).le)
    (d.R n (node n k) - d.R n μ) (d.R n μ - d.target)
  rw [sub_add_sub_cancel] at h
  have he : d.discrepancy k = size d.dual (d.R n (node n k) - d.target) := by
    unfold discrepancy size dual
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, div_eq_mul_inv, mul_comm]
  rw [he]
  apply h.trans
  have h₁ := d.translated_product μ hn h₂ hC hμ k
  have h₂' := mul_le_mul_of_nonneg_left (profile_floor μ hn hC k) (d.centerError_nonneg μ h₄)
  unfold centerError at *
  linarith

theorem residualScale_le (hn : 0 < n) (h₂ : ∀ j, 0 ≤ d.eig₂ j) (h₄ : ∀ i, 0 ≤ d.eig₄ i)
    {C : ℝ} (hC : 1 ≤ C) (hμ : size (strongWeight n) μ ≤ C) :
    d.residualScale μ C ≤ 216 * d.productConstant + 2 * (n:ℝ)^2 * d.centerError μ := by
  apply max_le
  · have := d.productConstant_nonneg hn h₂
    have := d.centerError_nonneg μ h₄
    positivity
  · refine Finset.sup'_le _ _ fun k _ => ?_
    exact (div_le_iff₀ (profile_pos μ hn hC k)).mpr (d.discrepancy_le μ hn h₂ h₄ hC hμ k)

/-- The only array-dependent quantities in this lower bound are operator norms
of the two polarized multiplication rules and the squared center error. -/
theorem lower_via_products (hn : 4096 ≤ n) (h₂ : ∀ j, 0 ≤ d.eig₂ j)
    (h₄ : ∀ i, 0 ≤ d.eig₄ i) {C : ℝ} (hC : 1 ≤ C) (hnC : 2*C ≤ n)
    (hμ : size (strongWeight n) μ ≤ C) :
    (1 - 1/(n:ℝ)) * (a n μ)^2 -
      253 * (1 + (216 * d.productConstant + 2 * (n:ℝ)^2 * d.centerError μ)) *
        (C+5)^3 * (C + 2 * harmonic n) / n ≤ d.rho n := by
  have hn' : 0 < n := by omega
  have hn2 : (0:ℝ) < (n:ℝ)^2 := by positivity
  have hm : ∑ i, (μ i)^2 ≤ (n:ℝ)^3/2 := by
    have h := hμ
    simp only [size, strongWeight, ← Finset.mul_sum, one_div, inv_mul_le_iff₀ hn2] at h
    apply h.trans
    linarith [mul_le_mul_of_nonneg_left hnC hn2.le]
  apply le_trans _ (d.translated_lower μ hn hm hC)
  have hc : 0 < C := by linarith
  have hr := d.residualScale_le μ hn' h₂ h₄ hC hμ
  have hh : 0 ≤ harmonic n := by
    unfold harmonic
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => by positivity)
  gcongr

end Data
end ProofAtlas.Nirenberg.Spectral
