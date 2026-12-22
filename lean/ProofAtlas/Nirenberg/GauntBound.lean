module

public import ProofAtlas.Nirenberg.TablePairings

/-! # Uniform bounds for the actual Gaunt product constants -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Series

open Surface Harmonic Harmonic.Sobolev Product Filter

variable {n : ℕ}

theorem pairing_bound_le {I J : Type*} [Fintype I] [Fintype J] (B : Product.Pairing I J)
    (u v : I → ℝ) (w : J → ℝ) {C : ℝ}
    (h : ∀ x y, size u x ≤ 1 → size v y ≤ 1 → size w (B.apply x y) ≤ C) :
    B.bound u v w ≤ C := by
  apply csSup_le
  · exact ⟨_, (0,0), ⟨by simp [size],by simp [size]⟩,rfl⟩
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact h x y hx hy

theorem normSq_const_le (k n : ℕ) (a : ℝ) : normSq k n (fun _ => a) ≤ a^2 := by
  have h : (fun _ : Sphere => a) ∈ space 0 := by
    rw [show (fun _ : Sphere => a) = a • (1 : Sphere → ℝ) by ext; simp]
    exact (space _).smul_mem _ (one_mem _)
  apply (normSq_cut h k n).trans
  simp [normSq,modes,Finset.sum_sigma,coefficient_const,weight,eigen]

theorem midWeak_eq (n : ℕ) :
    (table gaunt 0 n).midWeak = fun i => weight (incl i) ^ 1 := by
  ext i
  rw [pow_one]
  rfl

theorem v_bound (hn : 0 < n) (k : ℕ) (v : Option (Coherent.Mode n) → ℝ)
    (hv : ∀ y, size v y = Data.a n y ^ 2 + normSq k n (decode y))
    {C : ℝ} (hC : 0 ≤ C) (hm : MulLe 2 k k C) :
    ((table gaunt 0 n).vProduct n).bound (Coherent.strongWeight n) v
      (fun i => weight (incl i) ^ k) ≤ 2 + 2*C := by
  apply pairing_bound_le
  intro x y hx hy
  rw [strong_in x hn] at hx
  rw [hv] at hy
  have ha : Data.a n x ^ 2 ≤ 1 := (le_add_of_nonneg_right (normSq_nonneg _ _ _)).trans hx
  have hb : Data.a n y ^ 2 ≤ 1 := (le_add_of_nonneg_right (normSq_nonneg _ _ _)).trans hy
  have hf : normSq 2 n (decode x) ≤ 1 := (le_add_of_nonneg_left (sq_nonneg _)).trans hx
  have hg : normSq k n (decode y) ≤ 1 := (le_add_of_nonneg_left (sq_nonneg _)).trans hy
  rw [funext (fun i => vPair_real x y i hn), mid_coeff]
  have h₁ : normSq k (2*n) (fun _ => Data.a n x * Data.a n y) ≤ 1 := by
    apply (normSq_const_le _ _ _).trans
    rw [mul_pow]
    simpa only [one_mul] using mul_le_mul ha hb (sq_nonneg _) zero_le_one
  have h₂ : normSq k (2*n) (decode x * decode y) ≤ C := by
    rw [two_mul]
    apply (hm (decode_mem _) (decode_mem _)).trans
    calc
      _ ≤ C * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hf hC) hg
        (normSq_nonneg _ _ _) (by positivity)
      _ = C := by ring
  apply (normSq_add (smooth_const _) (smooth_mem (mul_mem (decode_mem _) (decode_mem _))) _ _).trans
  linarith

theorem r_bound (n : ℕ) :
    (table gaunt 0 n).rProduct.bound (table gaunt 0 n).midStrong
      (table gaunt 0 n).midWeak (table gaunt 0 n).dual ≤ 53248 := by
  apply pairing_bound_le
  intro x y hx hy
  rw [funext (rPair_real x y), dual_coeff]
  change size (fun i => weight (incl i) ^ 2) x ≤ 1 at hx
  rw [mid_size] at hx
  rw [midWeak_eq,mid_size] at hy
  conv_lhs => arg 1; rw [show 4*n = 2*n+2*n by omega]
  apply (polar_bound (synth_mem _ _) (synth_mem _ _)).trans
  calc
    _ ≤ 53248 * (1:ℝ) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hy
      (normSq_nonneg _ _ _) (by norm_num)
    _ = _ := by norm_num


theorem products_gaunt_le (hn : 0 < n) :
    products gaunt n ≤ 53248 * (2 + 2*43264) * (2 + 2*3328) := by
  let d := table gaunt 0 n
  let u := Coherent.strongWeight n
  let v := Coherent.weakWeight n
  have h₁ : (d.vProduct n).bound u u d.midStrong ≤ 2+2*43264 :=
    v_bound hn 2 u (fun y => strong_in y hn) (by norm_num) strong_strong
  have h₂ : (d.vProduct n).bound u v d.midWeak ≤ 2+2*3328 := by
    unfold d
    rw [midWeak_eq]
    exact v_bound hn 1 v (fun y => weak_in y hn) (by norm_num) strong_weak
  have hu : ∀ i, 0 < u i := Data.strong_pos hn
  have hv : ∀ i, 0 < v i := Data.weak_pos hn
  have hp := (d.vProduct n).bound_nonneg u u d.midStrong hu hu
  have hq := (d.vProduct n).bound_nonneg u v d.midWeak hu hv
  exact mul_le_mul (mul_le_mul (r_bound n) h₁ hp (by norm_num)) h₂ hq (by norm_num)

theorem products_gaunt : ∃ P : ℝ, ∀ᶠ n in atTop, products gaunt n ≤ P := by
  refine ⟨53248 * (2 + 2*43264) * (2 + 2*3328), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact products_gaunt_le hn

end ProofAtlas.Nirenberg.Spectral.Series
