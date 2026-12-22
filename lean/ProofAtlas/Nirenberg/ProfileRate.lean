module

public import ProofAtlas.Nirenberg.GauntBound
public import ProofAtlas.Nirenberg.ProfileLimit

/-! # Explicit rate for the compressed matrix at a realizing profile

For large n the harmonic number buys enough room to keep the stated
constant after all finite estimates. For the remaining small n the
positive part of the shifted eigenvalue suffices.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral

namespace Coherent

theorem one_le_harmonic (n : ℕ) : 1 ≤ harmonic n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem harmonic_mono : Monotone harmonic := by
  intro n m h
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => by positivity))

theorem harmonic_double (n : ℕ) (hn : 0 < n) : harmonic n + 1/2 ≤ harmonic (2*n) := by
  rw [harmonic, harmonic, two_mul, Finset.sum_range_add, ← add_assoc]
  apply add_le_add le_rfl
  calc
    _ = ∑ _i ∈ Finset.range n, ((n:ℝ)+n)⁻¹ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← two_mul]
      field_simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (show ((n+i : ℕ):ℝ)+1 ≤ (n:ℝ)+n by exact_mod_cast
          (show n+i+1 ≤ n+n by have := Finset.mem_range.mp hi; omega))

theorem harmonic_eight {n : ℕ} (hn : 4096 ≤ n) : 8 ≤ harmonic n := by
  have aux (k : ℕ) : 2 + (k:ℝ)/2 ≤ harmonic (2^k) := by
    induction k with
    | zero => norm_num [harmonic]
    | succ k ih =>
      rw [pow_succ',Nat.cast_succ]
      linarith [harmonic_double (2^k) (by positivity)]
  apply le_trans _ (harmonic_mono hn)
  have h := aux 12
  norm_num at h
  exact h

end Coherent

namespace Data
open Coherent Product

variable {n : ℕ} {J L : Type*} [Fintype J] [Fintype L] [DecidableEq J]
  (d : Data (Mode n) J L) (μ : Option (Mode n) → ℝ) {D P : ℝ}

theorem profile_min (hD : 0 ≤ D) (k : Box (Mode n) n) :
    D^4/(n:ℝ)^2 ≤ profile μ D k := by
  have hs : 0 ≤ energy (strongWeight n) μ k :=
    Finset.sum_nonneg fun i _ => by unfold strongWeight; positivity
  have hw : 0 ≤ energy (weakWeight n) μ k :=
    Finset.sum_nonneg fun i _ => mul_nonneg (weak_nonneg i) (sq_nonneg _)
  rw [pow_succ, mul_div_assoc]
  exact mul_le_mul (pow_le_pow_left₀ hD (le_add_of_nonneg_right hs) _)
    (le_add_of_nonneg_right hw) (by positivity) (by positivity)

theorem scale_rate (hn : 0 < n) (h₂ : ∀ j, 0 ≤ d.eig₂ j) (h₄ : ∀ i, 0 ≤ d.eig₄ i)
    (hD : 1 ≤ D) (hμ : size (strongWeight n) μ ≤ D) (hp : d.productConstant ≤ P)
    (he : d.centerError μ ≤ 32 * P * D^4 / (n:ℝ)^2) :
    d.residualScale μ D ≤ 280 * P := by
  have hP := (d.productConstant_nonneg hn h₂).trans hp
  apply max_le (by positivity)
  refine Finset.sup'_le _ _ fun k _ => (div_le_iff₀ (profile_pos μ hn hD k)).mpr ?_
  have h := size_add_le (fun i => (d.dual_pos h₄ i).le)
    (d.R n (node n k) - d.R n μ) (d.R n μ - d.target)
  rw [sub_add_sub_cancel] at h
  have h₁ : size d.dual (d.R n (node n k) - d.R n μ) ≤ 108 * P * profile μ D k :=
    (d.translated_product μ hn h₂ hD hμ k).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
        (profile_pos μ hn hD k).le)
  have h₂' : size d.dual (d.R n μ - d.target) ≤ 32 * P * profile μ D k := by
    rw [mul_div_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_left (profile_min μ (by linarith) k) (by positivity))
  have e : d.discrepancy k = size d.dual (d.R n (node n k) - d.target) := by
    unfold discrepancy size dual
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, div_eq_mul_inv, mul_comm]
  rw [e]
  linarith

end Data


namespace Series
open Harmonic Product Filter Topology

def gauntP : ℝ := 53248 * (2+2*43264) * (2+2*3328)

theorem gauntP_nonneg : 0 ≤ gauntP := by unfold gauntP; positivity

variable {n : ℕ} {a C : ℝ}

theorem loss_bound {H : ℝ} (hH : 8 ≤ H) (hC : 1 ≤ C) (ha : a^2 ≤ C^2) :
    a^2 + 253 * (1 + 280 * gauntP) * (C^2+5)^3 * (C^2 + 2*H) ≤ 10^21 * C^8 * H := by
  have h₁ : 1 ≤ C^2 := one_le_pow₀ hC
  have hh : 1 ≤ H := by linarith
  have h₂ : a^2 ≤ C^8 * H :=
    (ha.trans (pow_le_pow_right₀ hC (by decide : 2 ≤ 8))).trans
      (le_mul_of_one_le_right (by positivity) hh)
  have h₃ : C^2+5 ≤ 6*C^2 := by linarith
  have h₄ : C^2+2*H ≤ 17/8*C^2*H := by
    have h' := mul_le_mul_of_nonneg_left hH (sq_nonneg C)
    have h'' := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ H by linarith)
    linarith
  have hp := gauntP_nonneg
  have hh' : 0 ≤ H := by linarith
  calc
    _ ≤ C^8*H + 253 * (1 + 280 * gauntP) * (6*C^2)^3 * (17/8*C^2*H) := by
      exact add_le_add h₂ (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity)) h₄ (by positivity) (by positivity))
    _ = (1 + 253 * (1+280*gauntP) * 6^3 * (17/8)) * C^8 * H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold gauntP; norm_num) (by positivity)) hh'

theorem loss_transfer {H L : ℝ} (hn : 0 < n) (hH : 8 ≤ H) (hC : 1 ≤ C) (ha : a^2 ≤ C^2)
    (hl : L ≤ 280 * gauntP) :
    a^2 - 10^21 * C^8 * H / n ≤
      (1-1/(n:ℝ))*a^2 - 253 * (1+L) * (C^2+5)^3 * (C^2 + 2*H) / n := by
  have hh : 0 ≤ H := by linarith
  have e := loss_bound hH hC ha
  have h : a^2 + 253 * (1 + L) * (C^2+5)^3 * (C^2 + 2*H) ≤ 10^21 * C^8 * H := by
    apply le_trans _ e
    gcongr
  have hp : (0:ℝ) < n := by positivity
  field_simp
  linarith


theorem profile_rate {w K : Sphere → ℝ}
    (hw : Smooth w)
    (he : ∀ c p, ProofAtlas.Nirenberg.R a w c p = K (chart c p))
    (hC : 1 ≤ C) (hb : H2Bound (coefficient w) (C^2-a^2)) (hn : 64*C^2 ≤ n) :
    a^2 - 10^21 * C^8 * Coherent.harmonic n / n ≤ score gaunt (coefficient K) n := by
  have ha := sub_nonneg.mp hb.nonneg
  have hC₂ : 1 ≤ C^2 := one_le_pow₀ hC
  have hn' : (0:ℝ) < n := by linarith
  have hn₀ : 0 < n := by exact_mod_cast hn'
  by_cases hn₁ : 4096 ≤ n
  · let d := table gaunt (coefficient K) n
    let μ := translation a (coefficient w) n
    have hμ : size (Coherent.strongWeight n) μ ≤ C^2 := by
      rw [show μ = _ from rfl, translation_strong _ _ hn₀]
      linarith [hb (modes n)]
    have hbudget : ∑ i, (μ i)^2 ≤ (n:ℝ)^3/2 := by
      have h := hμ
      have hn₂ : (0:ℝ) < (n:ℝ)^2 := by positivity
      simp only [size, Coherent.strongWeight, ← Finset.mul_sum, one_div,
        inv_mul_le_iff₀ hn₂] at h
      apply h.trans
      linarith [mul_le_mul_of_nonneg_left hn hn₂.le, mul_nonneg hn₂.le (sq_nonneg C)]
    have hp : ∀ᶠ m in atTop, products gaunt m ≤ gauntP :=
      (eventually_gt_atTop 0).mono fun _ h => products_gaunt_le h
    have hc : d.centerError μ ≤ 32 * gauntP * (C^2)^4 / (n:ℝ)^2 := by
      apply (center_rate gaunt_supported a hb hp (profile_coeff_tendsto hw he) hn₀).trans
      rw [add_sub_cancel]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have h := mul_nonneg (mul_nonneg gauntP_nonneg (pow_nonneg (sq_nonneg C) 3)) (sq_nonneg a)
      linarith
    have hl := d.scale_rate μ hn₀ (fun j => eigen_nonneg (incl j))
      (fun j => eigen_nonneg (incl j)) hC₂ hμ
      (show d.productConstant ≤ gauntP from products_gaunt_le hn₀) hc
    apply le_trans _ (le_max_right _ _)
    have ht := d.translated_lower μ hn₁ hbudget hC₂
    rw [show Data.a n μ = a from translation_a _ _ hn₀] at ht
    exact (loss_transfer hn₀ (Coherent.harmonic_eight hn₁) hC ha hl).trans ht
  · apply le_trans _ (le_max_left _ _)
    rw [sub_nonpos,le_div_iff₀ hn']
    have hs : (n:ℝ) ≤ 10^21 := by
      have : (n:ℝ) < 4096 := by exact_mod_cast lt_of_not_ge hn₁
      linarith
    rw [mul_comm (a^2)]
    exact (mul_le_mul hs (ha.trans (pow_le_pow_right₀ hC (by decide : 2 ≤ 8)))
      (sq_nonneg _) (by norm_num)).trans (le_mul_of_one_le_right (by positivity)
        (Coherent.one_le_harmonic _))

end Series
end ProofAtlas.Nirenberg.Spectral
