module

public import ProofAtlas.Nirenberg.Derivatives

/-! # The two multiplication estimates of Lemma 4.1 for spherical polynomials -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Sobolev

open Surface

def MulLe (a b k : ℕ) (C : ℝ) : Prop :=
  ∀ {n m : ℕ} {f g : Sphere → ℝ}, f ∈ space n → g ∈ space m →
    normSq k (n+m) (f*g) ≤ C * normSq a n f * normSq b m g

variable {a b k n m : ℕ} {C : ℝ} {f g : Sphere → ℝ}

theorem MulLe.flip (h : MulLe a b k C) : MulLe b a k C := by
  intro n m f g hf hg
  rw [mul_comm f g, Nat.add_comm n m, mul_right_comm]
  exact h hg hf

theorem MulLe.upgrade (h₁ : MulLe a (b+1) k C) (h₂ : MulLe (a+1) b k C)
    (hC : 0 ≤ C) : MulLe (a+1) (b+1) (k+1) (13*C) := by
  intro n m f g hf hg
  let P := C * normSq (a+1) n f * normSq (b+1) m g
  have h₀ : normSq k (n+m) (f*g) ≤ P := by
    apply (h₁ hf hg).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (normSq_le_succ hf a) hC)
      (normSq_nonneg _ _ _)
  have h {u v : Sphere → ℝ} (hr : Rotation u v)
      (hF : normSq a n (rot u v f) ≤ normSq (a+1) n f)
      (hG : normSq b m (rot u v g) ≤ normSq (b+1) m g) :
      normSq k (n+m) (rot u v (f*g)) ≤ 4*P := by
    have hFl := (rot_rep hr hf).1
    have hGl := (rot_rep hr hg).1
    have e₁ : normSq k (n+m) (rot u v f * g) ≤ P :=
      (h₁ hFl hg).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF hC)
        (normSq_nonneg _ _ _))
    have e₂ : normSq k (n+m) (f * rot u v g) ≤ P :=
      (h₂ hf hGl).trans (mul_le_mul_of_nonneg_left hG (mul_nonneg hC (normSq_nonneg _ _ _)))
    rw [rot_mul (smooth_mem hf) (smooth_mem hg)]
    apply (normSq_add (smooth_mem (mul_mem hFl hg)) (smooth_mem (mul_mem hf hGl)) _ _).trans
    linarith
  have hx := h rotation_xy (rot_le hf a).1 (rot_le hg b).1
  have hy := h rotation_xz (rot_le hf a).2.1 (rot_le hg b).2.1
  have hz := h rotation_yz (rot_le hf a).2.2 (rot_le hg b).2.2
  rw [normSq_succ (mul_mem hf hg), mul_assoc (13:ℝ), mul_assoc (13:ℝ)]
  linarith

theorem weak_weak : MulLe 1 1 0 256 := by
  intro n m f g hf hg
  rw [normSq_zero (mul_mem hf hg)]
  exact mul_l2 hf hg

theorem strong_zero : MulLe 2 0 0 256 := by
  intro n m f g hf hg
  rw [normSq_zero (mul_mem hf hg), normSq_zero hg]
  have hs := smooth_mem (mul_mem hf hg)
  refine pairing_le_scalar hs hs (smooth_mem hg) (smooth_mem hg) _ fun s => ?_
  simp only [Pi.mul_apply, ← sq, mul_pow]
  exact mul_le_mul_of_nonneg_right (linfty hf _) (sq_nonneg _)

theorem strong_weak : MulLe 2 1 1 3328 := by
  rw [show (3328:ℝ) = 13*256 by norm_num]
  exact MulLe.upgrade (a := 1) (b := 0) weak_weak strong_zero (by norm_num)

theorem strong_strong : MulLe 2 2 2 43264 := by
  rw [show (43264:ℝ) = 13*3328 by norm_num]
  exact MulLe.upgrade (a := 1) (b := 1) strong_weak.flip strong_weak (by norm_num)

end ProofAtlas.Nirenberg.Harmonic.Sobolev
