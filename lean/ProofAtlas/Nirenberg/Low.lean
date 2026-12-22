module

public import ProofAtlas.Nirenberg.Interpolation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Euclidean coordinates and estimates for finite spherical projections -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Surface

abbrev Vec (n : ℕ) := EuclideanSpace ℝ ↥(modes n)

def low (n : ℕ) (f : Sphere → ℝ) : Vec n := WithLp.toLp 2 (fun i => coefficient f i)

variable {n : ℕ} {f g : Sphere → ℝ}

def extend (z : Vec n) : Coeff := fun i => if h : i ∈ modes n then z ⟨i,h⟩ else 0

def expand (z : Vec n) := synth n (extend z)

theorem expand_mem (z : Vec n) : expand z ∈ space n := synth_mem _ _

theorem smooth_expand (z : Vec n) : Smooth (expand z) := smooth_mem (expand_mem z)

theorem low_apply (n : ℕ) (f : Sphere → ℝ) (i : modes n) :
    low n f i = coefficient f i := rfl

theorem low_add (hf : Smooth f) (hg : Smooth g) (n : ℕ) :
    low n (f+g) = low n f + low n g := by
  ext i
  exact pairing_add (smooth_Yhat i) hf hg

theorem low_sub (hf : Smooth f) (hg : Smooth g) (n : ℕ) :
    low n (f-g) = low n f - low n g := by
  ext i
  exact pairing_sub (smooth_Yhat i) hf hg

theorem low_smul (n : ℕ) (r : ℝ) (f : Sphere → ℝ) : low n (r • f) = r • low n f := by
  ext i
  exact pairing_smul (Yhat i) _ r

theorem low_expand (z : Vec n) : low n (expand z) = z := by
  ext i
  rw [low_apply, expand, coefficient_synth, proj, ite_eq_left i.property, extend, dite_eq_left i.property]

theorem expand_low (hf : f ∈ space n) : expand (low n f) = f := by
  have he : extend (low n f) = coefficient f := by
    ext i
    unfold extend
    split
    · rfl
    next h => exact (coefficient_zero hf (lt_of_not_ge (mt mem_modes.mpr h))).symm
  rw [expand, he, synth_coefficient hf]

theorem expand_add (z w : Vec n) : expand (z+w) = expand z + expand w := by
  have hs := (space n).add_mem (expand_mem z) (expand_mem w)
  have hl := low_add (smooth_expand z) (smooth_expand w) n
  rw [low_expand, low_expand] at hl
  exact (congrArg expand hl.symm).trans (expand_low hs)

theorem expand_sub (z w : Vec n) : expand (z-w) = expand z - expand w := by
  have hs := (space n).sub_mem (expand_mem z) (expand_mem w)
  have hl := low_sub (smooth_expand z) (smooth_expand w) n
  rw [low_expand, low_expand] at hl
  exact (congrArg expand hl.symm).trans (expand_low hs)

theorem expand_smul (r : ℝ) (z : Vec n) : expand (r • z) = r • expand z := by
  have hs := (space n).smul_mem r (expand_mem z)
  have hl := low_smul n r (expand z)
  rw [low_expand] at hl
  exact (congrArg expand hl.symm).trans (expand_low hs)

theorem norm_low_sq (n : ℕ) (f : Sphere → ℝ) :
    ‖low n f‖ ^ 2 = ∑ i ∈ modes n, coefficient f i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_attach (modes n) (fun i => coefficient f i ^ 2)

theorem norm_low_eq (hf : f ∈ space n) : ‖low n f‖ = roundNorm f := by
  apply (sq_eq_sq₀ (norm_nonneg _) (roundNorm_nonneg _)).mp
  rw [roundNorm_sq, norm_low_sq, pairing_fin hf (smooth_mem hf)]
  simp only [sq]

theorem roundNorm_expand (z : Vec n) : roundNorm (expand z) = ‖z‖ := by
  rw [← norm_low_eq (expand_mem z), low_expand]

theorem norm_low_le (hf : Smooth f) (n : ℕ) : ‖low n f‖ ≤ roundNorm f := by
  apply (sq_le_sq₀ (norm_nonneg _) (roundNorm_nonneg _)).mp
  rw [roundNorm_sq, norm_low_sq]
  exact bessel_l2 hf _

theorem roundNorm_add (hf : Smooth f) (hg : Smooth g) :
    roundNorm (f+g) ≤ roundNorm f + roundNorm g := by
  have h : roundNorm (-g) = roundNorm g := by simp [roundNorm, pairing]
  rw [← h, ← sub_neg_eq_add]
  exact roundNorm_sub hf hg.neg

theorem roundNorm_smul (r : ℝ) (f : Sphere → ℝ) :
    roundNorm (r • f) = |r| * roundNorm f := by
  apply (sq_eq_sq₀ (roundNorm_nonneg _) (mul_nonneg (abs_nonneg _) (roundNorm_nonneg _))).mp
  rw [roundNorm_sq, pairing_smul, pairing_comm, pairing_smul, mul_pow, sq_abs, roundNorm_sq]
  ring

theorem roundNorm_mul (hf : Smooth f) (hg : Smooth g) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ s, |f s| ≤ A) : roundNorm (f*g) ≤ A * roundNorm g := by
  apply (sq_le_sq₀ (roundNorm_nonneg _) (mul_nonneg ha (roundNorm_nonneg _))).mp
  rw [roundNorm_sq, mul_pow, roundNorm_sq]
  exact pairing_mul_bound hf hg fun s => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h s) 2

theorem norm_low_duality (hf : Smooth f) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ g ∈ space n, |pairing f g| ≤ A * roundNorm g) : ‖low n f‖ ≤ A := by
  let g := expand (low n f)
  have hg : g ∈ space n := expand_mem _
  have he : pairing f g = ‖low n f‖ ^ 2 := by
    rw [pairing_comm, pairing_fin hg hf, norm_low_sq]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hc := congrArg (fun z : Vec n => z ⟨i,hi⟩) (low_expand (low n f))
    change coefficient g i = coefficient f i at hc
    rw [hc, sq]
  have h₁ := h g hg
  rw [he, abs_of_nonneg (sq_nonneg _)] at h₁
  have h₂ : roundNorm g = ‖low n f‖ := roundNorm_expand _
  rw [h₂] at h₁
  nlinarith

end ProofAtlas.Nirenberg.Interpolation
