module

public import ProofAtlas.Nirenberg.Spectral

/-! # An explicit finite lower bound from the translated Hermite vector -/

@[expose] public noncomputable section

open Matrix

namespace ProofAtlas.Nirenberg.Spectral.Data

open Coherent

variable {n : ℕ} {J L : Type*} [Fintype J] [Fintype L] [DecidableEq J]
  (d : Data (Mode n) J L) (μ : Option (Mode n) → ℝ)

theorem weak_nonneg (i : Option (Mode n)) : 0 ≤ weakWeight n i := by
  cases i <;> unfold weakWeight <;> positivity

theorem weak_energy_star (k : Box (Mode n) n) :
    1 / (n:ℝ)^2 * (node n k none - μ none)^2 ≤ energy (weakWeight n) μ k := by
  exact Finset.single_le_sum (f := fun j =>
    weakWeight n j * (node n k j - μ j)^2) (fun i _ =>
      mul_nonneg (weak_nonneg i) (sq_nonneg _)) (Finset.mem_univ none)

theorem reward_lower (hn : 0 < n) (k : Box (Mode n) n) :
    (1 - 1/(n:ℝ)) * (a n μ)^2 - n * energy (weakWeight n) μ k ≤
      (a n (node n k))^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (weak_energy_star μ k)
    hn'.le))
  let z := node n k none
  change (1 - 1/(n:ℝ)) * ((n:ℝ)⁻¹ * μ none)^2 -
    n * (1 / (n:ℝ)^2 * (z - μ none)^2) ≤ ((n:ℝ)⁻¹ * z)^2
  field_simp
  nlinarith [sq_nonneg (μ none + (n:ℝ) * (z - μ none)),
    mul_nonneg hn'.le (sq_nonneg (z - μ none))]

/-- The product of the two noise scales used to control the residual. -/
def profile (C : ℝ) (k : Box (Mode n) n) : ℝ :=
  (C + energy (strongWeight n) μ k)^3 * (C / (n:ℝ)^2 + energy (weakWeight n) μ k)

theorem profile_pos (hn : 0 < n) {C : ℝ} (hC : 1 ≤ C) (k : Box (Mode n) n) :
    0 < profile μ C k := by
  have h1 : 0 ≤ energy (strongWeight n) μ k :=
    Finset.sum_nonneg fun i _ => by unfold strongWeight; positivity
  have h2 : 0 ≤ energy (weakWeight n) μ k :=
    Finset.sum_nonneg fun i _ => mul_nonneg (weak_nonneg i) (sq_nonneg _)
  have hc : 0 < C := by linarith
  unfold profile
  positivity

theorem weak_le_profile {C : ℝ} (hC : 1 ≤ C) (k : Box (Mode n) n) :
    energy (weakWeight n) μ k ≤ profile μ C k := by
  have h1 : 0 ≤ energy (strongWeight n) μ k :=
    Finset.sum_nonneg fun i _ => by unfold strongWeight; positivity
  have h2 : 0 ≤ energy (weakWeight n) μ k :=
    Finset.sum_nonneg fun i _ => mul_nonneg (weak_nonneg i) (sq_nonneg _)
  have hc : 0 < C := by linarith
  apply le_trans (le_add_of_nonneg_left (by positivity : 0 ≤ C / (n:ℝ)^2))
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))

def discrepancy (k : Box (Mode n) n) : ℝ :=
  ∑ i, (d.R n (node n k) i - d.target i)^2 / (1 + d.eig₄ i)

/-- A finite number determined by the tables, translation and chosen scale. -/
def residualScale (C : ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty
    (fun k => d.discrepancy k / profile μ C k))

theorem pointwise_lower (hn : 0 < n) {C : ℝ} (hC : 1 ≤ C) (k : Box (Mode n) n) :
    (1 - 1/(n:ℝ)) * (a n μ)^2 -
      n * (1 + d.residualScale μ C) * profile μ C k ≤ d.score n (node n k) := by
  have hr : d.discrepancy k ≤ d.residualScale μ C * profile μ C k :=
    (div_le_iff₀ (profile_pos μ hn hC k)).mp <| le_max_of_le_right <|
      Finset.le_sup' (fun i => d.discrepancy i / profile μ C i) (Finset.mem_univ k)
  have h := mul_le_mul_of_nonneg_left (add_le_add (weak_le_profile μ hC k) hr)
    (Nat.cast_nonneg (α := ℝ) n)
  change _ ≤ (a n (node n k))^2 - n * d.discrepancy k
  linarith [reward_lower μ hn k]


/-- A lower bound for the actual compressed eigenvalue for any tables. In the
geometric application, one must control the finite residual scale of the projected
solution uniformly. -/
theorem translated_lower (hn : 4096 ≤ n) (hμ : ∑ i, (μ i)^2 ≤ (n:ℝ)^3/2)
    {C : ℝ} (hC : 1 ≤ C) :
    (1 - 1/(n:ℝ)) * (a n μ)^2 -
      253 * (1 + d.residualScale μ C) * (C+5)^3 * (C + 2 * harmonic n) / n ≤ d.rho n := by
  obtain ⟨x, hx, hm⟩ := translated_mixed μ hn hμ
  have hn' : 0 < n := by omega
  have hnn : (n:ℝ) ≠ 0 := by positivity
  have hc : 0 < C := by linarith
  let m := mass (transform (Mode n) n) (Subtype.val : Low (Mode n) n → Box (Mode n) n) x
  have ht : ∑ k, m k = x ⬝ᵥ x := mass_total _ _ Subtype.val_injective x
  let c := (1 - 1/(n:ℝ)) * (a n μ)^2
  let r := (n:ℝ) * (1 + d.residualScale μ C)
  have hr : 0 ≤ r := mul_nonneg (by positivity)
    (add_nonneg zero_le_one (le_max_left _ _))
  have h : (∑ k, profile μ C k * m k) ≤
      253 * (C+5)^3 * (C/(n:ℝ)^2 + 2*harmonic n / (n:ℝ)^2) * (x ⬝ᵥ x) :=
    hm C (C/(n:ℝ)^2) hc.le (by positivity)
  refine d.lower_certificate n x hx ?_
  calc
    _ = c * (x ⬝ᵥ x) - r *
      (253 * (C+5)^3 * (C/(n:ℝ)^2 + 2*harmonic n / (n:ℝ)^2) * (x ⬝ᵥ x)) := by
      unfold c r
      field_simp
    _ ≤ c * (x ⬝ᵥ x) - r * ∑ k, profile μ C k * m k :=
      sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h hr)
    _ = ∑ k, (c - r * profile μ C k) * m k := by
      rw [← ht]
      simp_rw [Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (d.pointwise_lower μ hn' hC k) (mass_nonneg ..)

end ProofAtlas.Nirenberg.Spectral.Data

