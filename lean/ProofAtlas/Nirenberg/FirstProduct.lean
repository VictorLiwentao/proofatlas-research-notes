module

public import ProofAtlas.Nirenberg.FirstField
public import ProofAtlas.Nirenberg.FirstMeasure

/-!
# Splitting a compressed Rayleigh vector

Keep an arbitrary scalar-coordinate vector through total degree n³.
The product with a vacuum vector in each harmonic coordinate fits in the
same total-degree bound, and its quadrature weights factor exactly.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Spectral.Round
open Matrix Data

variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype L]
  [DecidableEq J] {q n : ℕ}

theorem vacuum_norm (q : ℕ) [NeZero q] : vacuum q ⬝ᵥ vacuum q = 1 := by
  simp [vacuum]

omit [DecidableEq I] in
theorem μ_nonneg [NeZero q] (k : I → Fin q) : 0 ≤ μ k :=
  Finset.prod_nonneg (fun _ _ => mass_nonneg ..)

theorem μ_total (I : Type*) [Fintype I] [DecidableEq I] (q : ℕ) [NeZero q] :
    (∑ k : I → Fin q, μ k) = 1 := by
  let U := (jacobi_hermitian q).eigenvectorUnitary
  let f (_ : I) := mass U id (vacuum q)
  change (∑ k : I → Fin q, ∏ i, f i (k i)) = 1
  rw [← Fintype.prod_sum f]
  simp only [f,mass_total U id Function.injective_id,vacuum_norm,Finset.prod_const_one]

def splitBox (I : Type*) (n : ℕ) :
    (Fin (n^3+9) × (I → Fin (n^3+9))) ≃ Box I n where
  toFun k := fun
    | none => k.1
    | some i => k.2 i
  invFun k := (k none, fun i => k (some i))
  left_inv _ := rfl
  right_inv _ := by funext j; cases j <;> rfl

theorem product_weights (x : Fin (n^3+9) → ℝ) (hx : Coherent.cutoff (n^3) x) :
    ∃ v : Low I n → ℝ, v ⬝ᵥ v = x ⬝ᵥ x ∧
      ∀ i : Fin (n^3+9), ∀ k : I → Fin (n^3+9),
      mass (transform I n) Subtype.val v (splitBox I n (i,k)) =
        mass (jacobi_hermitian (n^3+9)).eigenvectorUnitary id x i * μ k := by
  let r : Option I → ℕ := fun j => if j = none then n^3 else 0
  let g : Option I → Fin (n^3+9) → ℝ := fun j => if j = none then x else vacuum _
  have hg (j) : Coherent.cutoff (r j) (g j) := by
    cases j with
    | none => exact hx
    | some i =>
      intro a ha
      have h : a ≠ 0 := by intro h; subst a; exact Nat.not_lt_zero _ ha
      simp [g,vacuum,h]
  have hr : ∑ j, r j ≤ n^3 := by simp [r]
  obtain ⟨v,hv,hm⟩ := Coherent.restricted_product hg hr (transform I n)
  refine ⟨v,?_,fun i k => ?_⟩
  · rw [hv,Coherent.dot_product,Fintype.prod_option]
    simp [g,vacuum_norm]
  · rw [hm,transform,Coherent.mass_product,Fintype.prod_option]
    rfl

theorem tensor_certificate (d : Data I J L)
    (x : Fin (n^3+9) → ℝ) (hne : x ≠ 0) (hx : Coherent.cutoff (n^3) x)
    (p : Fin (n^3+9) → ℝ)
    (hp : ∀ i, p i ≤ ∑ k : I → Fin (n^3+9), μ k *
      d.score n (node n (splitBox I n (i,k))))
    {b : ℝ} (hb : b * (x ⬝ᵥ x) ≤
      ∑ i, mass (jacobi_hermitian (n^3+9)).eigenvectorUnitary id x i * p i) :
    b ≤ d.rho n := by
  obtain ⟨v,hv,hm⟩ := product_weights (I := I) x hx
  have hv' : v ≠ 0 := by
    intro he
    rw [he,zero_dotProduct] at hv
    exact (dot_self_pos hne).ne hv
  refine d.lower_certificate n v hv' ?_
  rw [hv,← Equiv.sum_comp (splitBox I n),Fintype.sum_prod_type]
  refine hb.trans (Finset.sum_le_sum fun i _ => ?_)
  refine (mul_le_mul_of_nonneg_left (hp i) (mass_nonneg ..)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hm]
  ring

end ProofAtlas.Nirenberg.Spectral.Round
