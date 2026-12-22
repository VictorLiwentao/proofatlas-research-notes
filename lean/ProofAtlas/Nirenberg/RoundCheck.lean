module

public import ProofAtlas.Nirenberg.FirstScalar
public import ProofAtlas.Nirenberg.FirstResidual

/-!
# A positive score at a finite level, §7

The scalar test vector is a truncated translated state multiplied by a
quadratic polynomial. The additional factor narrows the scalar noise,
allowing a direct finite-matrix proof of the round-sphere check.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Round
open Harmonic Series Data

theorem scalar_gain {ι : Type*} [Fintype ι] (m a : ι → ℝ) {M : ℝ}
    (hm : 0 ≤ M) (he : ∑ i, m i = M)
    (h₂ : M ≤ ∑ i, m i * a i ^ 2)
    (h₄ : (∑ i, m i * a i ^ 4) ≤ 1.01 * M)
    (hr : (∑ i, m i * (a i ^ 4 - 1)^2) ≤ 0.0026 * M) :
    (3/4) * M ≤ ∑ i, m i * scalarScore (a i) := by
  have h (i : ι) : m i * scalarScore (a i) =
      m i * a i ^ 2 - 80 * (m i * (a i ^ 4 - 1)^2) -
      0.034304 * (m i * a i ^ 4) - 0.00064 * m i := by
    unfold scalarScore
    ring
  simp_rw [h, Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith only [hm,he,h₂,h₄,hr]

theorem node_split (i : Fin (64^3+9)) (k : Input (64^3+9)) :
    node 64 (splitBox Slot 64 (i,k)) =
      values k ((jacobi_hermitian (64^3+9)).eigenvalues i) := by
  funext j
  cases j <;> rfl

/-- A finite Rayleigh certificate, stronger than the 7/10 check. -/
theorem round_three_quarters :
    3/4 ≤ (table gaunt (coefficient (fun _ => 1)) 64).rho 64 := by
  obtain ⟨x,hx,hcut,h⟩ := scalar
  let a := fun i => (jacobi_hermitian (64^3+9)).eigenvalues i / 64
  let m := mass (jacobi_hermitian (64^3+9)).eigenvectorUnitary id x
  have hgain := scalar_gain m a (dot_self_pos hx).le
    (mass_total _ id Function.injective_id x) h.1 h.2.1 h.2.2
  refine tensor_certificate _ x hx hcut (fun i => scalarScore (a i)) (fun i => ?_) hgain
  simp_rw [node_split]
  exact conditional_score (by decide : 9 ≤ 64^3+9) _

/-- The explicit positive finite value in the last subsection of §7. -/
theorem round_score : 7/10 < spectralScore (fun _ => 1) 64 :=
  lt_of_lt_of_le (by norm_num : (7:ℝ)/10 < 3/4)
    (round_three_quarters.trans (le_max_right 0 _))

end ProofAtlas.Nirenberg.Spectral.Round
