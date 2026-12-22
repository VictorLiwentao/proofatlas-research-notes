module

public import ProofAtlas.Nirenberg.Spectral

/-! # Finite vacuum quadrature weights -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Round

open Matrix

def vacuum (q : ℕ) [NeZero q] : Fin q → ℝ := Pi.single (0 : Fin q) (1 : ℝ)

def μ {I : Type*} [Fintype I] {q : ℕ} [NeZero q] (k : I → Fin q) : ℝ :=
  ∏ i, mass (jacobi_hermitian q).eigenvectorUnitary id (vacuum q) (k i)

end ProofAtlas.Nirenberg.Spectral.Round
