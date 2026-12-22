module

public import ProofAtlas.Nirenberg.SpatialPairing
public import ProofAtlas.Nirenberg.MetricSelection

/-! # Geometric rotation invariance of the test spectrum, §3 -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic.Spatial

open Surface Spectral Spectral.Series

variable (U : Orthogonal) {K : Sphere → ℝ}

theorem target_action (hK : Continuous K) (n : ℕ) :
    Rebase.changeBasis (action U n) (coefficient (K ∘ rotate U) ∘ incl) =
      coefficient K ∘ incl := by
  funext i
  exact (action_pairing U n i (hK.comp (continuous_rotate U))).trans
    (pairing_pull U (smooth_Yhat _).continuous hK)

private theorem cycle (f g h : Sphere → ℝ) :
    pairing f (g*h) = pairing h (f*g) := by
  unfold pairing
  congr 1
  funext s
  simp only [Pi.mul_apply]
  ring

theorem gaunt_action (n m : ℕ) :
    Rebase.tensor (action U n) (action U m) (fun a i j => gaunt (incl a) (incl i) (incl j)) =
      fun a i j => gaunt (incl a) (incl i) (incl j) := by
  funext a i j
  have h₁ (b : Coherent.Mode m) (p : Coherent.Mode n) :
      Rebase.changeBasis (action U n)
        (fun q => gaunt (incl b) (incl p) (incl q)) j =
      pairing (Yhat (incl b)) (Yhat (incl p) * (Yhat (incl j) ∘ rotate U)) := by
    unfold gaunt coefficient
    simp_rw [cycle (Yhat (incl b)) (Yhat (incl p))]
    exact action_pairing U n j ((smooth_Yhat _).mul (smooth_Yhat _)).continuous
  have h₂ (b : Coherent.Mode m) :
      Rebase.changeBasis (action U n)
        (fun p => pairing (Yhat (incl b)) (Yhat (incl p) * (Yhat (incl j) ∘ rotate U))) i =
      pairing (Yhat (incl b)) ((Yhat (incl i) ∘ rotate U) * (Yhat (incl j) ∘ rotate U)) := by
    simp_rw [mul_comm _ (Yhat (incl j) ∘ rotate U),cycle (Yhat (incl b)) (Yhat (incl j) ∘ rotate U)]
    exact action_pairing U n i ((smooth_Yhat _).mul (smooth_pull_Yhat U _)).continuous
  unfold Rebase.tensor
  simp_rw [h₁,h₂]
  exact (action_pairing U m a ((smooth_pull_Yhat U (incl i)).mul
    (smooth_pull_Yhat U (incl j))).continuous).trans
    (pairing_pull U (smooth_Yhat _).continuous ((smooth_Yhat _).mul (smooth_Yhat _)).continuous)

theorem within (K : Sphere → ℝ) (n : ℕ) :
    (table gaunt (coefficient (K ∘ rotate U)) n).WithinDegrees
      (action U n) (action U (2*n)) (action U (4*n)) :=
  ⟨action_block U n, action_block U (2*n),action_block U (4*n),action_zero U (2*n)⟩

theorem table_action (hK : Continuous K) (n : ℕ) :
    (table gaunt (coefficient (K ∘ rotate U)) n).rebase
      (action U n) (action U (2*n)) (action U (4*n)) =
      table gaunt (coefficient K) n := by
  unfold Data.rebase table
  simp only [gaunt_action,target_action U hK]

/-- The entire ordered list of eigenvalues is unchanged by applying any
orthogonal transformation of the ambient three-dimensional space to K. -/
theorem eigenvalues_rotate (hK : Continuous K) (n : ℕ) :
    ((table gaunt (coefficient (K ∘ rotate U)) n).testMatrix_hermitian n).eigenvalues =
      ((table gaunt (coefficient K) n).testMatrix_hermitian n).eigenvalues := by
  have h := (within U K n).eigenvalues_eq n
  rw [table_action U hK] at h
  exact h.symm

theorem rho_rotate (hK : Continuous K) (n : ℕ) :
    (table gaunt (coefficient (K ∘ rotate U)) n).rho n =
      (table gaunt (coefficient K) n).rho n := by
  have h := (within U K n).rho_eq n
  rw [table_action U hK] at h
  exact h.symm

theorem spectralScore_rotate (hK : Continuous K) :
    spectralScore (K ∘ rotate U) = spectralScore K := by
  funext n
  exact congrArg (max (0:ℝ)) (rho_rotate U hK n)

end ProofAtlas.Nirenberg.Harmonic.Spatial
