module

public import ProofAtlas.Nirenberg.Green
public import ProofAtlas.Nirenberg.Eigenfunctions

/-! # Normalization of the real modes in spherical area measure -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic
open Surface

def Ynorm (i : Mode) := Real.sqrt (pairing (Y i) (Y i))

def Yhat (i : Mode) (s : Sphere) := (Ynorm i)⁻¹ * Y i s

theorem smooth_Yhat (i : Mode) : Smooth (Yhat i) := (smooth_Y i).scale _

theorem lap_Yhat (i : Mode) (c : Bool) (p : Plane) :
    L (Yhat i) c p = -eigen i * Yhat i (chart c p) := by
  unfold Yhat
  rw [L_scale _ (smooth_Y i), lap_Y]
  ring

@[simp] theorem Yhat_zero : Yhat ⟨0,0⟩ = fun _ => 1 := by
  funext
  simp [Yhat, Ynorm, pairing, average_one]

end ProofAtlas.Nirenberg.Harmonic
