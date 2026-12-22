module

public import ProofAtlas.Nirenberg.WaveCalculus
public import ProofAtlas.Nirenberg.Correction

/-!
# The gradient of the height function is conformal

Let Zf = ∇z⋅∇f. The spherical identity ΔZf = ZΔf − 2zΔf
can be checked directly on the harmonic recurrence. The defect
operator is symmetric for the round pairing, so testing against
each harmonic gives the identity on all smooth functions.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Height
open Harmonic Surface Interpolation

variable {f g : Sphere → ℝ}

def Z (f : Sphere → ℝ) := crossGrad z f

theorem smooth_Z (hf : Smooth f) : Smooth (Z f) := smooth_crossGrad smooth_z hf

theorem Z_eq (hf : Smooth f) (c : Bool) (p : Plane) :
    Z f (chart c p) = G z f c p := (G_eq smooth_z hf _ _).symm

theorem Z_smul (hf : Smooth f) (r : ℝ) : Z (r • f) = r • Z f := by
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  rw [Z_eq (show Smooth (r • f) from hf.scale r), Pi.smul_apply, smul_eq_mul, Z_eq hf]
  exact G_scale z r hf c p

theorem lap_z : lapSphere z = (-2:ℝ) • z :=
  (isLap smooth_z).unique L_z

def commutator (f : Sphere → ℝ) :=
  lapSphere (Z f) - (Z (lapSphere f) + lapSphere z * lapSphere f)

theorem smooth_commutator (hf : Smooth f) : Smooth (commutator f) :=
  (smooth_lapSphere (smooth_Z hf)).sub ((smooth_Z (smooth_lapSphere hf)).add
    ((smooth_lapSphere smooth_z).mul (smooth_lapSphere hf)))

theorem commutator_smul (hf : Smooth f) (r : ℝ) :
    commutator (r • f) = r • commutator f := by
  rw [commutator, Z_smul hf, lap_smul r (smooth_Z hf), lap_smul r hf,
    Z_smul (smooth_lapSphere hf), mul_smul_comm, ← smul_add, ← smul_sub]
  rfl

theorem on_tower {u : Level} {k : ℝ} (h : u.Valid k) :
    commutator u.F = 0 := by
  have hv := h.principal.1
  have hf : lapSphere u.F = (-(k*(k+1))) • u.F :=
    (isLap hv).unique h.principal.2
  have he : Z u.F = fun s => u.W s - k*(z s*u.F s) := by
    ext s
    obtain ⟨c,p,rfl⟩ := chart_covers s
    rw [Z_eq hv, h.principal_z]
    ring
  rw [commutator,hf,Z_smul hv,he,lap_z]
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  rw [← isLap (h.companion.1.sub ((smooth_z.mul hv).scale k)),
    L_sub h.companion.1 ((smooth_z.mul hv).scale k), L_scale _ (smooth_z.mul hv),
    L_mul smooth_z hv,L_z,h.principal.2,h.companion.2,h.principal_z]
  ring

theorem on_mode (i : Mode) : commutator (Yhat i) = 0 := by
  change commutator ((Ynorm i)⁻¹ • Harmonic.Y i) = 0
  rw [commutator_smul (smooth_Y i)]
  obtain ⟨m,b,j,_,he⟩ := Y_tower i
  rw [he,on_tower (tower_valid m b j),smul_zero]

theorem pairing_commutator (hf : Smooth f) (hg : Smooth g) :
    pairing f (commutator g) =
      pairing (lapSphere f) (Z g) + pairing (lapSphere g) (Z f) := by
  have h : Smooth (Z (lapSphere g) + lapSphere z * lapSphere g) :=
    (smooth_Z (smooth_lapSphere hg)).add ((smooth_lapSphere smooth_z).mul (smooth_lapSphere hg))
  rw [commutator,pairing_sub hf (smooth_lapSphere (smooth_Z hg)) h,
    ← lap_pairing hf (smooth_Z hg), pairing_comm (lapSphere g) (Z f)]
  have e := grad_parts smooth_z hf (smooth_lapSphere hg)
  unfold Z
  rw [e,sub_eq_add_neg]

theorem commutator_zero (hf : Smooth f) : commutator f = 0 := by
  refine coefficient_injective (smooth_commutator hf) (show Smooth 0 from smooth_const 0) ?_
  ext i
  rw [coefficient,pairing_commutator (smooth_Yhat i) hf, add_comm,
    ← pairing_commutator hf (smooth_Yhat i),on_mode]
  simp [coefficient,pairing,Surface.average]

theorem stress_zero (hf : Smooth f) : pairing (lapSphere f) (Z f) = 0 := by
  have h := pairing_commutator hf hf
  rw [commutator_zero hf] at h
  have e : pairing f 0 = 0 := by simp [pairing,Surface.average]
  rw [e] at h
  linarith

end ProofAtlas.Nirenberg.Height
