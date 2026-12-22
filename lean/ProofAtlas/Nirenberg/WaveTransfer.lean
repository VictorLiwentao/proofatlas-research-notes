module

public import ProofAtlas.Nirenberg.WaveCalculus

/-! # A transfer identity for the low coefficients of an axial wave

Each power of the pole cutoff allows one integration by parts. The
resulting operator on the test has order one and raises the degree by
at most two. No boundary smoothness for polar coordinates is needed.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Interpolation

open Harmonic Surface

variable {u f : Sphere → ℝ} {m : ℕ}

def dropAxis (u : Sphere → ℝ) (r : ℕ) (f : Sphere → ℝ) : Sphere → ℝ :=
  u * crossGrad u f + (f - (2*(r:ℝ)+3) • (u*u*f))

def lapFactor (u : Sphere → ℝ) (r : ℕ) : Sphere → ℝ :=
  (-2*((r:ℝ)+1)) • (1 - u*u) + (4*((r:ℝ)+1)^2) • (u*u)

def transfer (u : Sphere → ℝ) (r : ℕ) (f : Sphere → ℝ) : Sphere → ℝ :=
  lapFactor u r * f + (1 + 4*((r:ℝ)+1)) • dropAxis u r f

theorem Axis.drop_mem (hu : Axis u) (r : ℕ) (hf : f ∈ space m) :
    dropAxis u r f ∈ space (m+2) := by
  unfold dropAxis
  refine (space _).add_mem ?_ ((space _).sub_mem (space_mono (by omega : m ≤ m+2) hf) ?_)
  · apply space_mono (by omega : 1+(1+m) ≤ m+2)
    exact mul_mem hu.mem (crossGrad_mem hu.mem hf)
  · apply (space _).smul_mem
    apply space_mono (by omega : 2+m ≤ m+2)
    have huu : u*u ∈ space 2 := mul_mem (m := 1) (n := 1) hu.mem hu.mem
    exact mul_mem (m := 2) (n := m) huu hf

theorem Axis.factor_mem (hu : Axis u) (r : ℕ) : lapFactor u r ∈ space 2 := by
  have huu : u*u ∈ space 2 := mul_mem (m := 1) (n := 1) hu.mem hu.mem
  exact (space _).add_mem ((space _).smul_mem _ ((space _).sub_mem (one_mem 2) huu))
    ((space _).smul_mem _ huu)

theorem Axis.transfer_mem (hu : Axis u) (r : ℕ) (hf : f ∈ space m) :
    transfer u r f ∈ space (m+2) :=
  (space _).add_mem (space_mono (by omega : 2+m ≤ m+2) (mul_mem (hu.factor_mem r) hf))
    ((space _).smul_mem _ (hu.drop_mem r hf))

theorem Axis.drop_eq (h : Axis u) (r : ℕ) (hf : Smooth f) :
    crossGrad u (u * mask u r * f) + lapSphere u * (u * mask u r * f) =
    mask u r * dropAxis u r f := by
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  have ha : Smooth (u * mask u r) := h.smooth.mul (h.mask_smooth _)
  have hb : Smooth (u * mask u r * f) := ha.mul hf
  have e : G u (u * mask u r * f) c p = _ := G_mul u ha hf c p
  have e' : G u (u * mask u r) c p = _ := G_mul u h.smooth (h.mask_smooth r) c p
  simp only [Pi.add_apply,Pi.mul_apply]
  rw [← G_eq h.smooth hb, e, e', h.grad, h.mask_self, ← isLap h.smooth, h.lap, G_eq h.smooth hf]
  simp only [dropAxis, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem Axis.derivative_transfer (h : Axis u) (N r : ℕ) (hf : Smooth f) :
    pairing (u * mask u (r+1) * waveD u N) f =
      -pairing (mask u r * wave u N) (dropAxis u r f) := by
  have hw := smooth_mem (h.wave_mem N)
  have he := grad_parts h.smooth hw
    (show Smooth (u * mask u r * f) from (h.smooth.mul (h.mask_smooth _)).mul hf)
  rw [h.drop_eq r hf] at he
  rw [mul_comm (mask u r) (wave u N), pairing_move (wave u N), ← he]
  unfold pairing
  congr 1
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  simp only [Pi.mul_apply, mask_succ_val]
  rw [← G_eq h.smooth hw, h.wave_grad]
  ring

theorem Axis.weighted_lap (h : Axis u) (N r : ℕ) :
    lapSphere (mask u (r+1) * wave u N) + ((N:ℝ)^2) • (mask u (r+1) * wave u N) =
      mask u r * wave u N * lapFactor u r -
      (1+4*((r:ℝ)+1)) • (u * mask u (r+1) * waveD u N) := by
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  have hw := smooth_mem (h.wave_mem N)
  have ha := h.mask_smooth (r+1)
  have e : L (mask u (r+1) * wave u N) c p = _ := L_mul ha hw c p
  simp only [Pi.add_apply]
  rw [← isLap (show Smooth (mask u (r+1) * wave u N) from ha.mul hw), e, h.wave_lap,
    h.mask_lap, G_comm _ (wave u N), h.mask_grad, G_comm _ u, h.wave_grad]
  simp only [lapFactor,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,Pi.one_apply,mask_succ_val]
  ring


theorem Axis.transfer_identity (h : Axis u) (N r : ℕ) (hf : f ∈ space m) :
    pairing (mask u (r+1) * wave u N) (lapSphere f + ((N:ℝ)^2) • f) =
      pairing (mask u r * wave u N) (transfer u r f) := by
  have hw := smooth_mem (h.wave_mem N)
  have h₁ : Smooth (mask u (r+1) * wave u N) := (h.mask_smooth _).mul hw
  have h₂ : Smooth (mask u r * wave u N) := (h.mask_smooth _).mul hw
  have hd : Smooth (waveD u N) := smooth_peval h.smooth _
  have h₃ : Smooth (u * mask u (r+1) * waveD u N) :=
    (h.smooth.mul (h.mask_smooth _)).mul hd
  have hs := smooth_mem hf
  have hℓ := smooth_mem (h.factor_mem r)
  have hq := smooth_mem (h.drop_mem r hf)
  let a := 1+4*((r:ℝ)+1)
  let w := mask u (r+1) * wave u N
  let v := mask u r * wave u N
  calc
    _ = pairing f (lapSphere w + ((N:ℝ)^2) • w) := by
      rw [pairing_add h₁ (smooth_lapSphere hs) (show Smooth (((N:ℝ)^2) • f) from hs.scale _),
        pairing_add hs (smooth_lapSphere h₁) (show Smooth (((N:ℝ)^2) • w) from h₁.scale _),
        pairing_smul, pairing_smul, pairing_comm f (lapSphere w), lap_pairing h₁ hs, pairing_comm f w]
    _ = pairing v (lapFactor u r * f) + a * pairing v (dropAxis u r f) := by
      unfold w
      rw [h.weighted_lap, pairing_sub hs (show Smooth (v*lapFactor u r) from h₂.mul hℓ)
        (show Smooth (a • (u * mask u (r+1) * waveD u N)) from h₃.scale _), pairing_smul,
        pairing_comm f (v*lapFactor u r), pairing_move v, pairing_comm f, h.derivative_transfer N r hs]
      unfold a v
      ring
    _ = _ := by
      rw [transfer, pairing_add h₂ (show Smooth (lapFactor u r*f) from hℓ.mul hs)
        (show Smooth (a • dropAxis u r f) from hq.scale _), pairing_smul]

end ProofAtlas.Nirenberg.Interpolation
