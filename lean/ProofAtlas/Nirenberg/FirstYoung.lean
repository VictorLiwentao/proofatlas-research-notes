module

public import ProofAtlas.Nirenberg.FirstField

/-!
# Fourth and eighth moments in the level-64 test

Test Green's identity against the cube of the smooth field. This converts
the Dirichlet energy of its square to a mixed moment. Two applications of
the quartic Young inequality then separate the field and its Laplacian.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Round

open Harmonic Surface
open MeasureTheory (integral_mono integral_const_mul)

private theorem quartic (x z : ℝ) : 4*x^3*z ≤ 3*x^4 + z^4 := by
  have h := mul_nonneg (sq_nonneg (x-z)) (add_nonneg (sq_nonneg (x+z))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg x)))
  linarith only [h]

private theorem square_dirichlet {w : Sphere → ℝ} (hw : Smooth w) :
    dirichlet (w*w) = -(4/3) * pairing (w*w*w) (lapSphere w) := by
  have h (f : Sphere → ℝ) (p : Plane) :
      G f (w*w) true p = 2 * w (chart true p) * G f w true p := by
    change G f (fun s => w s * w s) true p = _
    rw [G_mul f hw hw]
    ring
  have hc (p : Plane) :
      G (w*w*w) w true p = 3 * w (chart true p)^2 * G w w true p := by
    rw [G_comm]
    change G w (fun s => w s * w s * w s) true p = _
    rw [G_mul w (hw.mul hw) hw, G_mul w hw hw]
    ring
  have hg (p : Plane) : G (w*w) (w*w) true p * area p =
      (4/3:ℝ) * (G (w*w*w) w true p * area p) := by
    rw [h, G_comm (w*w) w, h, hc]
    ring
  have h3 : Smooth (w*w*w) := (hw.mul hw).mul hw
  rw [green h3 hw (smooth_lapSphere hw) (isLap hw true)]
  unfold dirichlet
  simp_rw [hg]
  rw [integral_const_mul]
  ring

private theorem mixed_bound {f w : Sphere → ℝ} (hf : Smooth f) (hw : Smooth w)
    (n : ℕ) (a b : ℝ) (h : ∀ s, f s ≤ a * w s ^ n + b * lapSphere w s ^ n) :
    average f ≤ a * average (fun s => w s ^ n) + b * average (fun s => lapSphere w s ^ n) := by
  have hu := (smooth_power hw n).scale a
  have hv := (smooth_power (smooth_lapSphere hw) n).scale b
  rw [← average_scale, ← average_scale, ← average_add hu hv]
  unfold average
  apply div_le_div_of_nonneg_right _ total_pos.le
  exact integral_mono (surface_integrable hf) (surface_integrable (hu.add hv))
    fun p => mul_le_mul_of_nonneg_right (h _) (area_pos _).le

theorem first_young {w : Sphere → ℝ} (hw : Smooth w) :
    3 * pairing (w*w) (w*w) + energy (w*w) ≤ 68 * average (fun s => w s ^ 4) +
      (1/786432) * average (fun s => lapSphere w s ^ 4) ∧
    pairing (w*w*w*lapSphere w) (w*w*w*lapSphere w) ≤
      3072 * average (fun s => w s ^ 8) + (1/274877906944) * average (fun s => lapSphere w s ^ 8) := by
  have ht := ((hw.mul hw).mul hw).mul (smooth_lapSphere hw)
  constructor
  · have hs : pairing (w*w) (w*w) = average (fun s => w s ^ 4) := by
      unfold pairing
      congr 1
      ext s
      simp only [Pi.mul_apply]
      ring
    rw [energy_dirichlet, hs, square_dirichlet hw]
    have hb := mixed_bound (ht.scale (-(4/3))) hw 4 64 (1/786432) (by
      intro s
      linarith only [quartic (w s) (-lapSphere w s / 64)])
    rw [average_scale] at hb
    unfold pairing
    simp only [Pi.mul_apply]
    linarith only [hb]
  · refine mixed_bound (ht.mul ht) hw 8 3072 (1/274877906944) ?_
    intro s
    linarith only [quartic (w s ^ 2) (lapSphere w s ^ 2 / 4096)]

end ProofAtlas.Nirenberg.Spectral.Round
