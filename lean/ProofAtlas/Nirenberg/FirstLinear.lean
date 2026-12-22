module

public import ProofAtlas.Nirenberg.FirstZonal
public import ProofAtlas.Nirenberg.FirstField

/-! # Exact degree-one harmonics and the reduction to a single axis

At level one the harmonic field splits into a constant plus a linear form
in the three ambient coordinates. The latter has squared amplitude equal
to one third the sum of the three Hermite coordinate squares.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.First

open Harmonic Surface

abbrev Slot := Coherent.Mode 1

def order : Fin 5 ≃ Option Slot :=
  let f : Fin 5 → Option Slot :=
    ![none, some ⟨0,0⟩, some ⟨1,0⟩, some ⟨1,1⟩, some ⟨1,2⟩]
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨by decide, by simp [Slot]⟩

private theorem norm_axis (u : Sphere → ℝ) (hu : Smooth u)
    (hl : ∀ c p, L u c p = -2 * u (chart c p))
    (hg : ∀ c p, G u u c p = 1 - u (chart c p)^2) : pairing u u = 1/3 := by
  have h := green_swap (smooth_const 1) (hu.mul hu)
    ((smooth_const 2).add ((hu.mul hu).scale (-6))) (smooth_const 0)
    (by intro p; rw [L_mul hu hu, hl, hg]; ring) (by intro p; simp)
  rw [pairing_const, pairing_comm (fun s => u s * u s), pairing_const, average_add (smooth_const _)
    ((hu.mul hu).scale _), average_const, average_scale] at h
  unfold pairing
  linarith

def amp : ℝ := (Real.sqrt (1/3))⁻¹

theorem amp_sq : amp ^ 2 = 3 := by
  rw [amp, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem z_mode : Yhat ⟨1,0⟩ = fun s => amp * z s := by
  have he : Harmonic.Y ⟨1,0⟩ = z := by
    ext s
    norm_num [Harmonic.Y, tower, sector, Level.up]
  ext s
  rw [Yhat, Ynorm, he, norm_axis z smooth_z L_z G_zz]
  rfl

private theorem x_mode : Yhat ⟨1,1⟩ = fun s => amp * x s := by
  have he : Harmonic.Y ⟨1,1⟩ = x := by
    ext s
    norm_num [Harmonic.Y, tower, sector, Level.up]
  ext s
  rw [Yhat, Ynorm, he, norm_axis x smooth_x L_x G_xx]
  rfl

private theorem y_mode : Yhat ⟨1,2⟩ = fun s => amp * y s := by
  have he : Harmonic.Y ⟨1,2⟩ = y := by
    ext s
    norm_num [Harmonic.Y, tower, sector, Level.up]
  ext s
  rw [Yhat, Ynorm, he, norm_axis y smooth_y L_y G_yy]
  rfl

def linear (v : Fin 5 → ℝ) (s : Sphere) : ℝ :=
  (v 2 * amp / 3) * z s + (v 3 * amp / 3) * x s + (v 4 * amp / 3) * y s

def radiusSq (v : Fin 5 → ℝ) : ℝ := (v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2)/3

theorem smooth_linear (v : Fin 5 → ℝ) : Smooth (linear v) :=
  ((smooth_z.scale _).add (smooth_x.scale _)).add (smooth_y.scale _)

theorem lap_linear (v : Fin 5 → ℝ) (c : Bool) (p : Plane) :
    L (linear v) c p = -2 * linear v (chart c p) := by
  unfold linear
  rw [L_add ((smooth_z.scale _).add (smooth_x.scale _)) (smooth_y.scale _),
    L_add (smooth_z.scale _) (smooth_x.scale _), L_scale _ smooth_z,
    L_scale _ smooth_x, L_scale _ smooth_y, L_x, L_y, L_z]
  ring

theorem grad_linear (v : Fin 5 → ℝ) (c : Bool) (p : Plane) :
    G (linear v) (linear v) c p = radiusSq v - linear v (chart c p)^2 := by
  unfold linear
  have aux (f : Sphere → ℝ) (a b d : ℝ) :
      G f (fun s => a * z s + b * x s + d * y s) c p =
        a * G f z c p + b * G f x c p + d * G f y c p := by
    rw [G_add _ ((smooth_z.scale _).add (smooth_x.scale _)) (smooth_y.scale _),
      G_add _ (smooth_z.scale _) (smooth_x.scale _), G_scale _ _ smooth_z,
      G_scale _ _ smooth_x, G_scale _ _ smooth_y]
  rw [aux, G_comm _ z, G_comm _ x, G_comm _ y, aux, aux, aux,
    G_comm x z, G_comm y z, G_zx, G_zy, G_xx, G_yy, G_zz, G_xy, G_yx, radiusSq]
  ring_nf
  rw [amp_sq]
  ring

theorem linear_synth (v : Option Slot → ℝ) :
    synth 1 (Series.unpack 1 v) = fun s => (v ∘ order) 1 + linear (v ∘ order) s := by
  ext s
  simp only [synth, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Series.sum_modes (n := 1) (fun i => Series.unpack 1 v i * Yhat i s)]
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  let g (i : Mode) := Series.unpack 1 v i * Yhat i s
  change (∑ j : Fin 1, g ⟨0,j⟩) + (∑ j : Fin 3, g ⟨1,j⟩) = _
  rw [Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [g, Yhat_zero, z_mode, x_mode, y_mode]
  norm_num [Series.unpack, weight, eigen, linear, order]
  ring!

theorem field_spot (a b s : ℝ) (f : Sphere → ℝ) (hf : Smooth f)
    (hl : ∀ c p, L f c p = -2 * f (chart c p))
    (hg : ∀ c p, G f f c p = s - f (chart c p)^2) (c : Bool) (p : Plane) :
    R a (fun t => b + f t) c p = spot a b s (f (chart c p)) := by
  have hw := (smooth_const b).add hf
  rw [R_expansion hw, lap_sq hw, lap_fourth hw, L_add (smooth_const b) hf,
    L_const, hl, G_add _ (smooth_const b) hf, G_const, G_comm, G_add _ (smooth_const b) hf,
    G_const, hg, spot]
  ring


theorem first_score (v : Option Slot → ℝ) :
    (Series.table gaunt 0 1).unshifted 1 v = firstScore (v ∘ order) := by
  let w := v ∘ order
  have he : coefficient (fun t => spot (w 0) (w 1) (radiusSq w) (linear w t)) =
      Series.R gaunt (w 0) (Series.unpack 1 v) 1 := by
    refine coefficient_R ?_
    rw [linear_synth]
    exact field_spot _ _ _ _ (smooth_linear _) (lap_linear _) (grad_linear _)
  have h0 : (Series.table gaunt 0 1).offset 1 = 0 := by simp [Series.table, Data.offset]
  have hp : proj (4*1) 0 = 0 := by ext; simp [proj]
  have ha : Data.a 1 v = w 0 := by
    simp [Data.a, w, order]
  rw [← sub_zero ((Series.table gaunt 0 1).unshifted 1 v), ← h0, Data.complete_square,
    Series.score_identity gaunt_supported _ _ (by decide), ha, hp, sub_zero, ← he,
    zonal_energy _ _ _ _ (smooth_linear _) (lap_linear _) (grad_linear _),
    Nat.cast_one, one_mul]
  rfl

end ProofAtlas.Nirenberg.Spectral.First
