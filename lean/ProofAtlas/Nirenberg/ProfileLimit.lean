module

public import ProofAtlas.Nirenberg.Approximation

/-!
# Identifying the coefficient limit of the projected curvature profiles

Rearranging the curvature of a²+w² separates all Laplacians except Δw.
This permits passage to the limit using mean-square approximation of w
and Δw without any pointwise derivative limits.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic
open Surface Filter Topology

variable {w K : Sphere → ℝ} {a : ℝ}

theorem lap_sq (hw : Smooth w) (c : Bool) (p : Plane) :
    L (w*w) c p = 2 * w (chart c p) * L w c p + 2 * G w w c p := by
  change L (fun s => w s * w s) c p = _
  rw [L_mul hw hw]
  ring

theorem lap_fourth (hw : Smooth w) (c : Bool) (p : Plane) :
    L (w*w*(w*w)) c p = 4 * (w (chart c p))^3 * L w c p +
      12 * (w (chart c p))^2 * G w w c p := by
  have hs : Smooth (w*w) := hw.mul hw
  have h (f : Sphere → ℝ) : G f (w*w) c p = 2 * w (chart c p) * G f w c p := by
    change G f (fun s => w s * w s) c p = _
    rw [G_mul f hw hw]
    ring
  rw [lap_sq hs, lap_sq hw, h, G_comm (w*w), h]
  simp only [Pi.mul_apply]
  ring

theorem R_expansion (hw : Smooth w) (a : ℝ) (c : Bool) (p : Plane) :
    R a w c p = a^4 + 2*a^2*(w (chart c p))^2 + (w (chart c p))^4 +
      a^2 * L (w*w) c p + (8/3) * (w (chart c p))^3 * L w c p -
      (1/6) * L (w*w*(w*w)) c p := by
  have hs : Smooth (w*w) := hw.mul hw
  have e : profile a w = fun s => a^2 + (w*w) s := by ext; simp [profile, sq]
  have h (f : Sphere → ℝ) : G f (w*w) c p = 2 * w (chart c p) * G f w c p := by
    change G f (fun s => w s * w s) c p = _
    rw [G_mul f hw hw]
    ring
  have eq (f : Sphere → ℝ) : Q (f ∘ chart c) p =
      f (chart c p)^2 + f (chart c p) * L f c p - G f f c p := by
    simp only [Q, L, G, gradPair, gradSq, Function.comp_apply, sq]
  rw [R, eq]
  rw [e, L_add (smooth_const _) hs, G_add _ (smooth_const _) hs,
    G_const, G_comm, G_add _ (smooth_const _) hs, G_const, L_const,
    lap_fourth hw, lap_sq hw, h, G_comm (w*w), h]
  simp only [Pi.mul_apply]
  ring

theorem coefficient_expansion (hw : Smooth w) (he : ∀ c p, R a w c p = K (chart c p)) (i : Mode) :
    coefficient K i =
      coefficient (fun _ => a^4) i + (2*a^2) * coefficient (w*w) i +
      coefficient (w*w*(w*w)) i + a^2 * (-eigen i * coefficient (w*w) i) +
      (8/3) * coefficient (w*w*w*lapSphere w) i -
      (1/6) * (-eigen i * coefficient (w*w*(w*w)) i) := by
  let f := w*w
  let g := f*f
  let h := w*w*w*lapSphere w
  have hf : Smooth f := hw.mul hw
  have hg : Smooth g := hf.mul hf
  have hh : Smooth h := (hf.mul hw).mul (smooth_lapSphere hw)
  have h₁ : Smooth ((fun _ => a^4) + (2*a^2) • f) := (smooth_const _).add (hf.scale _)
  have h₂ : Smooth ((fun _ => a^4) + (2*a^2) • f + g) := h₁.add hg
  have h₃ : Smooth ((fun _ => a^4) + (2*a^2) • f + g + a^2 • lapSphere f) :=
    h₂.add ((smooth_lapSphere hf).scale _)
  have h₄ : Smooth ((fun _ => a^4) + (2*a^2) • f + g + a^2 • lapSphere f + (8/3:ℝ) • h) :=
    h₃.add (hh.scale _)
  have e : K = (fun _ => a^4) + (2*a^2) • f + g + a^2 • lapSphere f +
      (8/3:ℝ) • h - (1/6:ℝ) • lapSphere g := by
    ext s
    obtain ⟨c,p,rfl⟩ := chart_covers s
    rw [← he, R_expansion hw]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, Pi.mul_apply]
    rw [← isLap hf, ← isLap hg, ← isLap hw]
    unfold g f
    simp only [Pi.mul_apply]
    ring
  rw [e, ← coefficient_lap hf (smooth_lapSphere hf) (isLap hf),
    ← coefficient_lap hg (smooth_lapSphere hg) (isLap hg)]
  unfold coefficient
  rw [pairing_sub (w := (1/6:ℝ) • lapSphere g) (smooth_Yhat i) h₄ ((smooth_lapSphere hg).scale _),
    pairing_add (w := (8/3:ℝ) • h) (smooth_Yhat i) h₃ (hh.scale _),
    pairing_add (w := a^2 • lapSphere f) (smooth_Yhat i) h₂ ((smooth_lapSphere hf).scale _),
    pairing_add (smooth_Yhat i) h₁ hg,
    pairing_add (w := (2*a^2) • f) (smooth_Yhat i) (smooth_const _) (hf.scale _)]
  simp only [pairing_smul]
  rfl

theorem profile_coeff_tendsto (hw : Smooth w)
    (he : ∀ c p, R a w c p = K (chart c p)) :
    Tendsto (Spectral.Series.R gaunt a (coefficient w)) atTop (𝓝 (coefficient K)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  let F := fun n => synth (4*n) (Spectral.Series.R gaunt a (coefficient w) n)
  have hf (n : ℕ) : ∀ c p, R a (truncation w n) c p = F n (chart c p) :=
    synth_R n a (coefficient w)
  have hc (n : ℕ) : coefficient (F n) = Spectral.Series.R gaunt a (coefficient w) n :=
    coefficient_R (synth_R _ _ _)
  have hw' := truncation_approximates hw
  have h₂ := hw'.mul hw'
  have h₄ := h₂.mul h₂
  have h₃ := (h₂.mul hw').mul (truncation_approximates (smooth_lapSphere hw))
  rw [coefficient_expansion hw he]
  have h0 : Tendsto (fun _ : ℕ => coefficient (fun _ => a^4) i) atTop
      (𝓝 (coefficient (fun _ => a^4) i)) := tendsto_const_nhds
  have ht := ((((h0.add ((h₂.coeff i).const_mul (2*a^2))).add (h₄.coeff i)).add
    (((h₂.coeff i).const_mul (-eigen i)).const_mul (a^2))).add
    ((h₃.coeff i).const_mul (8/3))).sub (((h₄.coeff i).const_mul (-eigen i)).const_mul (1/6))
  refine ht.congr fun n => ?_
  rw [← hc, coefficient_expansion (hw'.smooth n) (hf n), lap_truncation hw]

end ProofAtlas.Nirenberg.Harmonic
