module

public import ProofAtlas.Nirenberg.ConformalField
public import ProofAtlas.Nirenberg.Main

/-!
# Kazdan–Warner obstruction for the height function, §1.1

The proof uses the symmetric commutator identity for the conformal
gradient field and Green's formula. In particular the spectral limit
vanishes for every nonconstant affine function of the height.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Height
open Harmonic Surface Interpolation MeasureTheory Filter Topology

variable {f g K u : Sphere → ℝ}

theorem Z_const (a : ℝ) : Z (fun _ => a) = 0 := by
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  rw [Z_eq (smooth_const _),G_const,Pi.zero_apply]

theorem Z_mul (hf : Smooth f) (hg : Smooth g) :
    Z (f*g) = Z f * g + f * Z g := by
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  simp only [Pi.add_apply,Pi.mul_apply]
  rw [Z_eq (show Smooth (f*g) from hf.mul hg),Z_eq hf,Z_eq hg]
  exact G_mul z hf hg c p

theorem Z_ratio (hu : Smooth u) :
    Z (areaRatio u) = (2:ℝ) • (areaRatio u * Z u) := by
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  rw [Z_eq (smooth_areaRatio hu),Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Z_eq hu]
  simp only [G,gradPair,D_areaRatio hu]
  ring

theorem mean_Z (hf : Smooth f) : average (Z f) = 2 * pairing z f := by
  have hp := grad_parts smooth_z hf (smooth_const 1)
  have e : (fun _ : Sphere => (1:ℝ)) = 1 := rfl
  change pairing (Z f) (fun _ => 1) = -pairing f (Z (fun _ => 1) + lapSphere z * (fun _ => 1)) at hp
  rw [Z_const,zero_add,e,mul_one,lap_z,pairing_smul,pairing_comm f z] at hp
  have h : pairing (Z f) 1 = average (Z f) := by simp [pairing]
  rw [h] at hp
  linarith

theorem height_mean : pairing z 1 = 0 := by
  have h := mean_Z (smooth_const 1)
  rw [Z_const,show (fun _ : Sphere => (1:ℝ)) = 1 from rfl] at h
  have he : average 0 = 0 := average_const 0
  rw [he] at h
  linarith

theorem mean_Z_weighted (hu : Smooth u) :
    pairing z (1 - lapSphere u) = pairing (1 - lapSphere u) (Z u) := by
  have h₁ : Smooth (1 : Sphere → ℝ) := smooth_const 1
  have he : pairing 1 (Z u) = average (Z u) := by simp [pairing]
  rw [pairing_sub smooth_z h₁ (smooth_lapSphere hu),height_mean,
    ← lap_pairing smooth_z hu,lap_z,pairing_comm _ u,pairing_smul,
    pairing_comm (1 - lapSphere u),pairing_sub (smooth_Z hu) h₁ (smooth_lapSphere hu),
    pairing_comm (Z u) 1,he,mean_Z hu,pairing_comm (Z u) (lapSphere u),stress_zero hu,
    pairing_comm u z]
  ring

/-- The Kazdan–Warner identity for the height direction. -/
theorem kazdan_warner (h : Realizes K u) : pairing (areaRatio u) (Z K) = 0 := by
  have hK := h.smooth_target
  have hp := smooth_areaRatio h.1
  have hs : Smooth (K * areaRatio u) := hK.mul hp
  have he : K * areaRatio u = 1 - lapSphere u := by
    ext s
    obtain ⟨c,p,rfl⟩ := chart_covers s
    rw [Pi.sub_apply,Pi.one_apply,← isLap h.1,areaRatio_lap h,sub_sub_cancel,Pi.mul_apply]
  have hz : Z (K * areaRatio u) = areaRatio u * Z K + (2:ℝ) • ((K * areaRatio u) * Z u) := by
    rw [Z_mul hK hp,Z_ratio h.1,mul_smul_comm,← mul_assoc,mul_comm (Z K)]
  have hm := mean_Z hs
  rw [hz] at hm
  have ha : Smooth (areaRatio u * Z K) := hp.mul (smooth_Z hK)
  have hb : Smooth ((K * areaRatio u) * Z u) := hs.mul (smooth_Z h.1)
  have hh : average (areaRatio u * Z K + (2:ℝ) • ((K * areaRatio u) * Z u)) =
      pairing (areaRatio u) (Z K) + 2 * pairing (K * areaRatio u) (Z u) :=
    (average_add ha (hb.scale 2)).trans (congrArg (_ + ·) (average_scale _ _))
  rw [hh,he,mean_Z_weighted h.1] at hm
  linarith

theorem height_energy_pos (hu : Smooth u) :
    0 < pairing (areaRatio u) (Z z) := by
  have hv : Smooth (areaRatio u * Z z) := (smooth_areaRatio hu).mul (smooth_Z smooth_z)
  have hp (p : Plane) : 0 ≤ (areaRatio u * Z z) (chart true p) * area p := by
    rw [Pi.mul_apply,Z_eq smooth_z]
    exact mul_nonneg (mul_nonneg (areaRatio_pos _ _).le (G_nonneg _ _ _)) (area_pos _).le
  have hx : (areaRatio u * Z z) (chart true (1,0)) * area (1,0) ≠ 0 := by
    rw [Pi.mul_apply,Z_eq smooth_z,G_zz, show z (chart true (1,0)) = 0 by norm_num [z,chart,pole,den]]
    exact mul_ne_zero (mul_ne_zero (areaRatio_pos _ _).ne' (by norm_num)) (area_pos _).ne'
  have h := integral_pos_of_integrable_nonneg_nonzero
    ((hv.continuous.comp (continuous_chart true)).mul continuous_area) (surface_integrable hv) hp
    (x := (1,0)) hx
  exact div_pos h total_pos

theorem no_affine_height (a ε : ℝ) (hε : ε ≠ 0) :
    ¬Prescribable (fun s => a + ε * z s) := by
  rintro ⟨u,hu⟩
  have he : Z (fun s => a + ε * z s) = ε • Z z := by
    ext s
    obtain ⟨c,p,rfl⟩ := chart_covers s
    rw [Z_eq ((smooth_const _).add (smooth_z.scale _)),G_add z (smooth_const _) (smooth_z.scale _),
      G_const,G_scale z ε smooth_z,zero_add,Pi.smul_apply,smul_eq_mul,Z_eq smooth_z]
  have h := kazdan_warner hu
  rw [he,pairing_smul] at h
  exact (mul_ne_zero hε (height_energy_pos hu.1).ne') h

theorem affine_height_score (a ε : ℝ) (hε : ε ≠ 0) :
    Tendsto (Spectral.Series.spectralScore (fun s => a + ε * z s)) atTop (𝓝 0) := by
  have hs := (smooth_const a).add (smooth_z.scale ε)
  have hn := mt (prescribable_iff_beta_pos hs).mpr (no_affine_height a ε hε)
  have he := le_antisymm (le_of_not_gt hn) hs.beta_nonneg
  exact he ▸ Spectral.Series.score_tendsto hs

end ProofAtlas.Nirenberg.Height
