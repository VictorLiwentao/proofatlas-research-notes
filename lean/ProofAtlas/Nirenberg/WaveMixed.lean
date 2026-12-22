module

public import ProofAtlas.Nirenberg.TwoWaves
public import ProofAtlas.Nirenberg.WaveResolvent

/-!
# Low modes of a mixed curvature term

Moving both Laplacians off the wave by Green's identity leaves a low
polynomial test. The weighted resolvent gains sixteen inverse powers of
the frequency, while the cost of this test is only four powers.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation
open Surface Harmonic Harmonic.Sobolev

variable {u v w f g a : Sphere → ℝ} {m n L N : ℕ}

def mixedTest (v f : Sphere → ℝ) :=
  (2:ℝ) • (v*f) + (2:ℝ) • lapSphere (v*f) + (2:ℝ) • (lapSphere v * f) - v * lapSphere f

theorem mixedTest_mem (hv : v ∈ space m) (hf : f ∈ space L) : mixedTest v f ∈ space (m+L) :=
  (space _).sub_mem ((space _).add_mem ((space _).add_mem ((space _).smul_mem _ (mul_mem hv hf))
    ((space _).smul_mem _ (lap_mem' (mul_mem hv hf))))
    ((space _).smul_mem _ (mul_mem (lap_mem' hv) hf))) (mul_mem hv (lap_mem' hf))

theorem mixed_curvature (hv : Smooth v) (hw : Smooth w) :
    curvature (v+w) - curvature v - curvature w =
      (2:ℝ) • (v*w) + (2:ℝ) • (v * lapSphere w) + (2:ℝ) • (w * lapSphere v) - lapSphere (v*w) := by
  have hs : Smooth (v*v) := hv.mul hv
  have ht : Smooth (w*w) := hw.mul hw
  have hu : Smooth (v*w) := hv.mul hw
  have hz : Smooth ((2:ℝ) • (v*w)) := hu.scale _
  have ha : Smooth (v*v + w*w) := hs.add ht
  have he : (v+w)*(v+w) = v*v + w*w + (2:ℝ) • (v*w) := by
    ext s
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold curvature
  rw [he,lap_add hv hw,lap_add ha hz,lap_add hs ht,lap_smul _ hu]
  ext s
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem pairing_mixed (hv : Smooth v) (hw : Smooth w) (hf : Smooth f) :
    pairing (curvature (v+w) - curvature v - curvature w) f = pairing w (mixedTest v f) := by
  rw [mixed_curvature hv hw, pairing_comm]
  have pair4 (p a b c d : Sphere → ℝ) (hp : Smooth p)
      (ha : Smooth a) (hb : Smooth b) (hc : Smooth c) (hd : Smooth d) :
      pairing p ((2:ℝ) • a + (2:ℝ) • b + (2:ℝ) • c - d) =
        2 * pairing p a + 2 * pairing p b + 2 * pairing p c - pairing p d := by
    have ha' : Smooth ((2:ℝ) • a) := ha.scale _
    have hb' : Smooth ((2:ℝ) • b) := hb.scale _
    have hc' : Smooth ((2:ℝ) • c) := hc.scale _
    have hs : Smooth ((2:ℝ) • a + (2:ℝ) • b) := ha'.add hb'
    have ht : Smooth ((2:ℝ) • a + (2:ℝ) • b + (2:ℝ) • c) := hs.add hc'
    rw [pairing_sub hp ht hd,pairing_add hp hs hc',pairing_add hp ha' hb',pairing_smul,
      pairing_smul,pairing_smul]
  have hvw : Smooth (v*w) := hv.mul hw
  have hvf : Smooth (v*f) := hv.mul hf
  rw [mixedTest,pair4 f (v*w) (v*lapSphere w) (w*lapSphere v) (lapSphere (v*w)) hf hvw (hv.mul (smooth_lapSphere hw))
      (hw.mul (smooth_lapSphere hv)) (smooth_lapSphere hvw),
    pair4 w (v*f) (lapSphere (v*f)) (lapSphere v*f) (v*lapSphere f) hw hvf (smooth_lapSphere hvf) ((smooth_lapSphere hv).mul hf)
      (hv.mul (smooth_lapSphere hf))]
  rw [← lap_pairing hf hvw, ← lap_pairing hw hvf, ← pairing_move f v, ← pairing_move f v,
    ← pairing_move f w, ← pairing_move w v, ← pairing_move w (lapSphere v), ← pairing_move w v]
  simp only [pairing, Pi.mul_apply]
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem mixedTest_bound (hv : v ∈ space m) (hf : f ∈ space L) (hn : m+L+1 ≤ N) :
    roundNorm (mixedTest v f) ≤ 7 * (N:ℝ)^3 * roundNorm v * roundNorm f := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hm : (m:ℝ)+1 ≤ N := by exact_mod_cast (show m+1 ≤ N by omega)
  have hl : (L:ℝ)+1 ≤ N := by exact_mod_cast (show L+1 ≤ N by omega)
  have hu : ((m+L:ℕ):ℝ)+1 ≤ N := by exact_mod_cast hn
  have h₀ := roundNorm_nonneg v
  have h₁ := roundNorm_nonneg f
  let B := (N:ℝ)^3 * roundNorm v * roundNorm f
  have ha : roundNorm (v*f) ≤ B := by
    refine (mul_band hv (smooth_mem hf)).trans ?_
    unfold B
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hm.trans (le_self_pow₀ hN (by decide : 3 ≠ 0))) h₀) h₁
  have hb : roundNorm (lapSphere (v*f)) ≤ B := by
    refine (lap_band (mul_mem hv hf)).trans ((mul_le_mul_of_nonneg_left
      (mul_band hv (smooth_mem hf)) (sq_nonneg _)).trans ?_)
    calc
      _ ≤ (N:ℝ)^2 * (N * roundNorm v * roundNorm f) := by gcongr
      _ = B := by unfold B; ring
  have hc : roundNorm (lapSphere v * f) ≤ B := by
    rw [mul_comm]
    refine (mul_band hf (smooth_lapSphere (smooth_mem hv))).trans
      ((mul_le_mul_of_nonneg_left (lap_band hv) (by positivity)).trans ?_)
    calc
      _ ≤ ((N:ℝ)*roundNorm f) * ((N:ℝ)^2 * roundNorm v) := by gcongr
      _ = B := by unfold B; ring
  have hd : roundNorm (v * lapSphere f) ≤ B := by
    refine (mul_band hv (smooth_lapSphere (smooth_mem hf))).trans
      ((mul_le_mul_of_nonneg_left (lap_band hf) (by positivity)).trans ?_)
    calc
      _ ≤ ((N:ℝ)*roundNorm v) * ((N:ℝ)^2 * roundNorm f) := by gcongr
      _ = B := by unfold B; ring
  have ha' : Smooth ((2:ℝ) • (v*f)) := (smooth_mem (mul_mem hv hf)).scale _
  have hb' : Smooth ((2:ℝ) • lapSphere (v*f)) := (smooth_lapSphere (smooth_mem (mul_mem hv hf))).scale _
  have hc' : Smooth ((2:ℝ) • (lapSphere v*f)) := (smooth_mem (mul_mem (lap_mem' hv) hf)).scale _
  have hd' : Smooth (v*lapSphere f) := smooth_mem (mul_mem hv (lap_mem' hf))
  have hs : Smooth ((2:ℝ) • (v*f) + (2:ℝ) • lapSphere (v*f)) := ha'.add hb'
  have ht : Smooth ((2:ℝ) • (v*f) + (2:ℝ) • lapSphere (v*f) + (2:ℝ) • (lapSphere v*f)) :=
    hs.add hc'
  have h := (roundNorm_sub ht hd').trans (add_le_add
    ((roundNorm_add hs hc').trans (add_le_add (roundNorm_add ha' hb') le_rfl)) hd)
  simp only [roundNorm_smul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  unfold B at *
  unfold mixedTest
  linarith

private theorem rescale {t a v f : ℝ} (ht : 1 ≤ t) (ha : 0 ≤ a) (hv : 0 ≤ v) (hf : 0 ≤ f) :
    (1/t) * ((5000/t)^16 * (t*a * (7*t^3*v*f))) ≤
      10*5000^16 * v * a / t^3 * f := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  calc
    _ = 7*5000^16 * v * a / t^13 * f := by field_simp
    _ ≤ _ := by gcongr <;> norm_num

theorem mixed_wave (hu : Axis u) (hv : v ∈ space m) (ha : a ∈ space n)
    (hN : 2*(m+2*n+L+160) ≤ N) :
    ‖low L (curvature (v + perturb u N a) - curvature v - curvature (perturb u N a))‖ ≤
      (10*5000^16 : ℝ) * roundNorm v * roundNorm a / (N:ℝ)^3 := by
  have hw : Smooth (perturb u N a) :=
    (((hu.mask_smooth 16).mul (smooth_mem ha)).mul (smooth_mem (hu.wave_mem N))).scale _
  have hv' := smooth_mem hv
  have hs : Smooth (curvature (v + perturb u N a) - curvature v - curvature (perturb u N a)) :=
    ((smooth_curvature (hv'.add hw)).sub (smooth_curvature hv')).sub (smooth_curvature hw)
  have h₀ := roundNorm_nonneg a
  have h₁ := roundNorm_nonneg v
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine norm_low_duality hs (by positivity) (fun f hf => ?_)
  have hm := mixedTest_mem hv hf
  have h₂ := roundNorm_nonneg f
  have hp : a * mixedTest v f ∈ space (n+(m+L)) := mul_mem ha hm
  have ht := hu.wave_low (r := 16) (by decide) hp (N := N) (by omega)
  have h₃ : (n:ℝ)+1 ≤ N := by exact_mod_cast (show n+1 ≤ N by omega)
  have hb := (mul_band ha (smooth_mem hm)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right h₃ h₀) (mixedTest_bound hv hf (N := N) (by omega))
    (roundNorm_nonneg _) (by positivity))
  have e : pairing (perturb u N a) (mixedTest v f) =
      (1/N) * pairing (mask u 16 * wave u N) (a * mixedTest v f) := by
    rw [perturb,pairing_comm,pairing_smul,pairing_comm,← pairing_move]
    congr 2
    ring
  rw [pairing_mixed hv' hw (smooth_mem hf),e,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/N)]
  exact (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
    (by positivity)).trans (rescale hn h₀ h₁ h₂)

end ProofAtlas.Nirenberg.Interpolation
