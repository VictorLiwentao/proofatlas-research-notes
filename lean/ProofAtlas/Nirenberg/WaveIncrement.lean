module

public import ProofAtlas.Nirenberg.WaveCurvature
public import ProofAtlas.Nirenberg.WaveMixed
public import ProofAtlas.Nirenberg.DoubleEstimate

/-! # Uniform bound for the low modes of a single perturbation -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Interpolation

open Harmonic Surface

variable {u a f : Sphere → ℝ} {n m L N : ℕ}

theorem square_est (ha : a ∈ space n) (hN : n+1 ≤ N) :
    roundNorm (a*a) ≤ (N:ℝ) * roundNorm a ^ 2 := by
  rw [sq, ← mul_assoc]
  exact (mul_band ha (smooth_mem ha)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hN)
      (roundNorm_nonneg _)) (roundNorm_nonneg _))

theorem curvature_est (ha : a ∈ space n) (hN : 2*n+1 ≤ N) :
    roundNorm (curvature a) ≤ 4 * (N:ℝ)^3 * roundNorm a ^ 2 := by
  have hs := smooth_mem ha
  have h₂ : Smooth (a*a) := hs.mul hs
  have hl := smooth_lapSphere hs
  have h₃ : Smooth ((2:ℝ) • (a*lapSphere a)) := (hs.mul hl).scale 2
  have h₄ : Smooth ((1/2:ℝ) • lapSphere (a*a)) := (smooth_lapSphere h₂).scale _
  have h₅ : Smooth (a*a + (2:ℝ) • (a*lapSphere a)) := h₂.add h₃
  have hn : n+1 ≤ N := by omega
  have hN₀ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
  have h₂n : ((n+n : ℕ):ℝ)+1 ≤ N := by exact_mod_cast (show n+n+1 ≤ N by omega)
  have hr := roundNorm_nonneg a
  have hb := square_est ha hn
  have hxl : roundNorm (lapSphere (a*a)) ≤ (N:ℝ)^3 * roundNorm a ^ 2 := by
    apply (lap_band (mul_mem ha ha)).trans
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) h₂n 2) hb
      (roundNorm_nonneg _) (sq_nonneg _)).trans
    exact le_of_eq (by ring)
  have hx : roundNorm (a*lapSphere a) ≤ (N:ℝ)^3 * roundNorm a ^ 2 := by
    apply (mul_band ha hl).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hn' hr)
      ((lap_band ha).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hn' 2) hr)) (roundNorm_nonneg _)
      (by positivity)).trans
    exact le_of_eq (by ring)
  have h0 : roundNorm (a*a) ≤ (N:ℝ)^3 * roundNorm a ^ 2 :=
    hb.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hN₀ (by decide)) (sq_nonneg _))
  apply (roundNorm_sub h₅ h₄).trans
  apply (add_le_add (roundNorm_add h₂ h₃) le_rfl).trans
  rw [roundNorm_smul,roundNorm_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith [roundNorm_nonneg (a*a)]

theorem Axis.ampMain_mem (hu : Axis u) (ha : a ∈ space n) :
    ampMain u a ∈ space (32+2*n) := by
  have hs : a*a ∈ space (2*n) := by rw [two_mul]; exact mul_mem ha ha
  exact mul_mem (m := 32) (n := 2*n) (hu.mask_mem 16) ((space _).sub_mem
    (curvature_mem ha) ((space _).smul_mem _ hs))

theorem Axis.ampAux_mem (hu : Axis u) (ha : a ∈ space n) :
    ampAux u a ∈ space (30+2*n) := by
  rw [two_mul]
  exact mul_mem (m := 30) (n := n+n) (hu.mask_mem 15) (mul_mem ha ha)

theorem Axis.ampMain_le (hu : Axis u) (ha : a ∈ space n) (hN : 2*n+1 ≤ N) :
    roundNorm (ampMain u a) ≤ 36 * (N:ℝ)^3 * roundNorm a ^ 2 := by
  have hs := smooth_mem ha
  have h₁ := smooth_curvature hs
  have h₂ : Smooth ((32:ℝ) • (a*a)) := (hs.mul hs).scale _
  have h₃ : Smooth (curvature a - (32:ℝ) • (a*a)) := h₁.sub h₂
  apply (roundNorm_mul (hu.mask_smooth 16) h₃ zero_le_one (hu.mask_bound 16)).trans
  rw [one_mul]
  apply (roundNorm_sub h₁ h₂).trans
  rw [roundNorm_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 32)]
  have hN₀ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have h : roundNorm (a*a) ≤ (N:ℝ)^3 * roundNorm a ^ 2 :=
    (square_est ha (show n+1 ≤ N by omega)).trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hN₀ (by decide)) (sq_nonneg _))
  linarith [curvature_est ha hN]

theorem Axis.ampAux_le (hu : Axis u) (ha : a ∈ space n) (hN : n+1 ≤ N) :
    roundNorm (ampAux u a) ≤ (N:ℝ) * roundNorm a ^ 2 := by
  apply (roundNorm_mul (hu.mask_smooth 15) (smooth_mem (mul_mem ha ha))
    zero_le_one (hu.mask_bound 15)).trans
  rw [one_mul]
  exact square_est ha hN


theorem Axis.wave_gain (hu : Axis u) (hf : f ∈ space m) (hN : m+33 ≤ N) :
    |pairing (mask u 16 * wave u (2*N)) f| ≤ 5000^16 / (N:ℝ)^5 * roundNorm f := by
  apply (hu.wave_low (by decide : 16 ≤ 16) hf (show 2*(m+2*16+1) ≤ 2*N by omega)).trans
  apply mul_le_mul_of_nonneg_right _ (roundNorm_nonneg _)
  rw [div_pow,Nat.cast_mul,Nat.cast_ofNat]
  have h₀ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact (pow_le_pow_right₀ h₀ (by decide : 5 ≤ 16)).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem Axis.pairing_ripple (hu : Axis u) (ha : a ∈ space n) (hf : f ∈ space L) (hn : 0 < N) :
    pairing (ripple u a N) f =
      1/(2*(N:ℝ)^2) * pairing (mask u 16 * wave u (2*N)) (ampMain u a * f) +
      1/(4*(N:ℝ)^2) * pairing (mask u 16 * wave u (2*N)) (dropAxis u 16 (ampAux u a * f)) := by
  let p := mask u 16 * wave u (2*N)
  let q := u * mask u 17 * waveD u (2*N)
  have hp : Smooth p := (hu.mask_smooth _).mul (smooth_mem (hu.wave_mem _))
  have hd : Smooth (waveD u (2*N)) := smooth_peval hu.smooth _
  have hq : Smooth q := (hu.smooth.mul (hu.mask_smooth _)).mul hd
  have h₁ := smooth_mem (hu.ampMain_mem ha)
  have h₂ := smooth_mem (hu.ampAux_mem ha)
  have hp' : Smooth ((1/(2*(N:ℝ)^2)) • (p * ampMain u a)) := (hp.mul h₁).scale _
  have hq' : Smooth ((1/(4*(N:ℝ)^2)) • (q * ampAux u a)) := (hq.mul h₂).scale _
  rw [hu.ripple_eq (smooth_mem ha) hn, pairing_comm, pairing_sub (smooth_mem hf) hp' hq',
    pairing_smul, pairing_smul, pairing_comm f (p * ampMain u a),
    pairing_comm f (q * ampAux u a),pairing_move p,pairing_move q]
  unfold p q
  rw [hu.derivative_transfer (2*N) 16 (show Smooth (ampAux u a * f) from h₂.mul (smooth_mem hf))]
  ring

theorem Axis.abs_ripple (hu : Axis u) (ha : a ∈ space n) (hf : f ∈ space L)
    (hN : 2*n+L+160 ≤ N) :
    |pairing (ripple u a N) f| ≤
      30*5000^16 * roundNorm a ^ 2 / (N:ℝ)^3 * roundNorm f := by
  have h₀ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : 0 < N := by omega
  have hr := roundNorm_nonneg a
  have hs := roundNorm_nonneg f
  have hl : (L:ℝ)+1 ≤ N := by exact_mod_cast (show L+1 ≤ N by omega)
  have h₁ := hu.ampMain_mem ha
  have h₂ := hu.ampAux_mem ha
  have h₃ := hu.drop_mem 16 (mul_mem h₂ hf)
  have hM : roundNorm (ampMain u a * f) ≤
      36*(N:ℝ)^4 * roundNorm a ^ 2 * roundNorm f := by
    rw [mul_comm (ampMain _ _)]
    apply (mul_band hf (smooth_mem h₁)).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hl hs)
      (hu.ampMain_le ha (show 2*n+1 ≤ N by omega)) (roundNorm_nonneg _)
      (by positivity)).trans
    exact le_of_eq (by ring)
  have hX : roundNorm (ampAux u a * f) ≤
      (N:ℝ)^2 * roundNorm a ^ 2 * roundNorm f := by
    rw [mul_comm (ampAux _ _)]
    apply (mul_band hf (smooth_mem h₂)).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hl hs)
      (hu.ampAux_le ha (show n+1 ≤ N by omega)) (roundNorm_nonneg _)
      (by positivity)).trans
    exact le_of_eq (by ring)
  have hD : roundNorm (dropAxis u 16 (ampAux u a * f)) ≤
      37*(N:ℝ)^4 * roundNorm a ^ 2 * roundNorm f := by
    have he : ((30+2*n+L : ℕ):ℝ)+1 ≤ N := by
      exact_mod_cast (show 30+2*n+L+1 ≤ N by omega)
    apply (hu.drop_bound (by decide : 16 ≤ 16) (mul_mem h₂ hf)).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 37))
      hX (roundNorm_nonneg _) (by positivity)).trans
    calc
      _ = 37*(N:ℝ)^3 * roundNorm a ^ 2 * roundNorm f := by ring
      _ ≤ _ := by gcongr; norm_num
  have h₄ := (hu.wave_gain (mul_mem h₁ hf) (show 32+2*n+L+33 ≤ N by omega)).trans
    (mul_le_mul_of_nonneg_left hM (by positivity))
  have h₅ := (hu.wave_gain h₃ (show 30+2*n+L+2+33 ≤ N by omega)).trans
    (mul_le_mul_of_nonneg_left hD (by positivity))
  rw [hu.pairing_ripple ha hf hn]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (1/(4*(N:ℝ)^2)),
    abs_of_nonneg (by positivity : 0 ≤ 1/(2*(N:ℝ)^2)),
    abs_of_nonneg (by positivity : 0 ≤ 1/(4*(N:ℝ)^2))]
  apply (add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 1/(2*(N:ℝ)^2)))
    (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 1/(4*(N:ℝ)^2)))).trans
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (roundNorm a)) hs]


theorem increment {v : Sphere → ℝ} (hu : Axis u) (hv : v ∈ space m) (ha : a ∈ space n)
    (hN : 2*(m+2*n+L+160) ≤ N) :
    ‖low L (defect u N v a - (1/(2*(N:ℝ)^2)) • curvature (mask u 16*a))‖ ≤
      (100*5000^16 : ℝ) * (roundNorm v + roundNorm a) * roundNorm a / (N:ℝ)^3 := by
  have hs := smooth_mem hv
  have ht : Smooth (mask u 16*a) := (hu.mask_smooth 16).mul (smooth_mem ha)
  have hq : Smooth (perturb u N a) := (ht.mul (smooth_mem (hu.wave_mem N))).scale _
  have hw : Smooth (curvature (v + perturb u N a) - curvature v - curvature (perturb u N a)) :=
    ((smooth_curvature (hs.add hq)).sub (smooth_curvature hs)).sub (smooth_curvature hq)
  have hr : Smooth (ripple u a N) := ((smooth_curvature hq).add (ht.mul ht)).sub
    ((smooth_curvature ht).scale _)
  have he : defect u N v a - (1/(2*(N:ℝ)^2)) • curvature (mask u 16*a) =
      (curvature (v + perturb u N a) - curvature v - curvature (perturb u N a)) +
        ripple u a N := by
    unfold defect ripple
    abel
  rw [he,low_add hw hr]
  apply (norm_add_le _ _).trans
  have hb : ‖low L (ripple u a N)‖ ≤ 30*5000^16 * roundNorm a ^ 2 / (N:ℝ)^3 :=
    norm_low_duality hr (by positivity) fun _ hf => hu.abs_ripple ha hf (by omega)
  apply (add_le_add (mixed_wave hu hv ha hN) hb).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [mul_nonneg (roundNorm_nonneg v) (roundNorm_nonneg a),sq_nonneg (roundNorm a)]

end ProofAtlas.Nirenberg.Interpolation
