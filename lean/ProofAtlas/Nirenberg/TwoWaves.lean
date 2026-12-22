module

public import ProofAtlas.Nirenberg.Masks
public import ProofAtlas.Nirenberg.Correction

/-!
# Two separated Chebyshev waves with affine dependence on a correction

The amplitudes have degree at most 2n. The first wave has frequency N
and the second frequency 4N. Each carries an axis mask of fixed degree.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Surface Filter Topology

variable {K u f w : Sphere → ℝ} {b c C : ℝ} {n N M : ℕ}

def perturb (u : Sphere → ℝ) (N : ℕ) (w : Sphere → ℝ) :=
  (1/(N:ℝ)) • (mask u 16 * w * wave u N)

def firstWave (c : ℝ) (N : ℕ) (w : Sphere → ℝ) :=
  (fun _ => c) + perturb x N w

def twoWaves (c : ℝ) (N : ℕ) (w : Sphere → ℝ) :=
  firstWave c N w + perturb z (4*N) w

theorem const_mem (c : ℝ) (n : ℕ) : (fun _ => c) ∈ space n := by
  have he : (fun _ : Sphere => c) = c • (1 : Sphere → ℝ) := by ext; simp
  rw [he]
  exact (space n).smul_mem _ (one_mem n)

theorem const_curvature (c : ℝ) : curvature (fun _ => c) = (fun _ => c^2) := by
  ext s
  obtain ⟨d,p,rfl⟩ := chart_covers s
  rw [← curvature_chart (smooth_const _)]
  change Q (fun _ => c) p = _
  simp [Q, lap, gradSq]

theorem perturb_mem (hu : Axis u) (N : ℕ) (hw : w ∈ space (2*n)) :
    perturb u N w ∈ space (2*n+32+N) := by
  rw [show 2*n+32+N = 2*16+2*n+N by omega]
  exact (space _).smul_mem _ (mul_mem (mul_mem (hu.mask_mem 16) hw) (hu.wave_mem N))

theorem firstWave_mem (c : ℝ) (N : ℕ) (hw : w ∈ space (2*n)) :
    firstWave c N w ∈ space (2*n+32+N) :=
  (space _).add_mem (const_mem _ _) (perturb_mem axis_x N hw)

theorem twoWaves_mem (c : ℝ) (N : ℕ) (hw : w ∈ space (2*n)) :
    twoWaves c N w ∈ space (2*n+32+4*N) :=
  (space _).add_mem (space_mono (by omega) (firstWave_mem c N hw)) (perturb_mem axis_z (4*N) hw)

theorem twoWaves_affine (a d : Sphere → ℝ) (c : ℝ) (N n : ℕ) :
    ∃ A B, Smooth A ∧ Smooth B ∧ ∀ f, A+B*f = twoWaves c N (amplitude a d n f) := by
  let q := (1/(N:ℝ)) • (mask x 16 * wave x N) +
    (1/((4*N:ℕ):ℝ)) • (mask z 16 * wave z (4*N))
  have hq : Smooth q := (((axis_x.mask_smooth 16).mul (smooth_mem (axis_x.wave_mem N))).scale _).add
    (((axis_z.mask_smooth 16).mul (smooth_mem (axis_z.wave_mem (4*N)))).scale _)
  refine ⟨(fun _ => c) + q * truncation a n, q * truncation d n,
    (smooth_const _).add (hq.mul (smooth_synth n _)), hq.mul (smooth_synth n _), fun f => ?_⟩
  ext s
  simp only [twoWaves,firstWave,perturb,q,amplitude,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  ring

theorem Prepared.perturb_le (h : Prepared K c C n f w) (hu : Axis u) (hN : n ≤ N)
    (hn : 1 ≤ n) (s : Sphere) : |perturb u N w s| ≤ C / (n:ℝ) := by
  have hp := h.pos
  have h₁ := mul_le_mul (mask_le_one hu 16 s) (h.sup s) (abs_nonneg _) zero_le_one
  rw [one_mul] at h₁
  have h₂ := mul_le_mul h₁ (hu.wave_bound N s) (abs_nonneg _) hp.le
  rw [mul_one] at h₂
  simp only [perturb, Pi.smul_apply,smul_eq_mul,Pi.mul_apply,abs_mul]
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/N)]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hp.le (by positivity) (by exact_mod_cast hN)

theorem Prepared.firstWave_bound (h : Prepared K c C n f w) (hn : 1 ≤ n) (hN : n ≤ N) :
    roundNorm (firstWave c N w) ≤ 2*C := by
  have hp := h.pos
  refine roundNorm_of_sup (smooth_mem (firstWave_mem c N h.mem)) (by positivity) (fun s => ?_)
  refine (abs_add_le _ _).trans ?_
  have he := (h.perturb_le axis_x hN hn s).trans
    (div_le_self hp.le (by exact_mod_cast hn : (1:ℝ) ≤ n))
  linarith [h.const]

theorem Prepared.twoWaves_close (h : Prepared K c C n f w) (hn : 1 ≤ n)
    (hN : n ≤ N) (s : Sphere) : |twoWaves c N w s - c| ≤ (2*C)/(n:ℝ) := by
  have he : twoWaves c N w s - c = perturb x N w s + perturb z (4*N) w s := by
    simp only [twoWaves, firstWave, Pi.add_apply]
    ring
  rw [he,two_mul,add_div]
  exact (abs_add_le _ _).trans (add_le_add (h.perturb_le axis_x hN hn s)
    (h.perturb_le axis_z (show n ≤ 4*N by omega) hn s))

theorem Prepared.twoWaves_floor (h : Prepared K c C n f w) (hn : 1 ≤ n)
    (hN : n ≤ N) (hb : b < c) (hl : 2*C/(c-b) ≤ (n:ℝ)) (s : Sphere) :
    b ≤ twoWaves c N w s := by
  have he := neg_le_abs (twoWaves c N w s - c)
  have ha := h.twoWaves_close hn hN s
  have ht : 2*C/(n:ℝ) ≤ c-b := (div_le_iff₀ (by positivity)).mpr
    ((div_le_iff₀' (sub_pos.mpr hb)).mp hl)
  linarith

theorem twoWaves_linear (M : ℕ) (hM : 1 ≤ M) (c C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ K f w, Prepared K c C n f w →
      roundNorm (curvature (twoWaves c (M*n) w)) ≤ B*n := by
  obtain ⟨B,hB,he⟩ := linear_cost (34+4*M) (2*C) c
  refine ⟨B,hB,fun n hn K f w hw =>
    he n _ _ hn ?_ (twoWaves_mem c (M*n) hw.mem)
      (hw.twoWaves_close hn (Nat.le_mul_of_pos_left _ hM))⟩
  rw [Nat.add_mul, Nat.mul_assoc 4]
  omega

end ProofAtlas.Nirenberg.Interpolation
