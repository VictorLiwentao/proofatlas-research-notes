module

public import ProofAtlas.Nirenberg.Low

/-!
# Linear cost of narrow oscillations

If |v−c| ≤ C/L and v has degree ≤ D L, then Δv and Δ(v²) are O(L)
in L². The constants disappear under the Laplacian. This yields the
required curvature bound directly from the polarized formula.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Harmonic.Sobolev Surface

variable {f : Sphere → ℝ} {L m D : ℕ} {C c : ℝ}

theorem roundNorm_lap_band (hf : f ∈ space m) :
    roundNorm (lapSphere f) ≤ (m:ℝ)*(m+1)*roundNorm f := by
  apply (sq_le_sq₀ (roundNorm_nonneg _) (mul_nonneg (by positivity) (roundNorm_nonneg _))).mp
  rw [← norm_low_eq (lap_mem' hf), ← norm_low_eq hf, mul_pow, norm_low_sq, norm_low_sq,
    lapSphere_coeff (smooth_mem hf), Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [lapCoeffs, mul_pow, neg_sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by unfold eigen; positivity) _ 2
  have h : (i.1:ℝ) ≤ m := by exact_mod_cast mem_modes.mp hi
  unfold eigen
  gcongr

theorem roundNorm_of_sup (hf : Smooth f) (hC : 0 ≤ C) (h : ∀ s, |f s| ≤ C) :
    roundNorm f ≤ C :=
  (sq_le_sq₀ (roundNorm_nonneg _) hC).mp ((roundNorm_sq _).trans_le (pairing_upper hf h))

theorem lap_linear (hL : 1 ≤ L) (hm : m ≤ D*L) (hf : f ∈ space m) (hC : 0 ≤ C)
    (h : ∀ s, |f s - c| ≤ C/(L:ℝ)) :
    roundNorm (lapSphere f) ≤ (D:ℝ)*(D+1)*C * L := by
  let g := f - fun _ : Sphere => c
  have hg : g ∈ space m := (space m).sub_mem hf (by
    rw [show (fun _ : Sphere => c) = c • (1 : Sphere → ℝ) from by ext; simp]
    exact (space m).smul_mem c (one_mem m))
  have he : lapSphere g = lapSphere f := by
    refine (isLap (smooth_mem hg)).unique (fun b p => ?_)
    rw [← isLap (smooth_mem hf) b p]
    change ProofAtlas.Nirenberg.L (fun s => f s - c) b p = _
    rw [L_sub (smooth_mem hf) (smooth_const _), L_const, sub_zero]
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0:ℝ) < L := by linarith
  have hm' : (m:ℝ) ≤ D*(L:ℝ) := by exact_mod_cast hm
  rw [← he]
  refine (roundNorm_lap_band hg).trans ?_
  calc
    _ ≤ ((D:ℝ)*L)*((D+1:ℝ)*L)*(C/(L:ℝ)) :=
      mul_le_mul (mul_le_mul hm' (by linarith) (by positivity) (by positivity))
        (roundNorm_of_sup (smooth_mem hg) (by positivity) h)
        (roundNorm_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem curvature_norm (hf : Smooth f) {A : ℝ} (ha : 0 ≤ A) (h : ∀ s, |f s| ≤ A) :
    roundNorm (curvature f) ≤ A^2 + 2 * (A * roundNorm (lapSphere f)) +
      1/2 * roundNorm (lapSphere (f*f)) := by
  have hf₂ : Smooth (f*f) := hf.mul hf
  have hs : Smooth ((2:ℝ) • (f*lapSphere f)) := (hf.mul (smooth_lapSphere hf)).scale _
  have ht : Smooth ((1/2:ℝ) • lapSphere (f*f)) := (smooth_lapSphere hf₂).scale _
  refine (roundNorm_sub (hf₂.add hs) ht).trans ?_
  refine (add_le_add (roundNorm_add hf₂ hs) le_rfl).trans ?_
  rw [roundNorm_smul,roundNorm_smul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left
    (roundNorm_mul hf (smooth_lapSphere hf) ha h) (by norm_num))) le_rfl
  rw [sq]
  exact (roundNorm_mul hf hf ha h).trans
    (mul_le_mul_of_nonneg_left (roundNorm_of_sup hf ha h) ha)

theorem linear_cost (D : ℕ) (C c : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (L m : ℕ) (v : Sphere → ℝ), 1 ≤ L → m ≤ D*L → v ∈ space m →
      (∀ s, |v s - c| ≤ C/(L:ℝ)) → roundNorm (curvature v) ≤ B * L := by
  let A := |c| + |C|
  have ha : 0 ≤ A := by unfold A; positivity
  let M := D+D
  refine ⟨1 + A^2 + 2 * (A * ((D:ℝ)*(D+1)*|C|)) +
    1/2 * ((M:ℝ)*(M+1)*(|C| * (A+|c|))), by positivity, ?_⟩
  intro L m v hL hm hv h
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h' (s) : |v s - c| ≤ |C|/(L:ℝ) := (h s).trans
    (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  have h₁ (s) : |v s| ≤ A := calc
    _ = |c + (v s - c)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans
      (add_le_add le_rfl ((h' s).trans (div_le_self (abs_nonneg _) hL')))
  have h₂ (s) : |(v*v) s - c*c| ≤ |C| * (A+|c|)/(L:ℝ) := by
    rw [Pi.mul_apply, show v s*v s-c*c = (v s-c)*(v s+c) by ring, abs_mul, mul_div_right_comm]
    exact mul_le_mul (h' s) ((abs_add_le _ _).trans (add_le_add (h₁ s) le_rfl))
      (abs_nonneg _) (by positivity)
  have hm' : m+m ≤ M*L := by rw [show M = _ from rfl, add_mul]; exact Nat.add_le_add hm hm
  have hv₁ := lap_linear hL hm hv (abs_nonneg _) h'
  have hv₂ := lap_linear hL hm' (mul_mem hv hv) (by positivity) h₂
  refine (curvature_norm (smooth_mem hv) ha h₁).trans ?_
  linarith [mul_le_mul_of_nonneg_left hv₁ ha, mul_le_mul_of_nonneg_left hL' (sq_nonneg A)]

end ProofAtlas.Nirenberg.Interpolation
