module

public import ProofAtlas.Nirenberg.Spatial

/-! # Rotating the normalized area integral and the truncated harmonic basis -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic.Spatial

open Surface Spectral Spectral.Series MeasureTheory

variable (U : Orthogonal) {n : ℕ} {f g : Sphere → ℝ}

theorem eigen_block {i j : Mode} (h : eigen i ≠ eigen j) :
    coefficient (Yhat i ∘ rotate U) j = 0 :=
  eigenfunction_orthogonality (smooth_Yhat j) (smooth_pull_Yhat U i)
    (lap_Yhat j true) (lap_pull_Yhat U i true) (Ne.symm h)

theorem mean_Yhat (i : Mode) :
    pairing 1 (Yhat i ∘ rotate U) = pairing 1 (Yhat i) := by
  by_cases h : i.1 = 0
  · have he : i = ⟨0,0⟩ := by
      rcases i with ⟨m,j⟩
      change m = 0 at h
      subst m
      rw [show j = 0 by ext; omega]
    rw [he,Yhat_zero]
    rfl
  have he := (eigen_strict (i := ⟨0,0⟩) (j := i) (Nat.pos_of_ne_zero h)).ne
  change pairing (fun _ => 1) _ = pairing (fun _ => 1) _
  rw [← Yhat_zero,eigenfunction_orthogonality (smooth_Yhat _) (smooth_pull_Yhat U i)
      (lap_Yhat _ true) (lap_pull_Yhat U i true) he,
    eigenfunction_orthogonality (smooth_Yhat _) (smooth_Yhat i)
      (lap_Yhat _ true) (lap_Yhat i true) he]

theorem mean_poly (hf : f ∈ space n) :
    pairing 1 (f ∘ rotate U) = pairing 1 f := by
  obtain ⟨a,rfl⟩ := (mem_space_iff_synth _ _).mp hf
  have h : synth n a ∘ rotate U = ∑ i ∈ modes n, a i • (Yhat i ∘ rotate U) := by
    ext s
    simp [synth,Finset.sum_apply]
  rw [h, synth, pairing_sum (show Smooth (1 : Sphere → ℝ) from smooth_const 1) _ (fun i => show Smooth
      (a i • (Yhat i ∘ rotate U)) from (smooth_pull_Yhat U i).scale _),
    pairing_sum (show Smooth (1 : Sphere → ℝ) from smooth_const 1) _ (fun i => show Smooth (a i • Yhat i) from
      (smooth_Yhat i).scale _)]
  exact Finset.sum_congr rfl fun i _ => by rw [pairing_smul,pairing_smul,mean_Yhat]

private theorem mean_error (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (h : ∀ s, |f s - g s| < ε) : |pairing 1 f - pairing 1 g| ≤ ε := by
  have hc : Continuous (1 : Sphere → ℝ) := continuous_const
  rw [← continuous_pairing_sub hc hf hg]
  exact continuous_pairing_le hc (hf.sub hg) fun s => by simpa using (h s).le

theorem mean_pull (hf : Continuous f) :
    pairing 1 (f ∘ rotate U) = pairing 1 f := by
  by_contra h
  have hε := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,g,hg,ha⟩ := uniform_density hf (show
    0 < |pairing 1 (f ∘ rotate U) - pairing 1 f|/3 by positivity)
  have h₁ := mean_error (hf.comp (continuous_rotate U)) (smooth_mem (pull_mem U hg)).continuous
    (fun s => ha (rotate U s))
  rw [mean_poly U hg] at h₁
  have h₂ := mean_error hf (smooth_mem hg).continuous ha
  rw [abs_sub_comm] at h₂
  linarith only [hε,h₁,h₂,abs_sub_le (pairing 1 (f ∘ rotate U)) (pairing 1 g) (pairing 1 f)]

theorem pairing_pull (hf : Continuous f) (hg : Continuous g) :
    pairing (f ∘ rotate U) (g ∘ rotate U) = pairing f g := by
  simpa only [pairing, Function.comp_apply,Pi.one_apply,Pi.mul_apply,one_mul] using mean_pull U (hf.mul hg)

theorem pairing_finite (hf : f ∈ space n) (hg : Continuous g) :
    pairing f g = ∑ j : Coherent.Mode n, coefficient f (incl j) * coefficient g (incl j) := by
  rw [sum_modes (fun i => coefficient f i * coefficient g i)]
  have hh : pairing g (synth n (coefficient f)) = pairing f g := by
    rw [synth_coefficient hf, pairing_comm]
  rw [← hh,synth]
  have he (i : Mode) : Integrable (fun p => g (chart true p) *
      (coefficient f i • Yhat i) (chart true p) * area p) :=
    continuous_integrable (hg.mul ((smooth_Yhat i).scale (coefficient f i)).continuous)
  calc
    _ = ∑ i ∈ modes n, pairing g (coefficient f i • Yhat i) := by
      unfold pairing Surface.average
      simp only [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
      rw [integral_finsetSum _ (fun i _ => he i), Finset.sum_div]
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [pairing_smul,pairing_comm]; rfl

def action (n : ℕ) : Matrix.unitaryGroup (Coherent.Mode n) ℝ := by
  refine ⟨Matrix.of fun i j => coefficient (Yhat (incl i) ∘ rotate U) (incl j), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    star_trivial,Matrix.of_apply,Matrix.one_apply]
  have hm : Yhat (incl i) ∈ space n := Yhat_mem _ (mem_modes.mp (incl_mem i))
  rw [← pairing_finite (pull_mem U hm) (smooth_pull_Yhat U (incl j)).continuous,
    pairing_pull U (smooth_Yhat _).continuous (smooth_Yhat _).continuous,pairing_Yhat]
  simp only [incl_injective.eq_iff]

theorem action_pairing (n : ℕ) (i : Coherent.Mode n) (hf : Continuous f) :
    Rebase.changeBasis (action U n) (fun j => pairing (Yhat (incl j)) f) i =
      pairing (Yhat (incl i) ∘ rotate U) f := by
  have hm : Yhat (incl i) ∈ space n := Yhat_mem _ (mem_modes.mp (incl_mem i))
  exact (pairing_finite (pull_mem U hm) hf).symm

theorem action_block (n : ℕ) : Rebase.Block (action U n) (eigen ∘ incl) :=
  fun _ _ h => by_contra fun he => h (eigen_block U he)

theorem action_zero (n : ℕ) (i : Coherent.Mode n) :
    (action U n).val i ⟨0,0⟩ = if i = ⟨0,0⟩ then 1 else 0 := by
  let j : Coherent.Mode n := ⟨0,0⟩
  change pairing (Yhat ⟨0,0⟩) (Yhat (incl i) ∘ rotate U) = _
  rw [Yhat_zero]
  change pairing 1 (Yhat (incl i) ∘ rotate U) = _
  rw [mean_Yhat]
  change pairing (fun _ => 1) (Yhat (incl i)) = _
  rw [← Yhat_zero, pairing_comm]
  change pairing (Yhat (incl i)) (Yhat (incl j)) = _
  simp only [pairing_Yhat,incl_injective.eq_iff]
  rfl

end ProofAtlas.Nirenberg.Harmonic.Spatial
