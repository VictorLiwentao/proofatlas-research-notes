module

public import ProofAtlas.Nirenberg.SpatialInvariance
public import ProofAtlas.Nirenberg.Main
public import ProofAtlas.Nirenberg.Oscillation

/-! # Equivariance of the smooth geometric problem -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic.Spatial

open scoped Matrix
open Surface Spectral Spectral.Series Sobolev Filter Topology

variable (U : Orthogonal) {K f : Sphere → ℝ}

theorem rotate_inverse (s : Sphere) : rotate U (rotate (star U) s) = s := by
  have h : ∀ i, row U i (rotate (star U) s) = Exact.coord3 i s := by
    intro i
    have h₁ : (fun j => Exact.coord3 j (rotate (star U) s)) =
        (star U.val) *ᵥ (fun j => Exact.coord3 j s) := by
      funext j
      rw [← Function.comp_apply (f := Exact.coord3 j),pull_coord]
      rfl
    rw [row, h₁]
    change (U.val *ᵥ (star U.val *ᵥ fun j => Exact.coord3 j s)) i = _
    rw [Matrix.mulVec_mulVec,Matrix.mem_unitaryGroup_iff.mp U.property,Matrix.one_mulVec]
  exact Subtype.ext (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))

theorem eval_action (n : ℕ) (s : Sphere) :
    Rebase.changeBasis (action U n) (fun j => Yhat (incl j) s) =
      fun i => Yhat (incl i) (rotate U s) := by
  funext i
  let g := Yhat (incl i) ∘ rotate U
  change (∑ j : Coherent.Mode n, coefficient g (incl j) * Yhat (incl j) s) = g s
  rw [sum_modes (fun j => coefficient g j * Yhat j s)]
  have hg : g ∈ space n := pull_mem U (Yhat_mem _ (mem_modes.mp (incl_mem i)))
  simpa only [synth,Finset.sum_apply, Pi.smul_apply,smul_eq_mul] using congrFun (synth_coefficient hg) s

theorem synth_at (n : ℕ) (a : Coeff) (s : Sphere) :
    synth n a s = ∑ i : Coherent.Mode n, (a ∘ incl) i * Yhat (incl i) s := by
  simp only [Function.comp_apply]
  rw [sum_modes (fun i => a i * Yhat i s)]
  simp only [synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem truncation_pull (hf : Continuous f) (n : ℕ) (s : Sphere) :
    truncation (f ∘ rotate U) n s = truncation f n (rotate U s) := by
  have h := Rebase.basis_dot (action U n) (coefficient (f ∘ rotate U) ∘ incl)
    (fun i => Yhat (incl i) s)
  rw [target_action U hf,eval_action U] at h
  rw [truncation,truncation,synth_at,synth_at]
  exact h.symm

theorem orders_pull (hf : Continuous f) (n k : ℕ) :
    ∑ i ∈ modes n, weight i ^ k * coefficient (f ∘ rotate U) i ^ 2 =
      ∑ i ∈ modes n, weight i ^ k * coefficient f i ^ 2 := by
  let a : Coherent.Mode n → ℝ := coefficient (f ∘ rotate U) ∘ incl
  let e := eigen ∘ (incl (n := n))
  have h := Rebase.basis_dot (action U n) (fun j => ((1+e j)^k) • a j) a
  have he (i) : Rebase.changeBasis (action U n) (fun j => ((1+e j)^k) • a j) i =
      (1+e i)^k • Rebase.changeBasis (action U n) a i :=
    ((action_block U n).smul (fun r => (1+r)^k) a i).symm
  simp_rw [he] at h
  unfold a at h
  rw [target_action U hf] at h
  rw [← sum_modes (n := n) (fun i => weight i ^ k * coefficient (f ∘ rotate U) i ^ 2),
    ← sum_modes (n := n) (fun i => weight i ^ k * coefficient f i ^ 2)]
  simpa only [e,Function.comp_apply,smul_eq_mul,mul_assoc,weight,sq] using h.symm

theorem smooth_rotate (hf : Smooth f) : Smooth (f ∘ rotate U) := by
  apply smooth_of_all_orders (a := coefficient (f ∘ rotate U))
  · intro k
    obtain ⟨C,hC⟩ := smooth_orders hf k
    refine ⟨C,fun s => ?_⟩
    let n := s.sup Sigma.fst
    have hs : s ⊆ modes n := fun i hi => mem_modes.mpr (Finset.le_sup (f := Sigma.fst) hi)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
      mul_nonneg (pow_nonneg (weight_pos _).le _) (sq_nonneg _))).trans ?_
    rw [orders_pull U hf.continuous]
    exact hC _
  intro s
  change Tendsto (fun n => truncation (f ∘ rotate U) n s) atTop _
  simp only [truncation_pull U hf.continuous]
  exact (truncation_uniform_smooth hf).tendsto_at (rotate U s)



theorem lapSphere_rotate (hf : Smooth f) (s : Sphere) :
    lapSphere (f ∘ rotate U) s = lapSphere f (rotate U s) := by
  have h₁ := (truncation_uniform_smooth (smooth_lapSphere (smooth_rotate U hf))).tendsto_at s
  have h₂ := (truncation_uniform_smooth (smooth_lapSphere hf)).tendsto_at (rotate U s)
  refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
  have he : Rebase.changeBasis (action U n)
      (coefficient (lapSphere (f ∘ rotate U)) ∘ incl) = coefficient (lapSphere f) ∘ incl := by
    rw [lapSphere_coeff (smooth_rotate U hf), lapSphere_coeff hf]
    funext i
    exact (((action_block U n).smul (fun r => -r) (coefficient (f ∘ rotate U) ∘ incl) i).symm).trans
      (by rw [target_action U hf.continuous]; rfl)
  have h := Rebase.basis_dot (action U n) (coefficient (lapSphere (f ∘ rotate U)) ∘ incl)
    (fun i => Yhat (incl i) s)
  rw [he,eval_action U] at h
  rw [truncation,truncation,synth_at,synth_at]
  exact h

theorem realizes_rotate (h : Realizes K f) :
    Realizes (K ∘ rotate U) (f ∘ rotate U) := by
  have hu := smooth_rotate U h.1
  refine ⟨hu,fun c p => ?_⟩
  obtain ⟨b,q,he⟩ := chart_covers (rotate U (chart c p))
  have hh := h.2 b q
  rw [gauss_density h.1] at hh
  rw [gauss_density hu,Function.comp_apply,Function.comp_apply]
  have hl : lap ((f ∘ rotate U) ∘ chart c) p = lap (f ∘ chart b) q := by
    exact (isLap hu c p).trans ((lapSphere_rotate U h.1 _).trans
      ((congrArg (lapSphere f) he.symm).trans (isLap h.1 b q).symm))
  rw [hl,← he]
  exact hh

theorem prescribable_rotate (K : Sphere → ℝ) :
    Prescribable (K ∘ rotate U) ↔ Prescribable K := by
  constructor
  · rintro ⟨u,hu⟩
    have h := realizes_rotate (star U) hu
    have he : (K ∘ rotate U) ∘ rotate (star U) = K := by
      ext s
      simp [rotate_inverse]
    rw [he] at h
    exact ⟨_,h⟩
  rintro ⟨u,hu⟩
  exact ⟨_,realizes_rotate U hu⟩

theorem beta_rotate (hK : Smooth K) : beta (K ∘ rotate U) = beta K := by
  have h := score_tendsto (smooth_rotate U hK)
  rw [spectralScore_rotate U hK.continuous] at h
  exact tendsto_nhds_unique h (score_tendsto hK)

end ProofAtlas.Nirenberg.Harmonic.Spatial
