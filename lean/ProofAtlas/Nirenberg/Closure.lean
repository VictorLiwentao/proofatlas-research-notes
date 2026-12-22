module

public import ProofAtlas.Nirenberg.ContinuousLimit
public import ProofAtlas.Nirenberg.Strong
public import ProofAtlas.Nirenberg.SmoothLimit
public import ProofAtlas.Nirenberg.Bootstrap

/-!
# Compactness at one negative derivative

This is Proposition 2.2, including strong H¹ convergence of the logarithms.
We keep track of every eventually valid lower bound to prove attainment.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg
open Surface Harmonic Filter Topology

variable {K v : Sphere → ℝ} {u : ℕ → Sphere → ℝ}

theorem Realizes.smooth_target (h : Realizes K v) : Smooth K := by
  have he : K = fun s => Real.exp (-(2 * v s)) * (1 - lapSphere v s) := by
    ext s
    obtain ⟨c,p,rfl⟩ := chart_covers s
    rw [← h.2, gauss_density h.1, ← isLap h.1]
    rfl
  rw [he]
  exact (h.1.scale 2).neg.exp.mul ((smooth_const _).sub (smooth_lapSphere h.1))

theorem ContinuousLimit.smooth (h : ContinuousLimit K u v) (hK : Smooth K) : Smooth v := by
  obtain ⟨C,hc⟩ := h.h2
  have hs := bootstrap h.continuous hc h.equation h.uniform hK
  exact Sobolev.smooth_of_all_orders hs h.uniform.tendsto_at

theorem ContinuousLimit.realizes (h : ContinuousLimit K u v) (hK : Smooth K) :
    Realizes K v := by
  have hv := h.smooth hK
  have hs : Smooth (K * areaRatio v) := hK.mul (smooth_areaRatio hv)
  have h₁ : Smooth (1 : Sphere → ℝ) := smooth_const 1
  have he : lapSphere v = 1 - K * areaRatio v := by
    refine coefficient_injective (smooth_lapSphere hv) (h₁.sub hs) ?_
    ext i
    rw [lapSphere_coeff hv, lapCoeffs, coefficient_sub h₁ hs, Pi.sub_apply, h.equation]
    ring
  refine ⟨hv, fun c p => ?_⟩
  have hl := isLap hv c p
  rw [he, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, areaRatio] at hl
  rw [gauss_density hv, Real.exp_neg]
  unfold L at hl
  rw [hl, sub_sub_cancel]
  have hp := Real.exp_pos (2 * v (chart c p))
  field_simp

def logFactor (v : Sphere → ℝ) (s : Sphere) := -Real.log (v s)

theorem Solves.reciprocal_log (h : Solves K v) : reciprocal (logFactor v) = v := by
  ext s
  rw [reciprocal, logFactor, neg_neg, Real.exp_log (h.2.1 s)]

theorem log_reciprocal (v : Sphere → ℝ) : logFactor (reciprocal v) = v := by
  ext s
  rw [logFactor, reciprocal, Real.log_exp, neg_neg]

variable {F w : ℕ → Sphere → ℝ} {b : ℝ}

theorem family_of_solves (hK : Smooth K) (hw : ∀ n, Solves (F n) (w n))
    (hb : 0 < b) (hf : ∀ n s, b ≤ w n s)
    (ht : Tendsto (fun n => dualSq (coefficient (F n) - coefficient K)) atTop (𝓝 0)) :
    Family K F (logFactor ∘ w) b := by
  refine ⟨hK, fun n => (hw n).realizes.smooth_target, fun n => (hw n).realizes, hb, ?_, ht⟩
  intro n s
  rw [Function.comp_apply, (hw n).reciprocal_log]
  exact hf n s

/-- Proposition 2.2 with preservation of every eventual positive floor. -/
theorem metric_compactness (hK : Smooth K) (hw : ∀ n, Solves (F n) (w n))
    (hb : 0 < b) (hf : ∀ n s, b ≤ w n s)
    (ht : Tendsto (fun n => dualSq (coefficient (F n) - coefficient K)) atTop (𝓝 0)) :
    ∃ v, Solves K v ∧ (∀ s, b ≤ v s) ∧
      (∀ t : ℝ, 0 < t → (∀ᶠ n in atTop, ∀ s, t ≤ w n s) → ∀ s, t ≤ v s) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => h1Sq (coefficient (logFactor (w (φ n))) - coefficient (logFactor v)))
          atTop (𝓝 0) := by
  have h := family_of_solves hK hw hb hf ht
  obtain ⟨φ,z,hφ,hz⟩ := h.continuous_limit
  have hv := hz.realizes hK
  have he (t : ℝ) (ht : 0 < t) (he : ∀ᶠ n in atTop, ∀ s, t ≤ w n s) :
      ∀ s, t ≤ reciprocal z s := by
    refine floor_of_mean (fun n => (h.log_smooth (φ n)).continuous) hz.continuous hz.logMean ht ?_
    filter_upwards [hφ.tendsto_atTop.eventually he] with n hn
    rw [Function.comp_apply, (hw (φ n)).reciprocal_log]
    exact hn
  refine ⟨_, hv.solves, he b hb (Eventually.of_forall hf), he, φ, hφ, ?_⟩
  rw [log_reciprocal]
  exact (h.subseq hφ).strong hv hz.coord hz.logMean hz.ratioMean

/-- Attainment in Theorem 1.1. -/
theorem beta_attained (hK : Smooth K) (h : 0 < beta K) :
    ∃ v, Solves K v ∧ minimum v = beta K := by
  obtain ⟨t,_,ht,ht'⟩ := exists_seq_strictMono_tendsto' (half_lt_self h)
  have hp := half_pos h
  choose w hw hm using fun n => (lt_beta_iff hK (hp.trans (ht n).1).le).mp (ht n).2
  have hf (n : ℕ) (s : Sphere) : beta K / 2 ≤ w n s :=
    ((ht n).1.trans (hm n)).le.trans ((hw n).1.minimum_le _)
  have hc : Tendsto (fun _ : ℕ => dualSq (coefficient K - coefficient K)) atTop (𝓝 0) := by
    simp [dualSq]
  obtain ⟨v,hv,_,he,_⟩ := metric_compactness (F := fun _ => K) hK hw hp hf hc
  refine ⟨v,hv,le_antisymm (hv.minimum_le_beta hK) ?_⟩
  obtain ⟨s,hs⟩ := hv.1.minimum_attained
  rw [← hs]
  refine le_of_tendsto ht' (Eventually.of_forall fun i => he (t i) (hp.trans (ht i).1) ?_ s)
  filter_upwards [ht'.eventually_const_lt (ht i).2] with n hn x
  exact (hn.trans (hm n)).le.trans ((hw n).1.minimum_le x)

end ProofAtlas.Nirenberg
