module

public import ProofAtlas.Nirenberg.Amplitude
public import ProofAtlas.Nirenberg.WaveCalculus
public import ProofAtlas.Nirenberg.LinearCost

/-!
# Two axes for the interpolating perturbation

Powers of the squared distance to the axis replace the compactly
supported cutoffs. The two factors have no common zero. Normalization
is done once, before projecting the smooth gains.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Harmonic.Sobolev Surface

variable {K u f w : Sphere → ℝ} {b c C : ℝ} {n : ℕ}

def maskSum := mask x 16 * mask x 16 + mask z 16 * mask z 16

theorem smooth_maskSum : Smooth maskSum := by
  have hx := axis_x.mask_smooth 16
  have hz := axis_z.mask_smooth 16
  exact (hx.mul hx).add (hz.mul hz)

theorem maskSum_pos (s : Sphere) : 0 < maskSum s := by
  have h : (x s)^2 + (y s)^2 + (z s)^2 = 1 := s.property
  simp only [maskSum,mask,Pi.add_apply,Pi.pow_apply,Pi.sub_apply,Pi.one_apply,← sq]
  rcases lt_or_ge ((x s)^2) 1 with hx | hx
  · exact add_pos_of_pos_of_nonneg (by have := sub_pos.mpr hx; positivity) (sq_nonneg _)
  · have hz : 0 < 1 - (z s)^2 := by linarith [sq_nonneg (y s)]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

theorem mask_le_one (hu : Axis u) (r : ℕ) (s : Sphere) : |mask u r s| ≤ 1 := by
  have hx := pow_le_pow_left₀ (abs_nonneg _) (hu.abs_le s) 2
  rw [sq_abs,one_pow] at hx
  have h : 0 ≤ 1 - u s ^ 2 := by linarith
  simp only [mask, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, ← sq, abs_pow,
    abs_of_nonneg h]
  exact pow_le_one₀ h (sub_le_self _ (sq_nonneg _))

theorem masked_curvature_bound (hu : Axis u) (C : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, ∀ f ∈ space n, normSq 2 n f ≤ C →
      roundNorm (curvature (mask u 16 * f)) ≤ D := by
  let P := 43264 * normSq 2 (2*16) (mask u 16) * C
  refine ⟨2 * Real.sqrt (43264*P*P) + 2 * Real.sqrt (256*P) * Real.sqrt P,by positivity,
    fun n f hf hc => ?_⟩
  have hm := hu.mask_mem 16
  exact curvature_h2 (mul_mem hm hf) ((strong_strong hm hf).trans
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) (normSq_nonneg _ _ _))))

/-- A polynomial amplitude at level n, with the two self-energy
corrections bounded independently of n. -/
structure Prepared (K : Sphere → ℝ) (c C : ℝ) (n : ℕ) (f w : Sphere → ℝ) : Prop where
  mem : w ∈ space (2*n)
  pos : 0 < C
  const : |c| ≤ C
  sup : ∀ s, |w s| ≤ C
  first : roundNorm (curvature (mask x 16 * w)) ≤ C
  second : roundNorm (curvature (mask z 16 * w)) ≤ C
  error : roundNorm ((fun _ => c^2) - maskSum * (w*w) - K + f) ≤ C / (n:ℝ)^3

theorem prepare (hK : Smooth K) (hc : ∀ s, K s < c^2) :
    ∃ (a d : Sphere → ℝ) (C : ℝ), 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ f ∈ space n, roundNorm f ≤ 1/(n:ℝ)^2 →
        Prepared K c C n f (amplitude a d n f) := by
  obtain ⟨a,d,ha,hd,h₁,h₂⟩ := gains hK smooth_maskSum maskSum_pos hc
  obtain ⟨B,hB,he⟩ := amplitude_fit ha hd smooth_maskSum h₁ h₂
  obtain ⟨D,hD,hx⟩ := masked_curvature_bound axis_x B
  obtain ⟨E,hE,hz⟩ := masked_curvature_bound axis_z B
  let C := B + D + E + |c| + Real.sqrt (256*B)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨a,d,C,hC,fun n hn f hf hr => ?_⟩
  obtain ⟨hl,hk⟩ := he n hn f hf hr
  have hm := amplitude_mem a d hf
  have hp := Real.sqrt_nonneg (256*B)
  have hq := abs_nonneg c
  refine ⟨hm,hC,by unfold C; linarith,fun s => (point_h2 hm hl s).trans ?_,
    (hx _ _ hm hl).trans ?_, (hz _ _ hm hl).trans ?_, hk.trans ?_⟩
  · unfold C; linarith
  · unfold C; linarith
  · unfold C; linarith
  · exact div_le_div_of_nonneg_right (by unfold C; linarith) (by positivity)

theorem Prepared.l2 (h : Prepared K c C n f w) : roundNorm w ≤ C :=
  roundNorm_of_sup (smooth_mem h.mem) h.pos.le h.sup

end ProofAtlas.Nirenberg.Interpolation
