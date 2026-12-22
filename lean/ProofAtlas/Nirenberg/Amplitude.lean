module

public import ProofAtlas.Nirenberg.BandEstimates

/-!
# Polynomial amplitudes with small errors in round L²

For fixed smooth S>0 and c²>K choose a,d to solve
S a² = c²−K and 2S a d = 1. We truncate a and d at degree n
and correct the amplitude by a multiple of the low polynomial f.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Harmonic.Sobolev Surface

variable {K a d f S : Sphere → ℝ} {c : ℝ} {n : ℕ}

theorem smooth_inverse (ha : Smooth a) (hp : ∀ s, 0 < a s) :
    Smooth (fun s => (a s)⁻¹) := by
  rw [smooth_iff_reg]
  exact fun c m => (ha.reg c m).inv (fun p => (hp _).ne')

theorem gains (hK : Smooth K) (hS : Smooth S) (hp : ∀ s, 0 < S s)
    (hc : ∀ s, K s < c^2) :
    ∃ a d, Smooth a ∧ Smooth d ∧ (∀ s, S s * (a s)^2 = c^2 - K s) ∧
      ∀ s, 2 * S s * a s * d s = 1 := by
  let a := fun s => Real.sqrt ((c^2 - K s) * (S s)⁻¹)
  have hpos (s) := mul_pos (sub_pos.mpr (hc s)) (inv_pos.mpr (hp s))
  have ha : Smooth a := (((smooth_const _).sub hK).mul (smooth_inverse hS hp)).sqrt hpos
  have hpos' (s) := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (hp s))
    (Real.sqrt_pos.mpr (hpos s))
  refine ⟨a,_,ha,smooth_inverse ((hS.scale 2).mul ha) hpos',fun s => ?_,
    fun s => mul_inv_cancel₀ (hpos' s).ne'⟩
  unfold a
  rw [Real.sq_sqrt (hpos s).le]
  have hs := hp s
  field_simp

def amplitude (a d : Sphere → ℝ) (n : ℕ) (f : Sphere → ℝ) :=
  truncation a n + truncation d n * f

theorem amplitude_mem (a d : Sphere → ℝ) (hf : f ∈ space n) :
    amplitude a d n f ∈ space (2*n) := by
  rw [two_mul]
  exact (space _).add_mem (space_mono (Nat.le_add_right n n) (synth_mem n _))
    (mul_mem (synth_mem n _) hf)

theorem amplitude_bounds (ha : Smooth a) (hd : Smooth d) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ f ∈ space n, roundNorm f ≤ 1/(n:ℝ)^2 →
      normSq 2 (2*n) (amplitude a d n f) ≤ B ∧
      roundNorm (amplitude a d n f - (a+d*f)) ≤ B / (n:ℝ)^3 := by
  obtain ⟨P,hp⟩ := smooth_orders ha 3
  obtain ⟨Q,hq⟩ := smooth_orders hd 3
  let B := 1 + 2*P + 2*(43264*Q*9) + Real.sqrt P + 2*Real.sqrt Q
  have hP := hp.nonneg
  have hQ := hq.nonneg
  refine ⟨B, by unfold B; positivity, fun n hn f hf hr => ⟨?_,?_⟩⟩
  · have hm := strong_strong (f := truncation d n) (synth_mem n _) hf
    have hh : normSq 2 (n+n) (truncation d n * f) ≤ 43264*Q*9 := by
      apply hm.trans
      have hl := (hq.lower (by decide : 2 ≤ 3)).trunc n
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) (order_small hn hf hr)
        (normSq_nonneg _ _ _) (by positivity)
    have ht := (normSq_cut (synth_mem n (coefficient a)) 2 (n+n)).trans
      ((hp.lower (by decide : 2 ≤ 3)).trunc n)
    rw [two_mul]
    apply (normSq_add (f := truncation a n) (g := truncation d n * f)
      (smooth_synth n _) ((smooth_synth n _).mul (smooth_mem hf)) 2 (n+n)).trans
    unfold B
    change normSq 2 (n+n) (truncation a n) ≤ P at ht
    linarith [Real.sqrt_nonneg P,Real.sqrt_nonneg Q]
  · have ha' : Smooth (truncation a n - a) := (smooth_synth n _).sub ha
    have hd' : Smooth (truncation d n - d) := (smooth_synth n _).sub hd
    have hm := roundNorm_mul (smooth_mem hf) hd' (show (0:ℝ) ≤ 2 by norm_num)
      (fun s => (point_small hn hf hr s).trans
        (div_le_self (by norm_num) (by exact_mod_cast hn : (1:ℝ) ≤ n)))
    rw [amplitude,show truncation a n + truncation d n * f - (a + d * f) =
      (truncation a n-a) + f*(truncation d n-d) by ring]
    refine (roundNorm_add ha' (g := f*(truncation d n-d)) ((smooth_mem hf).mul hd')).trans ?_
    refine (add_le_add (projection_error ha hp hn)
      (hm.trans (mul_le_mul_of_nonneg_left (projection_error hd hq hn) (by norm_num)))).trans ?_
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by unfold B; linarith) (by positivity)

theorem amplitude_fit (ha : Smooth a) (hd : Smooth d) (hS : Smooth S)
    (h₁ : ∀ s, S s * (a s)^2 = c^2 - K s)
    (h₂ : ∀ s, 2 * S s * a s * d s = 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ f ∈ space n, roundNorm f ≤ 1/(n:ℝ)^2 →
      normSq 2 (2*n) (amplitude a d n f) ≤ B ∧
      roundNorm ((fun _ => c^2) - S * (amplitude a d n f * amplitude a d n f) - K + f) ≤
        B / (n:ℝ)^3 := by
  obtain ⟨B,hB,he⟩ := amplitude_bounds ha hd
  obtain ⟨A,hA,ha'⟩ := bound_function ha
  obtain ⟨D,hD,hd'⟩ := bound_function hd
  obtain ⟨G,hG,hg⟩ := bound_function hS
  let P := Real.sqrt (256*B) + (A+D*2)
  let C := G * (P*B + D^2*2)
  have hp : 0 ≤ P := by unfold P; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨B+C,by positivity,fun n hn f hf hr => ?_⟩
  obtain ⟨h₃,h₄⟩ := he n hn f hf hr
  refine ⟨h₃.trans (le_add_of_nonneg_right hc),?_⟩
  let w := amplitude a d n f
  let v := a+d*f
  have hfw : Smooth w := smooth_mem (amplitude_mem a d hf)
  have hfv : Smooth v := ha.add (hd.mul (smooth_mem hf))
  have hwv : Smooth (w+v) := hfw.add hfv
  have hwv' : Smooth (w-v) := hfw.sub hfv
  have hsum (s : Sphere) : |(w+v) s| ≤ P := by
    refine (abs_add_le _ _).trans (add_le_add (point_h2 (amplitude_mem a d hf) h₃ s) ?_)
    refine (abs_add_le _ _).trans (add_le_add (ha' s) ?_)
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hd' s) ((point_small hn hf hr s).trans
      (div_le_self (by norm_num) (by exact_mod_cast hn : (1:ℝ) ≤ n))) (abs_nonneg _) hD
  have hw := (roundNorm_mul hwv hwv' hp hsum).trans (mul_le_mul_of_nonneg_left h₄ hp)
  have hm := (roundNorm_mul (smooth_mem hf) (smooth_mem hf) (by positivity : 0 ≤ 2/(n:ℝ))
    (point_small hn hf hr)).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have hs : Smooth (d*d) := hd.mul hd
  have hs' : Smooth (f*f) := (smooth_mem hf).mul (smooth_mem hf)
  have hq := (roundNorm_mul hs hs' (sq_nonneg D) (fun s => by
    rw [Pi.mul_apply, abs_mul, sq]; exact mul_le_mul (hd' s) (hd' s) (abs_nonneg _) hD)).trans
    (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hv₁ : Smooth ((w+v)*(w-v)) := hwv.mul hwv'
  have hv₂ : Smooth (d*d*(f*f)) := hs.mul hs'
  have hv₃ : Smooth ((w+v)*(w-v) + d*d*(f*f)) := hv₁.add hv₂
  have hneg : Smooth (-S) := hS.neg
  have eq : (fun _ => c^2) - S * (w*w) - K + f = -S * ((w+v)*(w-v) + d*d*(f*f)) := by
    ext s
    simp only [v, Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply]
    linarith [h₁ s, congrArg (· * f s) (h₂ s)]
  rw [eq]
  refine (roundNorm_mul hneg hv₃ hG (fun s => by simpa using hg s)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((roundNorm_add hv₁ hv₂).trans
    (add_le_add hw hq)) hG).trans ?_
  refine le_trans (b := C / (n:ℝ)^3) ?_ (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left hB.le) (by positivity))
  unfold C
  exact le_of_eq (by ring)

end ProofAtlas.Nirenberg.Interpolation
