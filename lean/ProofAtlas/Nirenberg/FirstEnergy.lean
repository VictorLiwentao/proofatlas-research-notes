module

public import ProofAtlas.Nirenberg.ProfileLimit
public import ProofAtlas.Nirenberg.LogEnergy
public import ProofAtlas.Nirenberg.Upper
public import ProofAtlas.Nirenberg.Bessel

/-!
# Energy estimate for the finite positive example in §7

Split the residual into its constant, quadratic, fourth-power and
mixed-Laplacian terms. The degree cutoff controls the multiplier on the
fourth power. Bessel's inequality converts the resulting finite bounds
into surface integrals.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Round

open Harmonic Surface

private theorem four_terms (x y z t : ℝ) :
    (x+y+z+t)^2 ≤ (5/4)*x^2 + 8*y^2 + 40*z^2 + 40*t^2 := by
  let s := x+y+z+t
  linarith only [sq_nonneg (x-4*s/5), sq_nonneg (y-s/8), sq_nonneg (z-s/40),
    sq_nonneg (t-s/40), sq_nonneg s]

private theorem multiplier_bound {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 256*257)
    (x y z t a : ℝ) :
    (x + a^2 * (2-l) * y + (1+l/6)*z + (8/3)*t)^2 / (1+l) ≤
      (5/4)*x^2 + 8*a^4*(3*y^2 + (1+l)*y^2) + 80000*z^2 + 300*t^2 := by
  rw [div_le_iff₀ (by positivity : 0 < 1+l), add_mul _ _ (1+l),
    add_mul _ _ (1+l), add_mul _ _ (1+l)]
  refine (four_terms _ _ _ _).trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
  · exact le_mul_of_one_le_right (by positivity) (by linarith)
  · have hi : (2-l)^2 ≤ (3+(1+l))*(1+l) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ a^4*y^2 by positivity)]
  · have hi : 40*(1+l/6)^2 ≤ 80000*(1+l) := by
      linarith only [hl,mul_le_mul_of_nonneg_right hl' hl]
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg z)]
  · linarith only [mul_nonneg hl (sq_nonneg t),sq_nonneg t]


private theorem residual_bound {n : ℕ} (hn : n ≤ 64) (a : ℝ) (f : Coeff)
    {i : Mode} (hi : i ∈ modes (4*n)) :
    let w := synth n f
    (Series.R gaunt a f n - proj (4*n) (coefficient (fun _ => 1))) i ^ 2 / weight i ≤
      (5/4)*(coefficient (fun _ => a^4-1) i)^2 +
      8*a^4*(3*(coefficient (w*w) i)^2 + weight i*(coefficient (w*w) i)^2) +
      80000*(coefficient (w*w*(w*w)) i)^2 +
      300*(coefficient (w*w*w*lapSphere w) i)^2 := by
  let w := synth n f
  have hdeg : (i.1:ℝ) ≤ 256 := by
    have hm := mem_modes.mp hi
    exact_mod_cast (show i.1 ≤ 256 by omega)
  have hl : eigen i ≤ 256 * 257 := by
    unfold eigen
    exact mul_le_mul hdeg (by linarith) (by positivity) (by norm_num)
  have he : Series.R gaunt a f n i =
      coefficient (synth (4*n) (Series.R gaunt a f n)) i :=
    congrFun (coefficient_R (synth_R n a f)).symm i
  have ht : (Series.R gaunt a f n - proj (4*n) (coefficient (fun _ => 1))) i =
      coefficient (fun _ => a^4-1) i + a^2*(2-eigen i)*coefficient (w*w) i +
      (1 + eigen i/6)*coefficient (w*w*(w*w)) i +
      (8/3)*coefficient (w*w*w*lapSphere w) i := by
    rw [Pi.sub_apply,he,coefficient_expansion (smooth_synth _ _) (synth_R n a f),
      proj, ite_eq_left hi, coefficient_const, coefficient_const, coefficient_const]
    dsimp [w]
    split <;> ring
  rw [ht]
  exact multiplier_bound (Series.eigen_nonneg _) hl _ _ _ _ _

/-- A deterministic penalty estimate for profiles of degree at most 64.
The only derivative term outside the quadratic energy is a single
Laplacian on the original field. -/
theorem energy_le {n : ℕ} (hn : n ≤ 64) (a : ℝ) (f : Coeff) :
    let w := synth n f
    dualSq (Series.R gaunt a f n - proj (4*n) (coefficient (fun _ => 1))) ≤
      (5/4)*(a^4-1)^2 + 8*a^4*(3*pairing (w*w) (w*w) + energy (w*w)) +
      80000*pairing (w*w*(w*w)) (w*w*(w*w)) +
      300*pairing (w*w*w*lapSphere w) (w*w*w*lapSphere w) := by
  let w := synth n f
  have hw : Smooth w := smooth_synth _ _
  have h2 : Smooth (w*w) := hw.mul hw
  have h4 : Smooth (w*w*(w*w)) := h2.mul h2
  have hm : Smooth (w*w*w*lapSphere w) := (h2.mul hw).mul (smooth_lapSphere hw)
  have hc := bessel_l2 (smooth_const (a^4-1)) (modes (4*n))
  rw [pairing_const, average_const, ← sq] at hc
  rw [dualSq, tsum_eq_sum (s := modes (4*n)) (fun i hi => by
    simp [Series.residual_zero gaunt_supported a f hi])]
  refine (Finset.sum_le_sum (fun _ hi => residual_bound hn a f hi)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_left hc (by norm_num)
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (bessel_l2 h2 _) (by norm_num)) (bessel h2 _)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (bessel_l2 h4 _) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (bessel_l2 hm _) (by norm_num)

/-- Section 7, the shifted residual at level 64 against unit curvature. -/
theorem first_energy (a : ℝ) (f : Coeff) :
    let w := synth 64 f
    dualSq (Series.R gaunt a f 64 - proj (4*64) (coefficient (fun _ => 1))) ≤
      (5/4)*(a^4-1)^2 + 8*a^4*(3*pairing (w*w) (w*w) + energy (w*w)) +
      80000*pairing (w*w*(w*w)) (w*w*(w*w)) +
      300*pairing (w*w*w*lapSphere w) (w*w*w*lapSphere w) :=
  energy_le le_rfl a f

end ProofAtlas.Nirenberg.Spectral.Round
