module

public import ProofAtlas.Nirenberg.Sobolev

/-! # The H¹ × H¹ to L² multiplication estimate

A weighted sum of the squared degree components dominates the square of a
polynomial pointwise. Integrating the product of two such sums costs only
the smaller of the two dimensions at each pair of degrees.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Sobolev

open Surface MeasureTheory

variable {f g : Sphere → ℝ} {n m : ℕ}

def term (f : Sphere → ℝ) (l : ℕ) : Sphere → ℝ :=
  (factor l)⁻¹ • (band f l * band f l)

def envelope (n : ℕ) (f : Sphere → ℝ) : Sphere → ℝ :=
  ∑ l ∈ Finset.range (n+1), term f l

theorem smooth_term (f : Sphere → ℝ) (l : ℕ) : Smooth (term f l) :=
  ((smooth_band f l).mul (smooth_band f l)).scale _

theorem smooth_envelope (n : ℕ) (f : Sphere → ℝ) : Smooth (envelope n f) :=
  smooth_sum _ (smooth_term f)

theorem envelope_nonneg (n : ℕ) (f : Sphere → ℝ) (s : Sphere) : 0 ≤ envelope n f s := by
  simp only [envelope, Finset.sum_apply, term, Pi.smul_apply, smul_eq_mul, ← sq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr (factor_pos i).le) (sq_nonneg _)

theorem sq_le_envelope (hf : f ∈ space n) (s : Sphere) : f s ^ 2 ≤ 16 * envelope n f s := by
  have h := weighted_sq (Finset.range (n+1)) factor (fun i => band f i s) factor_pos
  have e := congrFun (sum_band hf) s
  rw [Finset.sum_apply] at e
  rw [e] at h
  have env : (∑ i ∈ Finset.range (n+1), band f i s ^ 2 / factor i) = envelope n f s := by
    rw [envelope,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [term,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,sq,div_eq_inv_mul]
  rw [env] at h
  exact h.trans (mul_le_mul_of_nonneg_right (factor_sum _) (envelope_nonneg _ _ _))

theorem pairing_band_le (f g : Sphere → ℝ) (l j : ℕ) :
    pairing (band f l * band f l) (band g j * band g j) ≤
      dim l * bandSq f l * bandSq g j := by
  rw [← pairing_band g j]
  refine pairing_le_scalar ((smooth_band _ _).mul (smooth_band _ _))
    ((smooth_band _ _).mul (smooth_band _ _)) (smooth_band _ _) (smooth_band _ _) _
    (fun s => ?_)
  simp only [← sq]
  exact mul_le_mul_of_nonneg_right (band_bound _ _ _) (sq_nonneg _)

theorem pairing_band_mix (f g : Sphere → ℝ) (l j : ℕ) :
    pairing (band f l * band f l) (band g j * band g j) ≤
      Real.sqrt (dim l) * Real.sqrt (dim j) * (bandSq f l * bandSq g j) := by
  have h₁ := Real.sq_sqrt (dim_pos l).le
  have h₂ := Real.sq_sqrt (dim_pos j).le
  have ha := bandSq_nonneg f l
  have hb := bandSq_nonneg g j
  rcases le_total (dim l) (dim j) with h | h
  · have he : dim l ≤ Real.sqrt (dim l) * Real.sqrt (dim j) := by
      calc
        _ = Real.sqrt (dim l) * Real.sqrt (dim l) := by rw [← sq,h₁]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
    apply (pairing_band_le f g l j).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right he (mul_nonneg ha hb)
  · have he : dim j ≤ Real.sqrt (dim l) * Real.sqrt (dim j) := by
      calc
        _ = Real.sqrt (dim j) * Real.sqrt (dim j) := by rw [← sq,h₂]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
    rw [pairing_comm]
    apply (pairing_band_le g f j l).trans
    rw [mul_assoc, mul_comm (bandSq g j)]
    exact mul_le_mul_of_nonneg_right he (mul_nonneg ha hb)

theorem pairing_term_le (f g : Sphere → ℝ) (l j : ℕ) :
    pairing (term f l) (term g j) ≤ (wt l * bandSq f l) * (wt j * bandSq g j) := by
  unfold term
  rw [pairing_smul, pairing_comm, pairing_smul, pairing_comm]
  have hl := factor_pos l
  have hj := factor_pos j
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pairing_band_mix f g l j)
    (inv_nonneg.mpr hl.le)) (inv_nonneg.mpr hj.le)).trans
  apply le_of_eq
  have := Real.sqrt_pos.mpr (dim_pos l)
  have := Real.sqrt_pos.mpr (dim_pos j)
  unfold factor
  field_simp


theorem pairing_envelope (f g : Sphere → ℝ) (n m : ℕ) :
    pairing (envelope n f) (envelope m g) ≤ normSq 1 n f * normSq 1 m g := by
  rw [normSq_band, normSq_band, pairing_comm]
  conv_lhs => rhs; unfold envelope
  rw [pairing_sum (smooth_envelope m g) _ (smooth_term f), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pairing_comm, envelope, pairing_sum (smooth_term f i) _ (smooth_term g), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by simpa only [pow_one] using pairing_term_le f g i j

theorem mul_l2 (hf : f ∈ space n) (hg : g ∈ space m) :
    pairing (f*g) (f*g) ≤ 256 * normSq 1 n f * normSq 1 m g := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pairing_envelope f g n m) (by norm_num))
  have hfg : Smooth (f*g) := (smooth_mem hf).mul (smooth_mem hg)
  refine pairing_le_scalar hfg hfg (smooth_envelope _ _) (smooth_envelope _ _) _ (fun s => ?_)
  calc
    _ = f s ^ 2 * g s ^ 2 := by simp only [Pi.mul_apply]; ring
    _ ≤ (16 * envelope n f s) * (16 * envelope m g s) :=
      mul_le_mul (sq_le_envelope hf s) (sq_le_envelope hg s) (sq_nonneg _)
        (mul_nonneg (by norm_num) (envelope_nonneg _ _ _))
    _ = _ := by ring

end ProofAtlas.Nirenberg.Harmonic.Sobolev
