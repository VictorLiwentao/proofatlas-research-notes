module

public import ProofAtlas.Nirenberg.Addition

/-! # Uniform Sobolev estimates for finite spherical polynomials

All squared norms use the normalized surface measure. The proof uses
the diagonal addition formula and a convergent series over degrees.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Sobolev

open Surface MeasureTheory

def normSq (k n : ℕ) (f : Sphere → ℝ) :=
  ∑ i ∈ modes n, weight i ^ k * coefficient f i ^ 2

def wt (l : ℕ) : ℝ := 1 + (l : ℝ) * (l + 1)
def dim (l : ℕ) : ℝ := 2 * (l : ℝ) + 1
def factor (l : ℕ) : ℝ := Real.sqrt (dim l) / wt l

theorem wt_pos (l : ℕ) : 0 < wt l := by unfold wt; positivity
theorem dim_pos (l : ℕ) : 0 < dim l := by unfold dim; positivity
theorem factor_pos (l : ℕ) : 0 < factor l :=
  div_pos (Real.sqrt_pos.mpr (dim_pos _)) (wt_pos _)

theorem factor_le (l : ℕ) :
    factor l ≤ 16 * ((Real.sqrt (l+1))⁻¹ - (Real.sqrt (l+1+1))⁻¹) := by
  let v := (l:ℝ) + 1 + 1
  let a := Real.sqrt (l+1)
  let b := Real.sqrt v
  have hv : 0 < v := by unfold v; positivity
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := Real.sqrt_pos.mpr hv
  have hab : a ≤ b := Real.sqrt_le_sqrt (by unfold v; linarith)
  have hb' : b^2 = v := Real.sq_sqrt hv.le
  have ha' : a^2 = (l:ℝ)+1 := Real.sq_sqrt (by positivity)
  have e : (b-a)*(b+a) = 1 := by nlinarith [show v = l+1+1 by rfl]
  have hwt : v^2 ≤ 4 * wt l := by unfold v wt; nlinarith
  have hd : Real.sqrt (dim l) ≤ 2*b := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    unfold dim
    nlinarith [show v = l+1+1 by rfl]
  have h := wt_pos l
  calc
    _ ≤ 2*b / wt l := div_le_div_of_nonneg_right hd h.le
    _ ≤ 8 / (b^3) := by
      rw [div_le_div_iff₀ h (by positivity)]
      nlinarith [show b*b^3 = v^2 by rw [← hb']; ring]
    _ ≤ 16 * (a⁻¹-b⁻¹) := by
      have he : a⁻¹-b⁻¹ = 1 / (a*b*(b+a)) := by
        have ha' : 0 < b+a := by positivity
        field_simp
        linarith
      rw [he, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : a*b*(b+a) ≤ b*b*(b+b) := by gcongr
      linarith

theorem factor_sum (n : ℕ) : ∑ l ∈ Finset.range n, factor l ≤ 16 := by
  calc
    _ ≤ ∑ l ∈ Finset.range n, 16 * ((Real.sqrt (l+1))⁻¹ - (Real.sqrt (l+1+1))⁻¹) :=
      Finset.sum_le_sum fun l _ => factor_le l
    _ = 16 * (1 - (Real.sqrt (n+1))⁻¹) := by
      rw [← Finset.mul_sum]
      have e := Finset.sum_range_sub' (fun l : ℕ => (Real.sqrt (l+1))⁻¹) n
      simpa using congrArg (fun z : ℝ => 16*z) e
    _ ≤ 16 := by linarith [show 0 ≤ (Real.sqrt (n+1))⁻¹ by positivity]

theorem weighted_sq {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (∑ i ∈ s, f i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, f i ^ 2 / w i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => f i / Real.sqrt (w i))
  simpa only [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw _)).ne', div_pow,
    Real.sq_sqrt (hw _).le] using h


theorem factor_sq_le (n : ℕ) : ∑ l ∈ Finset.range n, factor l ^ 2 ≤ 256 := by
  calc
    _ ≤ ∑ l ∈ Finset.range n, 16 * factor l := by
      apply Finset.sum_le_sum
      intro l hl
      have h := (Finset.single_le_sum (f := factor) (fun i _ => (factor_pos i).le) hl).trans
        (factor_sum n)
      rw [sq]
      exact mul_le_mul_of_nonneg_right h (factor_pos _).le
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith [factor_sum n]

theorem Y_weighted (n : ℕ) (s : Sphere) :
    ∑ i ∈ modes n, (Yhat i s / weight i)^2 ≤ 256 := by
  apply le_trans _ (factor_sq_le (n+1))
  rw [modes, Finset.sum_sigma]
  apply le_of_eq
  refine Finset.sum_congr rfl fun l _ => ?_
  change ∑ j : Fin (2*l+1), (Yhat ⟨l,j⟩ s / wt l)^2 = _
  simp only [div_pow, ← Finset.sum_div, addition_diagonal, factor, Real.sq_sqrt (dim_pos _).le]
  rfl

variable {f g : Sphere → ℝ} {n m : ℕ}

theorem normSq_nonneg (k n : ℕ) (f : Sphere → ℝ) : 0 ≤ normSq k n f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (weight_pos _).le _) (sq_nonneg _)

theorem linfty (hf : f ∈ space n) (s : Sphere) : f s ^ 2 ≤ 256 * normSq 2 n f := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (modes n)
    (fun i => Yhat i s / weight i) (fun i => weight i * coefficient f i)
  have e : (∑ i ∈ modes n, Yhat i s / weight i * (weight i * coefficient f i)) = f s := by
    have eq := congrFun (synth_coefficient hf) s
    simp only [synth, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eq
    exact Eq.trans (Finset.sum_congr rfl fun i _ => by
      rw [← mul_assoc, div_mul_cancel₀ _ (weight_pos _).ne',mul_comm]) eq
  simp only [e, mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Y_weighted n s) (normSq_nonneg 2 n f))


def band (f : Sphere → ℝ) (l : ℕ) : Sphere → ℝ :=
  ∑ j : Fin (2*l+1), coefficient f ⟨l,j⟩ • Yhat ⟨l,j⟩

def bandSq (f : Sphere → ℝ) (l : ℕ) :=
  ∑ j : Fin (2*l+1), coefficient f ⟨l,j⟩ ^ 2

theorem smooth_band (f : Sphere → ℝ) (l : ℕ) : Smooth (band f l) :=
  smooth_sum _ (fun j => (smooth_Yhat ⟨l,j⟩).scale (coefficient f ⟨l,j⟩))

theorem bandSq_nonneg (f : Sphere → ℝ) (l : ℕ) : 0 ≤ bandSq f l :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pairing_band (f : Sphere → ℝ) (l : ℕ) : pairing (band f l) (band f l) = bandSq f l := by
  have e (j : Fin (2*l+1)) : pairing (band f l) (Yhat ⟨l,j⟩) = coefficient f ⟨l,j⟩ := by
    rw [pairing_comm, band, pairing_sum (smooth_Yhat ⟨l,j⟩) _ (fun i =>
      show Smooth (coefficient f ⟨l,i⟩ • Yhat ⟨l,i⟩) from (smooth_Yhat _).scale _)]
    simp [pairing_smul,pairing_Yhat]
  conv_lhs => rhs; unfold band
  rw [pairing_sum (smooth_band f l) _ (fun i =>
    show Smooth (coefficient f ⟨l,i⟩ • Yhat ⟨l,i⟩) from (smooth_Yhat _).scale _)]
  simp only [pairing_smul, e, bandSq, sq]

theorem band_bound (f : Sphere → ℝ) (l : ℕ) (s : Sphere) :
    band f l s ^ 2 ≤ dim l * bandSq f l := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin (2*l+1) => coefficient f ⟨l,j⟩) (fun j => Yhat ⟨l,j⟩ s)
  rw [addition_diagonal, mul_comm (∑ j : Fin (2*l+1), (coefficient f ⟨l,j⟩)^2)] at h
  simpa only [band, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dim, bandSq] using h

theorem sum_band (hf : f ∈ space n) : ∑ l ∈ Finset.range (n+1), band f l = f := by
  simpa only [synth, modes, Finset.sum_sigma, band] using synth_coefficient hf

theorem normSq_band (k n : ℕ) (f : Sphere → ℝ) :
    normSq k n f = ∑ l ∈ Finset.range (n+1), wt l ^ k * bandSq f l := by
  unfold normSq
  rw [modes, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bandSq, Finset.mul_sum]
  rfl

theorem pairing_le {a b c d : Sphere → ℝ} (ha : Smooth a) (hb : Smooth b)
    (hc : Smooth c) (hd : Smooth d) (h : ∀ s, a s * b s ≤ c s * d s) :
    pairing a b ≤ pairing c d := by
  apply div_le_div_of_nonneg_right _ total_pos.le
  exact integral_mono (surface_integrable (ha.mul hb)) (surface_integrable (hc.mul hd))
    fun p => mul_le_mul_of_nonneg_right (h _) (area_pos _).le

theorem pairing_le_scalar {a b c d : Sphere → ℝ} (ha : Smooth a) (hb : Smooth b)
    (hc : Smooth c) (hd : Smooth d) (r : ℝ) (h : ∀ s, a s * b s ≤ r * (c s * d s)) :
    pairing a b ≤ r * pairing c d := by
  rw [← pairing_scale]
  exact pairing_le ha hb hc (hd.scale _) fun s => by simpa only [mul_left_comm (c s) r] using h s

end ProofAtlas.Nirenberg.Harmonic.Sobolev
