module

public import ProofAtlas.Nirenberg.Tests
public import ProofAtlas.Nirenberg.Reconstruction
public import ProofAtlas.Nirenberg.Coercivity

/-! # Bessel inequalities on the sphere

Apply a single finite subtraction argument to the L² energy and its sum with
the Dirichlet energy. This step needs orthogonality but no completeness.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic

open Surface MeasureTheory

variable {p q r : Sphere → ℝ}

def form (t : ℝ) (p q : Sphere → ℝ) : ℝ :=
  pairing p q + t * ((∫ z, G p q true z * area z) / total)

theorem form_nonneg {t : ℝ} (ht : 0 ≤ t) (p : Sphere → ℝ) : 0 ≤ form t p p := by
  unfold form pairing Surface.average
  refine add_nonneg (div_nonneg (integral_nonneg ?_) total_pos.le)
    (mul_nonneg ht (div_nonneg (integral_nonneg ?_) total_pos.le))
  · exact fun i => mul_nonneg (mul_self_nonneg _) (area_pos i).le
  · exact fun i => mul_nonneg (G_nonneg _ _ _) (area_pos i).le

theorem form_comm (t : ℝ) (p q : Sphere → ℝ) : form t p q = form t q p := by
  unfold form
  rw [pairing_comm]
  simp_rw [G_comm p q]

theorem form_sub (t : ℝ) (hp : Smooth p) (hq : Smooth q) (hr : Smooth r) :
    form t p (q-r) = form t p q - form t p r := by
  have hs (z : Plane) : G p (q-r) true z = G p q true z - G p r true z :=
    G_sub p hq hr true z
  unfold form
  rw [pairing_sub hp hq hr]
  simp_rw [hs, sub_mul]
  rw [integral_sub (integrable_gradPair hp hq) (integrable_gradPair hp hr)]
  ring

theorem form_smul (t b : ℝ) (_hp : Smooth p) (hq : Smooth q) :
    form t p (b • q) = b * form t p q := by
  have hs (z : Plane) : G p (b • q) true z = b * G p q true z :=
    G_scale p b hq true z
  unfold form
  rw [pairing_smul]
  simp_rw [hs, mul_assoc b]
  rw [integral_const_mul]
  ring

theorem form_Yhat (t : ℝ) (hp : Smooth p) (i : Mode) :
    form t p (Yhat i) = (1 + t * eigen i) * coefficient p i := by
  have h := green hp (smooth_Yhat i) ((smooth_Yhat i).scale (-eigen i)) (lap_Yhat i true)
  rw [pairing_scale, neg_mul, neg_div, neg_inj] at h
  rw [form, ← h, coefficient, pairing_comm (Yhat i)]
  ring

theorem form_deflate (t : ℝ) (hp : Smooth p) (i : Mode) :
    form t (p - coefficient p i • Yhat i) (p - coefficient p i • Yhat i) =
      form t p p - (1 + t * eigen i) * (coefficient p i)^2 := by
  have hi := smooth_Yhat i
  have hq : Smooth (coefficient p i • Yhat i) := hi.scale _
  rw [form_sub (p := p - coefficient p i • Yhat i) _ (hp.sub hq) hp hq, form_comm t _ p, form_sub t hp hp hq,
    form_comm t (p - coefficient p i • Yhat i) (coefficient p i • Yhat i), form_sub _ hq hp hq, form_comm t (coefficient p i • Yhat i) p,
    form_smul _ _ hp hi, form_smul _ _ hq hi, form_comm _ (coefficient p i • Yhat i) (Yhat i),
    form_smul _ _ hi hi, form_Yhat t hp, form_Yhat t hi]
  simp only [coefficient, pairing_Yhat, ite_true]
  ring

theorem bessel_weighted {t : ℝ} (ht : 0 ≤ t) (hp : Smooth p) (s : Finset Mode) :
    ∑ i ∈ s, (1 + t * eigen i) * (coefficient p i)^2 ≤ form t p p := by
  induction s using Finset.induction_on generalizing p with
  | empty => rw [Finset.sum_empty]; exact form_nonneg ht p
  | @insert i s hi ih =>
    let q := p - coefficient p i • Yhat i
    have hq : Smooth q := hp.sub ((smooth_Yhat i).scale _)
    have hcoeff (j : Mode) (hj : j ∈ s) : coefficient q j = coefficient p j := by
      have hji : j ≠ i := by rintro rfl; contradiction
      unfold q coefficient
      rw [pairing_sub (w := pairing (Yhat i) p • Yhat i) (smooth_Yhat j) hp ((smooth_Yhat i).scale _)]
      simp [pairing_smul, pairing_Yhat, hji]
    have h := ih hq
    rw [Finset.sum_congr rfl (g := fun j => (1 + t * eigen j) * (coefficient p j)^2)
      (fun j hj => by rw [hcoeff j hj])] at h
    unfold q at h
    rw [form_deflate t hp] at h
    rw [Finset.sum_insert hi]
    linarith

theorem bessel (hp : Smooth p) : H1Bound (coefficient p) (energy p) := by
  intro s
  simpa only [form, energy, weight, one_mul] using bessel_weighted zero_le_one hp s

theorem bessel_l2 (hp : Smooth p) : L2Bound (coefficient p) (pairing p p) := by
  intro s
  simpa only [form, zero_mul, add_zero, one_mul] using bessel_weighted le_rfl hp s

theorem bessel_dual (hp : Smooth p) : DualBound (coefficient p) (pairing p p) := by
  intro s
  apply le_trans _ (bessel_l2 hp s)
  exact Finset.sum_le_sum fun i _ => div_le_self (sq_nonneg _) (weight_ge_one _)


theorem pairing_poly {F : Sphere → ℝ} {n : ℕ} (hF : F ∈ space n) (hp : Smooth p) :
    pairing F p = pair (coefficient F) (coefficient p) := by
  have he : proj n (coefficient F) = coefficient F := by
    rw [← coefficient_synth, synth_coefficient hF]
  calc
    _ = pairing p (synth n (coefficient F)) := by rw [pairing_comm, synth_coefficient hF]
    _ = ∑ i ∈ modes n, coefficient F i * coefficient p i := by
      rw [synth, pairing_sum hp _ (fun i => show Smooth (coefficient F i • Yhat i)
        from (smooth_Yhat i).scale _)]
      exact Finset.sum_congr rfl fun i _ => by rw [pairing_smul, pairing_comm p]; rfl
    _ = _ := by rw [← pair_proj, he]

theorem pairing_energy {F : Sphere → ℝ} {n : ℕ} (hF : F ∈ space n) (hp : Smooth p) :
    pairing F p ^ 2 ≤ dualSq (coefficient F) * energy p := by
  rw [pairing_poly hF hp]
  have h := bessel_dual (smooth_mem hF)
  exact (pair_sq h (bessel hp)).trans (mul_le_mul_of_nonneg_left
    ((bessel hp).summable.tsum_le_of_sum_le (bessel hp)) h.sharp.nonneg)

end ProofAtlas.Nirenberg.Harmonic
