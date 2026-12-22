module

public import ProofAtlas.Nirenberg.Multiplication
public import ProofAtlas.Nirenberg.Inversion

/-! # The polarized curvature estimate in H⁻¹

Testing against finite polynomials gives the exact dual norm. Derivatives
on the factor with only one derivative available are transferred to the
product of the other factor and the test function.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Sobolev

open Surface

variable {f g p : Sphere → ℝ} {n m j : ℕ}

theorem normSq_cut (hf : f ∈ space n) (k m : ℕ) : normSq k m f ≤ normSq k n f := by
  have h : ∑ i ∈ modes n ∪ modes m, weight i ^ k * coefficient f i ^ 2 = normSq k n f := by
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro i _ hi
    rw [coefficient_zero hf (lt_of_not_ge (mt mem_modes.mpr hi)),sq,zero_mul,mul_zero]
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    fun _ _ _ => mul_nonneg (pow_nonneg (weight_pos _).le _) (sq_nonneg _)

theorem lap_mem' (hf : f ∈ space n) : lapSphere f ∈ space n := by
  obtain ⟨g,hg,h⟩ := lap_mem hf
  rw [IsLap.unique (isLap (smooth_mem hf)) h]
  exact hg

theorem lap_bound (hf : f ∈ space n) : normSq 0 n (lapSphere f) ≤ normSq 2 n f := by
  unfold normSq
  rw [lapSphere_coeff (smooth_mem hf)]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [pow_zero,one_mul,lapCoeffs,mul_pow,neg_sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have := weight_ge_one i
  unfold weight at *
  nlinarith

theorem pairing_l2 (hf : f ∈ space n) (hg : g ∈ space m) :
    pairing f g ^ 2 ≤ normSq 0 n f * normSq 0 m g := by
  rw [pairing_fin hf (smooth_mem hg)]
  apply (Finset.sum_mul_sq_le_sq_mul_sq (modes n) (coefficient f) (coefficient g)).trans
  have h := mul_le_mul_of_nonneg_left (normSq_cut hg 0 n) (normSq_nonneg 0 n f)
  simpa only [normSq,pow_zero,one_mul] using h

theorem pairing_lap (hf : f ∈ space n) (hg : g ∈ space m) :
    pairing (lapSphere f) g ^ 2 ≤ normSq 1 n f * normSq 1 m g := by
  let a := fun i => coefficient (lapSphere f) i / Real.sqrt (weight i)
  let b := fun i => Real.sqrt (weight i) * coefficient g i
  have he (i : Mode) : a i * b i = coefficient (lapSphere f) i * coefficient g i := by
    unfold a b
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (weight_pos _)).ne']
  have ha : ∑ i ∈ modes n, a i ^ 2 ≤ normSq 1 n f := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show a i = _ from rfl, div_pow, Real.sq_sqrt (weight_pos _).le, pow_one,
      lapSphere_coeff (smooth_mem hf), lapCoeffs, mul_pow, neg_sq, div_le_iff₀ (weight_pos _)]
    rw [mul_right_comm (weight i), ← sq]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have := weight_ge_one i
    unfold weight at *
    nlinarith
  have hb : ∑ i ∈ modes n, b i ^ 2 ≤ normSq 1 m g := by
    simpa only [b, normSq, pow_one, mul_pow, Real.sq_sqrt (weight_pos _).le]
      using normSq_cut hg 1 n
  rw [pairing_fin (lap_mem' hf) (smooth_mem hg)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (modes n) a b
  simp only [he] at h
  exact h.trans (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (normSq_nonneg _ _ _))

def negNorm (n : ℕ) (f : Sphere → ℝ) := ∑ i ∈ modes n, coefficient f i ^ 2 / weight i

theorem negNorm_le {C : ℝ} (hf : f ∈ space n) (hC : 0 ≤ C)
    (h : ∀ p ∈ space n, pairing f p ^ 2 ≤ C * normSq 1 n p) : negNorm n f ≤ C := by
  let p := synth n fun i => coefficient f i / weight i
  have hp : p ∈ space n := synth_mem _ _
  have e (i : Mode) (hi : i ∈ modes n) : coefficient p i = coefficient f i / weight i := by
    rw [show p = _ from rfl, coefficient_synth]
    simp only [proj,ite_eq_left hi]
  have h₁ : pairing f p = negNorm n f := by
    rw [pairing_fin hf (smooth_mem hp)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [e i hi,← mul_div_assoc,sq]
  have h₂ : normSq 1 n p = negNorm n f := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pow_one,e i hi]
    have := weight_pos i
    field_simp
  have hx := h p hp
  rw [h₁,h₂,sq] at hx
  exact (le_or_gt (negNorm n f) 0).elim (fun h' => h'.trans hC)
    fun h' => le_of_mul_le_mul_right hx h'


def polar (f g : Sphere → ℝ) :=
  f*g + f*lapSphere g + lapSphere f*g - (1/2:ℝ) • lapSphere (f*g)

theorem polar_mem (hf : f ∈ space n) (hg : g ∈ space m) :
    polar f g ∈ space (n+m) :=
  (space _).sub_mem ((space _).add_mem ((space _).add_mem
    (mul_mem hf hg) (mul_mem hf (lap_mem' hg))) (mul_mem (lap_mem' hf) hg))
    ((space _).smul_mem _ (lap_mem' (mul_mem hf hg)))

theorem pairing_polar (hf : f ∈ space n) (hg : g ∈ space m) (hp : Smooth p) :
    pairing (polar f g) p = pairing (f*g) p + pairing (lapSphere g) (f*p) +
      pairing (lapSphere f) (g*p) - (1/2) * pairing (lapSphere (f*g)) p := by
  have ha := smooth_mem (mul_mem hf hg)
  have hb := smooth_mem (mul_mem hf (lap_mem' hg))
  have hc := smooth_mem (mul_mem (lap_mem' hf) hg)
  have hd := smooth_lapSphere ha
  have hab : Smooth (f*g + f*lapSphere g) := ha.add hb
  have habc : Smooth (f*g + f*lapSphere g + lapSphere f*g) := hab.add hc
  rw [polar, pairing_comm, pairing_sub hp habc
      (show Smooth ((1/2:ℝ) • lapSphere (f*g)) from hd.scale _), pairing_smul,
    pairing_add hp hab hc, pairing_add hp ha hb, pairing_comm p (f*g),
    pairing_comm p (lapSphere (f*g))]
  have eb : pairing p (f*lapSphere g) = pairing (lapSphere g) (f*p) := by
    unfold pairing
    congr 1
    ext
    simp only [Pi.mul_apply]
    ring
  have ec : pairing p (lapSphere f*g) = pairing (lapSphere f) (g*p) := by
    unfold pairing
    congr 1
    ext
    simp only [Pi.mul_apply]
    ring
  rw [eb,ec]

theorem polar_test (hf : f ∈ space n) (hg : g ∈ space m) (hp : p ∈ space j) :
    pairing (polar f g) p ^ 2 ≤ 53248 * normSq 2 n f * normSq 1 m g * normSq 1 j p := by
  let P := 3328 * normSq 2 n f * normSq 1 m g * normSq 1 j p
  have h₁ : pairing (f*g) p ^ 2 ≤ P := by
    exact (pairing_l2 (mul_mem hf hg) hp).trans (mul_le_mul
      ((normSq_le_succ (mul_mem hf hg) 0).trans (strong_weak hf hg)) (normSq_le_succ hp 0)
      (normSq_nonneg _ _ _) (mul_nonneg (mul_nonneg (by norm_num) (normSq_nonneg _ _ _))
        (normSq_nonneg _ _ _)))
  have h₂ : pairing (lapSphere g) (f*p) ^ 2 ≤ P := by
    apply (pairing_lap hg (mul_mem hf hp)).trans
    exact (mul_le_mul_of_nonneg_left (strong_weak hf hp) (normSq_nonneg 1 m g)).trans
      (le_of_eq (by unfold P; ring))
  have h₃ : pairing (lapSphere f) (g*p) ^ 2 ≤ P := by
    apply (pairing_l2 (lap_mem' hf) (mul_mem hg hp)).trans
    apply (mul_le_mul (lap_bound hf) (weak_weak hg hp) (normSq_nonneg _ _ _)
      (normSq_nonneg _ _ _)).trans
    have h := mul_nonneg (mul_nonneg (normSq_nonneg 2 n f) (normSq_nonneg 1 m g))
      (normSq_nonneg 1 j p)
    unfold P
    linarith
  have h₄ : pairing (lapSphere (f*g)) p ^ 2 ≤ P :=
    (pairing_lap (mul_mem hf hg) hp).trans
      (mul_le_mul_of_nonneg_right (strong_weak hf hg) (normSq_nonneg _ _ _))
  have aux (a b c d : ℝ) (ha : a^2 ≤ P) (hb : b^2 ≤ P) (hc : c^2 ≤ P) (hd : d^2 ≤ P) :
      (a+b+c-1/2*d)^2 ≤ 16 * P := by
    have h₁ : (a+b)^2 ≤ 4*P := by nlinarith [sq_nonneg (a-b)]
    have h₂ : (c-1/2*d)^2 ≤ 4*P := by nlinarith [sq_nonneg (c+1/2*d)]
    nlinarith [sq_nonneg (a+b-(c-1/2*d))]
  rw [pairing_polar hf hg (smooth_mem hp)]
  exact (aux _ _ _ _ h₁ h₂ h₃ h₄).trans (le_of_eq (by unfold P; ring))

theorem polar_bound (hf : f ∈ space n) (hg : g ∈ space m) :
    negNorm (n+m) (polar f g) ≤ 53248 * normSq 2 n f * normSq 1 m g :=
  negNorm_le (polar_mem hf hg) (mul_nonneg (mul_nonneg (by norm_num) (normSq_nonneg _ _ _))
    (normSq_nonneg _ _ _)) fun _ hp => polar_test hf hg hp

end ProofAtlas.Nirenberg.Harmonic.Sobolev
