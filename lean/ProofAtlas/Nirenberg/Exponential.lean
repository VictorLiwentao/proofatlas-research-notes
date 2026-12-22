module

public import ProofAtlas.Nirenberg.Orders
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Polynomial approximants for the exponential in higher Sobolev norms

Apply the multiplication bound at each step of the Euler approximation.
The estimate for adding a small multiple of a product retains the factor
one at zero step size, which is essential when the number of steps grows.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Sobolev

open Surface Filter Topology

variable {f g : Sphere → ℝ} {n m k : ℕ} {C M t : ℝ}

theorem normSq_perturb (hf : Smooth f) (hg : Smooth g) (ht : 0 ≤ t) (k n : ℕ) :
    normSq k n (f + t • g) ≤ (1+t) * (normSq k n f + t * normSq k n g) := by
  unfold normSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs : Smooth (t • g) := hg.scale t
  rw [coefficient, pairing_add (smooth_Yhat i) hf hs, pairing_smul]
  simp only [coefficient]
  have h := mul_nonneg (mul_nonneg (pow_nonneg (weight_pos i).le k) ht)
    (sq_nonneg (pairing (Yhat i) f - pairing (Yhat i) g))
  linarith

def euler (f : Sphere → ℝ) (t : ℝ) (m : ℕ) : Sphere → ℝ := (1 + t • f)^m

theorem euler_succ (f : Sphere → ℝ) (t : ℝ) (m : ℕ) :
    euler f t (m+1) = euler f t m + t • (euler f t m * f) := by
  unfold euler
  rw [pow_succ, mul_add, mul_one, mul_smul_comm]

theorem euler_mem (hf : f ∈ space n) (t : ℝ) (m : ℕ) : euler f t m ∈ space (n*m) := by
  induction m with
  | zero => rw [euler, pow_zero]; exact one_mem _
  | succ m ih =>
    rw [euler_succ, Nat.mul_succ]
    exact (space _).add_mem (space_mono (by omega) ih) ((space _).smul_mem _ (mul_mem ih hf))

theorem euler_bound (hf : f ∈ space n) (hC : normSq k n f ≤ C) (ht : 0 ≤ t)
    (hM : 0 ≤ M) (hm : MulLe k k k M) (m : ℕ) :
    normSq k (n*m) (euler f t m) ≤ ((1+t)*(1+t*(M*C)))^m := by
  have hc := (normSq_nonneg _ _ _).trans hC
  induction m with
  | zero =>
    rw [euler,pow_zero,pow_zero,Nat.mul_zero]
    change normSq k 0 (fun _ => 1) ≤ 1
    simp [normSq, modes, Finset.sum_sigma, coefficient_const, weight, eigen]
  | succ m ih =>
    let A := euler f t m
    have ha := euler_mem hf t m
    have h₁ : normSq k (n*m+n) A ≤ normSq k (n*m) A := normSq_cut ha _ _
    have h₂ : normSq k (n*m+n) (A*f) ≤ M*C*normSq k (n*m) A := by
      rw [mul_right_comm M C]
      exact (hm ha hf).trans (mul_le_mul_of_nonneg_left hC
        (mul_nonneg hM (normSq_nonneg _ _ _)))
    rw [euler_succ, Nat.mul_succ, pow_succ']
    apply (normSq_perturb (smooth_mem ha) (smooth_mem (mul_mem ha hf)) ht _ _).trans
    calc
      _ ≤ (1+t) * (normSq k (n*m) A + t * (M*C*normSq k (n*m) A)) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ht))
          (by positivity)
      _ = (1+t)*(1+t*(M*C))*normSq k (n*m) A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

theorem pow_div_exp {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (1+r/(n:ℝ))^n ≤ Real.exp r := by
  calc
    _ ≤ Real.exp (r/n) ^ n := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      by_cases h : n = 0
      · simpa [h] using hr
      · field_simp
        exact le_rfl

def expPoly (f : Sphere → ℝ) (n : ℕ) := euler (truncation f n) (2/n) n

theorem expPoly_mem (f : Sphere → ℝ) (n : ℕ) : expPoly f n ∈ space (n*n) :=
  euler_mem (synth_mem n _) _ n

theorem expPoly_bound (h : OrderBound k f C) (hM : 0 ≤ M) (hm : MulLe k k k M) (n : ℕ) :
    normSq k (n*n) (expPoly f n) ≤ Real.exp 2 * Real.exp (2*M*C) := by
  apply (euler_bound (synth_mem n _) (h.trunc n) (by positivity : (0:ℝ) ≤ 2/n) hM hm n).trans
  rw [mul_pow, show (2:ℝ)/n*(M*C) = 2*M*C/n by ring]
  exact mul_le_mul (pow_div_exp (by norm_num) n)
    (pow_div_exp (mul_nonneg (mul_nonneg (by norm_num) hM) h.nonneg) n)
    (by have := h.nonneg; positivity) (Real.exp_pos _).le

theorem expPoly_limit (ht : TendstoUniformly (truncation f) f atTop) (s : Sphere) :
    Tendsto (fun n => expPoly f n s) atTop (𝓝 (areaRatio f s)) := by
  let a : ℕ → ℝ := fun n => 2/n * truncation f n s
  have h : Tendsto (fun n : ℕ => n * a n) atTop (𝓝 (2 * f s)) := by
    apply ((ht.tendsto_at s).const_mul 2).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold a
    field_simp
  simpa only [expPoly, euler, areaRatio, Pi.pow_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply,
    smul_eq_mul, a] using Real.tendsto_one_add_pow_exp_of_tendsto h

end ProofAtlas.Nirenberg.Harmonic.Sobolev
