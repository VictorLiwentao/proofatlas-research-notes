module

public import ProofAtlas.Nirenberg.FirstAverage
public import ProofAtlas.Nirenberg.FirstEnergy
public import ProofAtlas.Nirenberg.FirstYoung

/-! # A scalar lower bound for the conditional mean of the round score -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Spectral.Round
open Harmonic Surface

variable {q : ℕ} [NeZero q]

def wt (f : Input q → ℝ) : ℝ := ∑ k, μ k * f k

theorem wt_add (f g : Input q → ℝ) : wt (fun k => f k + g k) = wt f + wt g := by
  simp only [wt,mul_add,Finset.sum_add_distrib]

theorem wt_sub (f g : Input q → ℝ) : wt (fun k => f k - g k) = wt f - wt g := by
  simp only [wt,mul_sub,Finset.sum_sub_distrib]

theorem wt_mul (a : ℝ) (f : Input q → ℝ) : wt (fun k => a * f k) = a * wt f := by
  simp only [wt,Finset.mul_sum,mul_left_comm a]

theorem wt_const (a : ℝ) : wt (q := q) (fun _ => a) = a := by
  rw [wt,← Finset.sum_mul,μ_total,one_mul]

theorem wt_mono {f g : Input q → ℝ} (h : ∀ k, f k ≤ g k) : wt f ≤ wt g :=
  Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h k) (μ_nonneg k))

def low (k : Input q) :=
  68 * average (fun s => wave k s ^ 4) +
    (1/786432) * average (fun s => lapSphere (wave k) s ^ 4)

def high (k : Input q) :=
  80000 * average (fun s => wave k s ^ 8) +
    300 * (3072 * average (fun s => wave k s ^ 8) +
      (1/274877906944) * average (fun s => lapSphere (wave k) s ^ 8))

theorem low_bound (hq : 9 ≤ q) : wt (q := q) low ≤ 0.000067 := by
  unfold low
  rw [wt_add,wt_mul,wt_mul]
  unfold wt
  linarith only [(wave_moments hq).1,(lap_moments hq).1]

theorem high_bound (hq : 9 ≤ q) : wt (q := q) high ≤ 0.00001 := by
  unfold high
  rw [wt_add,wt_mul,wt_mul,wt_add,wt_mul,wt_mul]
  unfold wt
  linarith only [(wave_moments hq).2,(lap_moments hq).2]

omit [NeZero q] in
theorem residual_bound (a : ℝ) (k : Input q) : residualSq a k ≤
    (5/4) * (a^4 - 1)^2 + (8*a^4) * low k + high k := by
  have h₁ := (first_young (wave_smooth k)).1
  have h₂ := (first_young (wave_smooth k)).2
  let w := wave k
  have h₈ (w : Sphere → ℝ) : pairing (w*w*(w*w)) (w*w*(w*w)) = average (fun s => w s ^ 8) := by
    unfold pairing
    congr 1
    ext s
    simp only [Pi.mul_apply]
    ring
  refine (first_energy a (coeffs k)).trans ?_
  rw [add_assoc (_ + _) _ _]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity))) ?_
  exact add_le_add (congrArg (fun x => 80000 * x) (h₈ w)).le
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))

theorem wt_residual (hq : 9 ≤ q) (a : ℝ) : wt (q := q) (residualSq a) ≤
    (5/4)*(a^4-1)^2 + (8*a^4)*0.000067 + 0.00001 := by
  apply (wt_mono (q := q) (residual_bound a)).trans
  rw [wt_add,wt_add,wt_const,wt_mul]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (low_bound hq) (by positivity))) (high_bound hq)

def scalarScore (a : ℝ) :=
  a^2 - 64*((5/4)*(a^4-1)^2 + (8*a^4)*0.000067 + 0.00001)

theorem conditional_score (hq : 9 ≤ q) (z : ℝ) :
    scalarScore (z/64) ≤ ∑ k : Input q, μ k *
      (Series.table gaunt (coefficient (fun _ => 1)) 64).score 64 (values k z) := by
  simp_rw [node_score]
  rw [← wt,wt_sub,wt_const,wt_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (wt_residual hq _) (by norm_num)) _

end ProofAtlas.Nirenberg.Spectral.Round
