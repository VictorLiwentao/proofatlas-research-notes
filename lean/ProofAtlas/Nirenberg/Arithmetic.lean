module

public import ProofAtlas.Nirenberg.RationalModes
public import ProofAtlas.Nirenberg.Determinants

/-!
# Arithmetic content of the Nirenberg test

Every matrix entry is affine in the finitely many input coefficients,
with fixed real algebraic coefficients. A second characterization needs
only signs of principal minors and a bound for the target's L² norm.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg

open Harmonic Spectral Spectral.Series Surface Matrix

namespace Arithmetic

local notation "Aℝ" => algebraicClosure ℚ ℝ

theorem eigen_mem (i : Mode) : eigen i ∈ Aℝ :=
  mul_mem (natCast_mem _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem gaunt_mem (i p q : Mode) : gaunt i p q ∈ Aℝ :=
  mem_algebraicClosure_iff.mpr (Exact.gaunt_algebraic i p q)

theorem sqrt_nat (k : ℕ) : Real.sqrt k ∈ Aℝ := by
  rw [mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow (by decide : 0 < (2:ℕ))
  rw [Real.sq_sqrt (by positivity)]
  exact isAlgebraic_natCast k

theorem jacobi_mem (k : ℕ) (i j : Fin k) : jacobi k i j ∈ Aℝ := by
  rw [jacobi, Matrix.of_apply]
  apply add_mem <;> split
  all_goals first | exact sqrt_nat _ | exact zero_mem _

variable {I : Type*}

def Alg (P : Matrix I I ℝ) : Prop := ∀ i j, P i j ∈ Aℝ

theorem Alg.mul [Fintype I] {P Q : Matrix I I ℝ} (h : Alg P) (k : Alg Q) : Alg (P*Q) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun a _ => mul_mem (h i a) (k a j)

theorem Alg.scale {P : Matrix I I ℝ} {r : ℝ} (h : Alg P) (hr : r ∈ Aℝ) : Alg (r • P) :=
  fun i j => mul_mem hr (h i j)

theorem Alg.sq [Fintype I] [DecidableEq I] {P : Matrix I I ℝ} (h : Alg P) : Alg (P^2) := by
  rw [pow_two]
  exact h.mul h

theorem Alg.sum {J : Type*} [Fintype J] {f : J → Matrix I I ℝ}
    (h : ∀ j, Alg (f j)) : Alg (∑ j, f j) := by
  intro x y
  rw [Matrix.sum_apply]
  exact sum_mem fun j _ => h j x y

abbrev Row (n : ℕ) := Data.Low (Coherent.Mode n) n
abbrev Box (n : ℕ) := Data.Box (Coherent.Mode n) n

def X (n : ℕ) (j : Option (Coherent.Mode n)) : Matrix (Box n) (Box n) ℝ :=
  act (jacobi (n^3+9)) j

def base (n : ℕ) := table gaunt 0 n

variable (n : ℕ)

theorem X_mem (j : Option (Coherent.Mode n)) : Alg (X n j) := by
  intro x y
  unfold X act tensor
  rw [Matrix.of_apply]
  apply prod_mem
  intro k _
  dsimp only
  split
  · exact jacobi_mem _ _ _
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  exact zero_mem _

theorem a_mem : Alg (Data.a n (X n)) :=
  (X_mem n none).scale (inv_mem (natCast_mem _ _))

theorem c_mem (i : Coherent.Mode n) : Alg ((base n).c n (X n) i) :=
  (X_mem n (some i)).scale
    (inv_mem (mul_mem (natCast_mem _ _) (add_mem (one_mem _) (eigen_mem (incl i)))))

theorem V_mem (i : Coherent.Mode (2*n)) : Alg ((base n).V n (X n) i) := by
  unfold Data.V
  intro x y
  rw [Matrix.add_apply]
  apply add_mem
  · split
    · exact (a_mem n).sq x y
    exact zero_mem _
  exact Alg.sum (fun p => Alg.sum fun q =>
    ((c_mem n p).mul (c_mem n q)).scale (gaunt_mem (incl i) (incl p) (incl q))) x y

theorem R_mem (i : Coherent.Mode (4*n)) : Alg ((base n).R n (X n) i) := by
  unfold Data.R
  apply Alg.sum
  intro p
  apply Alg.sum
  intro q
  apply ((V_mem n p).mul (V_mem n q)).scale
  have two : (2 : ℝ) ∈ Aℝ := by simp
  exact mul_mem (sub_mem (sub_mem (add_mem (one_mem _) (div_mem (eigen_mem (incl i)) two))
    (eigen_mem (incl p))) (eigen_mem (incl q))) (gaunt_mem (incl i) (incl p) (incl q))

/-- Constant part of a matrix entry. -/
def fixed (x y : Row n) : ℝ := (base n).testMatrix n x y

/-- Contribution per unit of one harmonic coefficient of K. -/
def linear (i : Coherent.Mode (4*n)) (x y : Row n) : ℝ :=
  (n:ℝ) * (1 + eigen (incl i))⁻¹ * 2 * (base n).R n (X n) i x.val y.val

theorem linear_algebraic (i : Coherent.Mode (4*n)) (x y : Row n) :
    IsAlgebraic ℚ (linear n i x y) := by
  have two : (2 : ℝ) ∈ Aℝ := by simp
  exact mem_algebraicClosure_iff.mp (mul_mem (mul_mem (mul_mem (natCast_mem _ _)
    (inv_mem (add_mem (one_mem _) (eigen_mem (incl i))))) two) (R_mem n i x.val y.val))

theorem fixed_algebraic (x y : Row n) : IsAlgebraic ℚ (fixed n x y) := by
  rw [← mem_algebraicClosure_iff]
  change (base n).unshifted n (X n) x.val y.val ∈ Aℝ
  simp only [Data.unshifted, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sub_apply, smul_eq_mul]
  apply add_mem ((a_mem n).sq x.val y.val)
  apply mul_mem (natCast_mem _ _)
  apply sum_mem
  intro i _
  refine (Aℝ).mul_mem (inv_mem (add_mem (one_mem _) (eigen_mem (incl i)))) ?_
  change 2 * (0:ℝ) * _ - _ ∈ Aℝ
  rw [mul_zero, zero_mul]
  exact sub_mem (zero_mem _) ((R_mem n i).sq x.val y.val)

/-- The dependence on the target is affine, including before the scalar shift. -/
theorem matrix_affine (K : Sphere → ℝ) (x y : Row n) :
    (table gaunt (coefficient K) n).testMatrix n x y =
      fixed n x y + ∑ i, linear n i x y * coefficient K (incl i) := by
  let d := table gaunt (coefficient K) n
  change d.unshifted n (X n) x.val y.val =
    (base n).unshifted n (X n) x.val y.val + _
  have hR : d.R n (X n) = (base n).R n (X n) := rfl
  have hK : d.target = coefficient K ∘ incl := rfl
  have h0 : (base n).target = fun _ => 0 := rfl
  have he : d.eig₄ = eigen ∘ incl := rfl
  have he' : (base n).eig₄ = eigen ∘ incl := rfl
  simp only [Data.unshifted, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sub_apply, smul_eq_mul, hR, hK, h0, he, he', Function.comp_apply, Finset.mul_sum]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold linear
  ring

end Arithmetic

/-- A countable test of signs of finite determinants, for any valid norm bound. -/
theorem prescribable_iff_minors {K : Sphere → ℝ} {B : ℝ} (hK : Smooth K)
    (hB : max 1 (Real.sqrt (pairing K K)) ≤ B) :
    Prescribable K ↔
      ∃ j : ℕ, let b := 1 / ((j:ℝ)+1)
        ∀ t : ℚ, 0 < t → (t:ℝ) < b → ∀ n : ℕ, 64 * testC b B t ^ 2 ≤ n →
          let r := (t:ℝ) - 10^21 * testC b B t ^ 8 * Coherent.harmonic n / n
          0 < r → ¬ PositiveMinors (shiftedTest K n r) := by
  rw [prescribable_iff_beta_pos hK]
  have h (j : ℕ) : (0:ℝ) < 1 / ((j:ℝ)+1) := by positivity
  constructor
  · intro hp
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hp
    refine ⟨j, fun t ht htb n hn hr hm => ?_⟩
    exact ((finite_obstructions hK (h j) hB).mp hj.le t ht htb n hn).not_gt
      ((failed_iff_minors K n _).mpr ⟨hr,hm⟩)
  rintro ⟨j,hj⟩
  refine (h j).trans_le ((finite_obstructions hK (h j) hB).mpr ?_)
  intro t ht htb n hn
  apply le_of_not_gt
  intro hf
  obtain ⟨hr,hm⟩ := (failed_iff_minors _ _ _).mp hf
  exact hj t ht htb n hn hr hm

end ProofAtlas.Nirenberg
