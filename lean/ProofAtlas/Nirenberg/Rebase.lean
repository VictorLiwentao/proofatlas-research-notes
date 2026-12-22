module

public import ProofAtlas.Nirenberg.BasisInvariance

/-! # Rotations of coefficient arrays and Gaunt tensors -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Rebase

open Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Type*} [Ring A] [Algebra ℝ A]
    (U : Matrix.unitaryGroup I ℝ) (V : Matrix.unitaryGroup J ℝ)

def changeBasis (x : I → A) (i : I) : A := ∑ j, U.val i j • x j

theorem orthogonal_col (i j : I) :
    ∑ k, U.val k i * U.val k j = if i = j then 1 else 0 := by
  have h := congrArg (fun M : Matrix I I ℝ => M i j) (mem_unitaryGroup_iff'.mp U.property)
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem basis_dot (x y : I → A) :
    ∑ i, changeBasis U x i * changeBasis U y i = ∑ i, x i * y i := by
  simp only [changeBasis, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, orthogonal_col]

theorem basis_eval (x : I → ℝ) (y : I → A) :
    ∑ i, changeBasis U x i • changeBasis U y i = ∑ i, x i • y i := by
  simp only [changeBasis, Finset.sum_smul]
  simp only [Finset.smul_sum, smul_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have he (k j : I) :
      ((U.val k i * x i) * U.val k j) • y j =
        (U.val k i * U.val k j) • x i • y j := by rw [smul_smul]; ring_nf
  simp [he, ← Finset.sum_smul, orthogonal_col]

/-- A basis change that preserves an eigenvalue table. -/
def Block (eig : I → ℝ) : Prop := ∀ i j, U.val i j ≠ 0 → eig i = eig j

theorem Block.smul {U : Matrix.unitaryGroup I ℝ} {e : I → ℝ} (h : Block U e)
    (g : ℝ → ℝ) (x : I → A) (i : I) :
    g (e i) • changeBasis U x i = changeBasis U (fun j => g (e j) • x j) i := by
  rw [changeBasis,changeBasis,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : U.val i j = 0
  · simp [hij]
  rw [h i j hij,smul_comm]

def extEntry : Option I → Option I → ℝ
  | none, none => 1
  | some i, some j => U.val i j
  | _, _ => 0

def extend : Matrix.unitaryGroup (Option I) ℝ := by
  refine ⟨Matrix.of (extEntry U),?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_option, extEntry, Matrix.one_apply, Ladder.orthogonal_row]

theorem changeBasis_none (x : Option I → A) : changeBasis (extend U) x none = x none := by
  simp [changeBasis,Fintype.sum_option,extend,extEntry]

theorem changeBasis_some (x : Option I → A) (i : I) :
    changeBasis (extend U) x (some i) = changeBasis U (fun j => x (some j)) i := by
  simp [changeBasis,Fintype.sum_option,extend,extEntry]

/-- The table of triple products in the new orthonormal bases. -/
def tensor (G : J → I → I → ℝ) (a : J) (i j : I) : ℝ :=
  changeBasis V (fun b => changeBasis U (fun p => changeBasis U (G b p) j) i) a

def contract (G : J → I → I → ℝ) (x : I → A) (a : J) : A :=
  ∑ i, ∑ j, G a i j • (x i * x j)



theorem quad (c : I → I → ℝ) (x : I → A) :
    ∑ i, ∑ j, changeBasis U (fun p => changeBasis U (c p) j) i •
      (changeBasis U x i * changeBasis U x j) =
    ∑ i, ∑ j, c i j • (x i * x j) := by
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => c i j • (x i * x j))]
  have h (j : I) :
      ∑ i, changeBasis U (fun p => changeBasis U (c p) j) i •
        (changeBasis U x i * changeBasis U x j) =
      ∑ i, changeBasis U (c i) j • (x i * changeBasis U x j) := by
    simp only [← smul_mul_assoc, ← Finset.sum_mul, basis_eval]
  simp_rw [h]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => c i j • (x i * x j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← mul_smul_comm, ← Finset.mul_sum, basis_eval]

theorem contract_tensor (G : J → I → I → ℝ) (x : I → A) :
    contract (tensor U V G) (changeBasis U x) = changeBasis V (contract G x) := by
  funext a
  unfold contract tensor
  conv_lhs =>
    enter [2,i,2,j,1]
    rw [changeBasis]
  simp only [Finset.sum_smul, smul_assoc]
  rw [show (∑ i, ∑ j, ∑ b, V.val a b • changeBasis U (fun p => changeBasis U (G b p) j) i •
       (changeBasis U x i * changeBasis U x j)) =
      ∑ b, V.val a b • ∑ i, ∑ j, changeBasis U (fun p => changeBasis U (G b p) j) i •
       (changeBasis U x i * changeBasis U x j) from by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm (s := Finset.univ (α := J))]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  simp only [quad]
  rfl


theorem tensor_weight {e : I → ℝ} {f : J → ℝ} (hU : Block U e) (hV : Block V f)
    (G : J → I → I → ℝ) :
    (fun a i j => (1 + f a/2 - e i - e j) * tensor U V G a i j) =
      tensor U V (fun b p q => (1 + f b/2 - e p - e q) * G b p q) := by
  funext a i j
  simp only [tensor, changeBasis, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  by_cases hb : V.val a b = 0
  · simp [hb]
  by_cases hp : U.val i p = 0
  · simp [hp]
  by_cases hq : U.val j q = 0
  · simp [hq]
  rw [hV _ _ hb,hU _ _ hp,hU _ _ hq]
  ring

theorem weighted_dot {e : I → ℝ} (hU : Block U e) (x y : I → A) :
    ∑ i, (1+e i)⁻¹ • (changeBasis U x i * changeBasis U y i) =
      ∑ i, (1+e i)⁻¹ • (x i * y i) := by
  simp only [← smul_mul_assoc, hU.smul (fun t => (1+t)⁻¹), basis_dot]

theorem weighted_eval {e : I → ℝ} (hU : Block U e) (x : I → ℝ) (y : I → A) :
    ∑ i, (1+e i)⁻¹ • ((2 * changeBasis U x i) • changeBasis U y i) =
      ∑ i, (1+e i)⁻¹ • ((2 * x i) • y i) := by
  have h (a b : ℝ) (c : A) :
      a • ((2 * b) • c) = 2 • (b • a • c) := by
    rw [mul_smul, smul_comm a, smul_comm a, two_smul ℕ, two_smul ℝ]
  simp only [h, ← Finset.smul_sum, hU.smul (fun t => (1+t)⁻¹), basis_eval]

end ProofAtlas.Nirenberg.Spectral.Rebase
