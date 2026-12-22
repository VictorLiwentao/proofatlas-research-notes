module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Finite Hermite matrices for the Nirenberg spectral test

Work with a box of indices, each coordinate from zero through `m+8`. This permits
a finite tensor product diagonalization before restriction to total degree `m`.
The resulting quadrature gives an upper bound without Gaussian integration.
-/

@[expose] public noncomputable section

open Matrix

namespace ProofAtlas.Nirenberg.Spectral

section Tensor

variable {D L : Type*} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]

/-- Matrix of the tensor product over the individual coordinates. -/
def tensor (A : D → Matrix L L ℝ) : Matrix (D → L) (D → L) ℝ :=
  Matrix.of fun x y => ∏ j, A j (x j) (y j)

omit [DecidableEq L] in
theorem tensor_mul (A B : D → Matrix L L ℝ) :
    tensor (fun j => A j * B j) = tensor A * tensor B := by
  ext x y
  simp only [tensor, of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (κ := fun _ : D => L) fun j k => A j (x j) k * B j k (y j)

omit [DecidableEq D] [Fintype L] [DecidableEq L] in
theorem tensor_star (A : D → Matrix L L ℝ) :
    tensor (fun j => star (A j)) = star (tensor A) := by
  ext
  simp [tensor]

omit [DecidableEq D] [Fintype L] in
theorem tensor_diag (v : D → L → ℝ) :
    tensor (fun j => diagonal (v j)) = diagonal (fun x => ∏ j, v j (x j)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensor]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  rw [Matrix.diagonal_apply_ne _ h]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (diagonal_apply_ne _ hj)

omit [DecidableEq D] [Fintype L] in
theorem tensor_one : tensor (fun _ : D => (1 : Matrix L L ℝ)) = 1 := by
  simpa using tensor_diag (fun (_ : D) (_ : L) => (1 : ℝ))

/-- The same orthogonal change of coordinates in each tensor factor. -/
def tensorUnitary (D : Type*) [Fintype D] [DecidableEq D] (U : Matrix.unitaryGroup L ℝ) :
    Matrix.unitaryGroup (D → L) ℝ :=
  ⟨tensor (fun _ => U.val), by
    rw [Matrix.mem_unitaryGroup_iff, ← tensor_star, ← tensor_mul]
    simpa only [Matrix.mem_unitaryGroup_iff.mp U.property] using (tensor_one (D := D) (L := L))⟩

/-- Functional calculus on a real diagonal, after an orthogonal transformation. -/
def spectralMap (U : Matrix.unitaryGroup L ℝ) : (L → ℝ) →ₐ[ℝ] Matrix L L ℝ :=
  (Unitary.conjStarAlgAut ℝ _ U).toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom ℝ)

theorem spectralMap_apply (U : Matrix.unitaryGroup L ℝ) (f : L → ℝ) :
    spectralMap U f = U.val * diagonal f * star U.val := rfl

theorem spectralMap_self (A : Matrix L L ℝ) (h : A.IsHermitian) :
    spectralMap h.eigenvectorUnitary h.eigenvalues = A := by
  simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
    spectralMap_apply] using h.spectral_theorem.symm

theorem spectralMap_hermitian (U : Matrix.unitaryGroup L ℝ) (f : L → ℝ) :
    (spectralMap U f).IsHermitian :=
  isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_of_self_adjoint _ (by
    exact star_trivial _))

theorem tensor_spectralMap (U : Matrix.unitaryGroup L ℝ) (v : D → L → ℝ) :
    tensor (fun j => spectralMap U (v j)) =
      spectralMap (tensorUnitary D U) (fun x => ∏ j, v j (x j)) := by
  simp only [spectralMap_apply, tensor_mul, tensor_star, tensor_diag, tensorUnitary]

/-- Apply a single matrix in coordinate `j`. -/
def act (A : Matrix L L ℝ) (j : D) : Matrix (D → L) (D → L) ℝ :=
  tensor (fun k => if j = k then A else 1)

theorem act_diagonalization (A : Matrix L L ℝ) (h : A.IsHermitian) (j : D) :
    act A j = spectralMap (tensorUnitary D h.eigenvectorUnitary)
      (fun x => h.eigenvalues (x j)) := by
  let v := fun k : D => if j = k then h.eigenvalues else 1
  have hact : (fun k => if j = k then A else 1) =
      fun k => spectralMap h.eigenvectorUnitary (v k) := by
    funext k
    by_cases h' : j = k <;> simp [v, h', spectralMap_self]
  rw [act, hact, tensor_spectralMap]
  congr 1
  funext x
  simp only [v, ite_apply, Pi.one_apply]
  exact Fintype.prod_ite_eq j (fun i => h.eigenvalues (x i))

end Tensor


section Compression

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

/-- Weights for a compressed Rayleigh quotient, before normalization. -/
def mass (U : Matrix.unitaryGroup L ℝ) (e : B → L) (x : B → ℝ) (k : L) : ℝ :=
  (x ᵥ* U.val.submatrix e id) k ^ 2

omit [DecidableEq B] in
theorem mass_nonneg (U : Matrix.unitaryGroup L ℝ) (e : B → L) (x : B → ℝ) (k : L) :
    0 ≤ mass U e x k := sq_nonneg _

omit [DecidableEq B] in
theorem compressed_quadratic (U : Matrix.unitaryGroup L ℝ) (f : L → ℝ) (e : B → L)
    (x : B → ℝ) :
    x ⬝ᵥ ((spectralMap U f).submatrix e e *ᵥ x) = ∑ k, f k * mass U e x k := by
  rw [spectralMap_apply, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    submatrix_mul _ _ e id e Function.bijective_id,
    submatrix_mul _ _ e id id Function.bijective_id, submatrix_id_id]
  change x ⬝ᵥ ((U.val.submatrix e id * diagonal f * (U.val.submatrix e id)ᵀ) *ᵥ x) = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal, mass]
  ring

theorem mass_total (U : Matrix.unitaryGroup L ℝ) (e : B → L) (he : Function.Injective e)
    (x : B → ℝ) :
    ∑ k, mass U e x k = x ⬝ᵥ x := by
  simpa only [map_one, submatrix_one e he, one_mulVec, Pi.one_apply, one_mul]
    using (compressed_quadratic U 1 e x).symm

theorem compressed_quadratic_le (U : Matrix.unitaryGroup L ℝ) (f : L → ℝ)
    (e : B → L) (he : Function.Injective e) (x : B → ℝ) {c : ℝ} (h : ∀ k, f k ≤ c) :
    x ⬝ᵥ ((spectralMap U f).submatrix e e *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  rw [compressed_quadratic, ← mass_total U e he, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (mass_nonneg ..)

omit [DecidableEq B] in
theorem dot_self_pos {x : B → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) <|
    Ne.symm (mt dotProduct_self_eq_zero.mp hx)

/-- Largest eigenvalue of a nonempty real symmetric matrix. -/
def largest [Nonempty B] {A : Matrix B B ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

theorem largest_congr [Nonempty B] {A A' : Matrix B B ℝ} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) (h : A = A') : largest hA = largest hA' := by
  subst A'
  rfl

theorem largest_spec [Nonempty B] {A : Matrix B B ℝ} (hA : A.IsHermitian) :
    IsGreatest {r | ∃ x : B → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x)}
      (largest hA) := by
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
    have hx := (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
    refine ⟨_, hx, (eq_div_iff (dot_self_pos hx).ne').mpr ?_⟩
    rw [hA.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
    exact congrArg (· * _) hi
  · rintro r ⟨x, hx, rfl⟩
    apply (div_le_iff₀ (dot_self_pos hx)).mpr
    have h : ∀ k, hA.eigenvalues k ≤ largest hA :=
      fun k => Finset.le_sup' hA.eigenvalues (Finset.mem_univ k)
    simpa only [spectralMap_self, submatrix_id_id] using
      compressed_quadratic_le hA.eigenvectorUnitary hA.eigenvalues id Function.injective_id x h

theorem shifted_largest_spec [Nonempty B] (U : Matrix.unitaryGroup L ℝ)
    (f : L → ℝ) (e : B → L) (he : Function.Injective e) (c : ℝ) :
    IsGreatest {r | ∃ x : B → ℝ, x ≠ 0 ∧
      r = (∑ k, (f k - c) * mass U e x k) / (x ⬝ᵥ x)}
      (largest ((spectralMap_hermitian U f).submatrix e) - c) := by
  have h := largest_spec ((spectralMap_hermitian U f).submatrix e)
  have aux (x : B → ℝ) (hx : x ≠ 0) :
      (∑ k, (f k - c) * mass U e x k) / (x ⬝ᵥ x) =
      (x ⬝ᵥ ((spectralMap U f).submatrix e e *ᵥ x)) / (x ⬝ᵥ x) - c := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mass_total U e he,
      ← compressed_quadratic, sub_div, mul_div_cancel_right₀ c (dot_self_pos hx).ne']
  constructor
  · obtain ⟨x, hx, h'⟩ := h.1
    exact ⟨x, hx, by rw [aux x hx, h']⟩
  · rintro r ⟨x, hx, rfl⟩
    rw [aux x hx]
    exact sub_le_sub (h.2 ⟨x, hx, rfl⟩) le_rfl

end Compression


/-- The one-coordinate Jacobi matrix with basis vectors indexed by degrees `0,...,q-1`. -/
def jacobi (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun x y =>
    (if x.val = y.val + 1 then Real.sqrt x.val else 0) +
    (if y.val = x.val + 1 then Real.sqrt y.val else 0)

theorem jacobi_hermitian (q : ℕ) : (jacobi q).IsHermitian := by
  ext x y
  simp [jacobi, add_comm]

/-- Input data at a level. The indices `I`, `J`, `L` run over harmonics through degrees
`n`, `2n`, `4n` respectively. The two arrays of triple integrals are used in order.
These are arguments of the matrix formula, so the finite algebra does not need any
assumptions about the sphere. -/
structure Data (I J L : Type*) where
  zeroMode : J
  eig₁ : I → ℝ
  eig₂ : J → ℝ
  eig₄ : L → ℝ
  triple₂ : J → I → I → ℝ
  triple₄ : L → J → J → ℝ
  target : L → ℝ

namespace Data

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L] [DecidableEq J]
    (d : Data I J L) (n : ℕ)

section Polynomials

variable {A : Type*} [Ring A] [Algebra ℝ A] (X : Option I → A)

/-- Coordinate `none` is the scalar coordinate denoted by a star in the paper. -/
def a : A := (n : ℝ)⁻¹ • X none
def c (i : I) : A := ((n : ℝ) * (1 + d.eig₁ i))⁻¹ • X (some i)

/-- Equation (1.4). -/
def V (i : J) : A :=
  (if i = d.zeroMode then (a n X)^2 else 0) +
    ∑ p, ∑ q, (d.triple₂ i p q) • (d.c n X p * d.c n X q)

/-- Equation (1.5). -/
def R (i : L) : A :=
  ∑ p, ∑ q, ((1 + d.eig₄ i / 2 - d.eig₂ p - d.eig₂ q) * d.triple₄ i p q) •
    (d.V n X p * d.V n X q)

/-- The polynomial in (1.6), before either projection. -/
def unshifted : A :=
  (a n X)^2 + (n : ℝ) • ∑ i,
    (1 + d.eig₄ i)⁻¹ • ((2 * d.target i) • d.R n X i - (d.R n X i)^2)

theorem map_unshifted {A' : Type*} [Ring A'] [Algebra ℝ A'] (f : A →ₐ[ℝ] A') :
    f (d.unshifted n X) = d.unshifted n (f ∘ X) := by
  simp only [unshifted, R, V, a, c, Function.comp_apply, map_add, map_sub, map_smul,
    map_mul, map_pow, map_sum, apply_ite f, map_zero]

end Polynomials

/-- The scalar shift in the largest eigenvalue test. -/
def offset : ℝ := (n : ℝ) * ∑ i, (d.target i)^2 / (1 + d.eig₄ i)

/-- The pointwise penalized objective from Section 3. -/
def score (z : Option I → ℝ) : ℝ :=
  (a n z)^2 - (n : ℝ) * ∑ i, (d.R n z i - d.target i)^2 / (1 + d.eig₄ i)

theorem complete_square (z : Option I → ℝ) :
    d.unshifted n z - d.offset n = d.score n z := by
  simp only [unshifted, offset, score, smul_eq_mul]
  rw [add_sub_assoc, ← mul_sub, ← Finset.sum_sub_distrib]
  have aux (i : L) :
      (1 + d.eig₄ i)⁻¹ * (2 * d.target i * d.R n z i - (d.R n z i)^2) -
        (d.target i)^2 / (1 + d.eig₄ i) =
      -((d.R n z i - d.target i)^2 / (1 + d.eig₄ i)) := by
    simp only [div_eq_mul_inv]
    ring
  simp_rw [aux, Finset.sum_neg_distrib, mul_neg, sub_eq_add_neg]

variable [DecidableEq I]

/-- Each index has room for eight additional raising steps beyond `m = n³`. -/
abbrev Box (I : Type*) (n : ℕ) := Option I → Fin (n^3 + 9)

/-- Basis of the compressed space. -/
abbrev Low (I : Type*) [Fintype I] (n : ℕ) :=
  {x : Box I n // ∑ j, (x j).val ≤ n^3}

instance low_nonempty (I : Type*) [Fintype I] (n : ℕ) : Nonempty (Low I n) :=
  ⟨⟨fun _ => 0, by simp⟩⟩

/-- Perform every multiplication in the large box, then compress. -/
def testMatrix : Matrix (Low I n) (Low I n) ℝ :=
  (d.unshifted n (act (jacobi (n^3 + 9)))).submatrix Subtype.val Subtype.val

/-- Nodes in the finite quadrature. -/
def node (x : Box I n) (j : Option I) : ℝ :=
  (jacobi_hermitian _).eigenvalues (x j)

def transform (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) : Matrix.unitaryGroup (Box I n) ℝ :=
  tensorUnitary (Option I) (jacobi_hermitian _).eigenvectorUnitary

/-- The matrix as the restriction of a diagonal form in a product eigenbasis. -/
theorem testMatrix_eq :
    d.testMatrix n =
      (spectralMap (transform I n) (fun x => d.unshifted n (node n x))).submatrix
        Subtype.val Subtype.val := by
  let Y : Option I → Box I n → ℝ := fun j x => node n x j
  have hact : (act (jacobi (n^3 + 9)) : Option I → Matrix (Box I n) (Box I n) ℝ) =
      spectralMap (transform I n) ∘ Y := by
    funext j
    exact act_diagonalization _ (jacobi_hermitian _) j
  have heval : d.unshifted n Y = fun x => d.unshifted n (node n x) := by
    funext x
    exact d.map_unshifted n Y (Pi.evalAlgHom ℝ (fun _ => ℝ) x)
  rw [testMatrix, hact, ← map_unshifted, heval]

theorem testMatrix_hermitian : (d.testMatrix n).IsHermitian := by
  rw [testMatrix_eq]
  exact (spectralMap_hermitian _ _).submatrix _

/-- The shifted largest eigenvalue `ρₙ`. -/
def rho : ℝ := largest (d.testMatrix_hermitian n) - d.offset n

/-- Finite quadrature analogue of Lemma 3.1, including attainment by a nonzero vector. -/
theorem rho_rayleigh :
    IsGreatest {r | ∃ x : Low I n → ℝ, x ≠ 0 ∧
      r = (∑ k, d.score n (node n k) * mass (transform I n) Subtype.val x k) / (x ⬝ᵥ x)}
      (d.rho n) := by
  have h := shifted_largest_spec (transform I n) (fun k => d.unshifted n (node n k))
      (Subtype.val : Low I n → Box I n) Subtype.val_injective (d.offset n)
  simp_rw [complete_square] at h
  unfold rho
  rw [largest_congr (d.testMatrix_hermitian n)
    ((spectralMap_hermitian _ _).submatrix _) (d.testMatrix_eq n)]
  exact h


/-- Every nonzero coefficient vector supplies a lower certificate for the shifted score. -/
theorem lower_certificate (x : Low I n → ℝ) (hx : x ≠ 0) {b : ℝ}
    (h : b * (x ⬝ᵥ x) ≤ ∑ k, d.score n (node n k) * mass (transform I n) Subtype.val x k) :
    b ≤ d.rho n :=
  ((le_div_iff₀ (dot_self_pos hx)).mpr h).trans ((d.rho_rayleigh n).2 ⟨x, hx, rfl⟩)

/-- The finite assertion used in Proposition 3.2. A single point beats or ties the
shifted largest eigenvalue. There is no loss of `1/n` in this formulation. -/
theorem exists_node_ge_rho :
    ∃ k : Box I n, d.rho n ≤ d.score n (node n k) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k : Box I n => d.score n (node n k)) Finset.univ_nonempty
  obtain ⟨x, hx, h⟩ := (d.rho_rayleigh n).1
  refine ⟨k, ?_⟩
  rw [h, div_le_iff₀ (dot_self_pos hx), ← mass_total (transform I n)
    (Subtype.val : Low I n → Box I n) Subtype.val_injective, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hk i hi) (mass_nonneg ..)

end Data


/-! ## Stability under enlarging the box

A column starting in the box through degree `s` cannot reach outside the box
through `s+r` after at most `r` shifts. This invariant is preserved by multiplication
with the budgets added. It controls every intermediate summation index. -/

section Stability

variable {D : Type*} {q Q r t : ℕ}

def below (s : ℕ) (x : D → Fin q) : Prop := ∀ j, (x j).val ≤ s

def embed (h : q ≤ Q) (x : D → Fin q) : D → Fin Q := fun j => Fin.castLE h (x j)

theorem embed_injective (h : q ≤ Q) : Function.Injective (embed (D := D) h) := by
  intro x y hx
  funext j
  exact Fin.castLE_injective h (congrFun hx j)

theorem preimage_below (h : q ≤ Q) {s : ℕ} (hs : s < q) {x : D → Fin Q} (hx : below s x) :
    ∃ y : D → Fin q, embed h y = x ∧ below s y :=
  ⟨fun j => ⟨(x j).val, (hx j).trans_lt hs⟩, rfl, hx⟩

abbrev BoxMatrix (D : Type*) (q : ℕ) := Matrix (D → Fin q) (D → Fin q) ℝ

structure Stable (h : q ≤ Q) (r : ℕ) (A : BoxMatrix D q) (B : BoxMatrix D Q) : Prop where
  support : ∀ s, s + r < q → ∀ y, below s y → ∀ x, B x (embed h y) ≠ 0 → below (s+r) x
  entries : ∀ s, s + r < q → ∀ y, below s y → ∀ x, B (embed h x) (embed h y) = A x y

namespace Stable

variable {h : q ≤ Q} {A C : BoxMatrix D q} {B E : BoxMatrix D Q}

theorem weaken (hab : Stable h r A B) (hrt : r ≤ t) : Stable h t A B := by
  constructor
  · intro s hs y hy x hx j
    exact (hab.support s (by omega) y hy x hx j).trans (Nat.add_le_add_left hrt s)
  · intro s hs y hy x
    exact hab.entries s (by omega) y hy x

theorem zero (h : q ≤ Q) (r : ℕ) : Stable h r (0 : BoxMatrix D q) 0 := by
  constructor <;> simp

theorem smul (hab : Stable h r A B) (z : ℝ) : Stable h r (z • A) (z • B) := by
  constructor
  · intro s hs y hy x hx
    exact hab.support s hs y hy x (by intro he; simp [he] at hx)
  · intro s hs y hy x
    rw [Matrix.smul_apply, Matrix.smul_apply, hab.entries s hs y hy x]

theorem add (hab : Stable h r A B) (hce : Stable h r C E) : Stable h r (A + C) (B + E) := by
  constructor
  · intro s hs y hy x hx
    by_cases hb : B x (embed h y) = 0
    · exact hce.support s hs y hy x (by simpa [hb] using hx)
    · exact hab.support s hs y hy x hb
  · intro s hs y hy x
    rw [Matrix.add_apply, Matrix.add_apply, hab.entries s hs y hy x, hce.entries s hs y hy x]

theorem sub (hab : Stable h r A B) (hce : Stable h r C E) : Stable h r (A - C) (B - E) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hab.add (hce.smul (-1))

theorem sum {ι : Type*} [Fintype ι] {f : ι → BoxMatrix D q} {g : ι → BoxMatrix D Q}
    (hfg : ∀ i, Stable h r (f i) (g i)) : Stable h r (∑ i, f i) (∑ i, g i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using (zero (D := D) h r)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hfg i).add ih

variable [Fintype D] [DecidableEq D]

theorem mul (hab : Stable h r A B) (hce : Stable h t C E) :
    Stable h (r + t) (A * C) (B * E) := by
  constructor
  · intro s hs y hy x hx
    rw [Matrix.mul_apply] at hx
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hz' := hce.support s (by omega) y hy z (right_ne_zero_of_mul hz)
    obtain ⟨w, rfl, hw⟩ := preimage_below h (by omega) hz'
    rw [show s + (r + t) = s + t + r by omega]
    exact hab.support (s + t) (by omega) w hw x (left_ne_zero_of_mul hz)
  · intro s hs y hy x
    rw [Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective (embed h) (embed_injective h) _ _ ?_ ?_
    · intro z hz
      by_contra hne
      have hz' := hce.support s (by omega) y hy z (right_ne_zero_of_mul hne)
      obtain ⟨w, hw, _⟩ := preimage_below h (by omega) hz'
      exact hz ⟨w, hw⟩
    · intro z
      rw [← hce.entries s (by omega) y hy z]
      by_cases hz : E (embed h z) (embed h y) = 0
      · simp [hz]
      have hz' := hce.support s (by omega) y hy (embed h z) hz
      rw [hab.entries (s+t) (by omega) z hz' x]

theorem sq (hab : Stable h r A B) : Stable h (r + r) (A^2) (B^2) := by
  rw [pow_two, pow_two]
  exact hab.mul hab

theorem jacobi_act (h : q ≤ Q) (j : D) :
    Stable h 1 (act (jacobi q) j) (act (jacobi Q) j) := by
  constructor
  · intro s _ y hy x hx k
    unfold act tensor at hx
    rw [of_apply] at hx
    have hk := Finset.prod_ne_zero_iff.mp hx k (Finset.mem_univ k)
    dsimp only at hk
    have hyk : ((embed h y) k).val ≤ s := hy k
    by_cases hj : j = k
    · rw [ite_eq_left hj, jacobi, of_apply] at hk
      by_contra! hgt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at hk
      contradiction
    · rw [ite_eq_right hj, Matrix.one_apply] at hk
      have hxy : x k = embed h y k := by
        by_contra hne
        simp [hne] at hk
      rw [hxy]
      omega
  · intro s _ y _ x
    simp only [act, tensor, of_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hj : j = k
    · rw [ite_eq_left hj, ite_eq_left hj]
      rfl
    · rw [ite_eq_right hj, ite_eq_right hj, Matrix.one_apply, Matrix.one_apply]
      simp [embed, (Fin.castLE_injective h).eq_iff]

end Stable
end Stability


namespace Data

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L] [DecidableEq J]
    [DecidableEq I] (d : Data I J L) (n : ℕ) {q Q : ℕ}

theorem unshifted_stable (h : q ≤ Q) :
    Stable h 8 (d.unshifted n (act (jacobi q))) (d.unshifted n (act (jacobi Q))) := by
  have ha : Stable h 1 (a n (act (jacobi q) : Option I → _))
      (a n (act (jacobi Q))) := (Stable.jacobi_act h none).smul _
  have hc (i : I) : Stable h 1 (d.c n (act (jacobi q)) i) (d.c n (act (jacobi Q)) i) :=
    (Stable.jacobi_act h (some i)).smul _
  have hv (i : J) : Stable h 2 (d.V n (act (jacobi q)) i) (d.V n (act (jacobi Q)) i) := by
    unfold V
    apply Stable.add
    · by_cases hi : i = d.zeroMode
      · simp only [ite_eq_left hi]
        exact ha.sq
      · simp only [ite_eq_right hi]
        exact Stable.zero h 2
    · exact Stable.sum fun p => Stable.sum fun w => ((hc p).mul (hc w)).smul _
  have hr (i : L) : Stable h 4 (d.R n (act (jacobi q)) i) (d.R n (act (jacobi Q)) i) :=
    Stable.sum fun p => Stable.sum fun w => ((hv p).mul (hv w)).smul _
  unfold unshifted
  exact (ha.sq.weaken (by decide : 1 + 1 ≤ 8)).add <|
    (Stable.sum fun i => ((((hr i).smul _).weaken (by decide : 4 ≤ 8)).sub
      (hr i).sq).smul _).smul _

/-- In the compressed matrix, any larger upper cutoff on the individual Hermite
degrees gives identical entries. -/
theorem testMatrix_enlarge (h : n^3 + 9 ≤ Q) :
    (d.unshifted n (act (jacobi Q))).submatrix
        (fun x : Low I n => embed h x.val) (fun x : Low I n => embed h x.val) =
      d.testMatrix n := by
  ext x y
  have hy : below (n^3) y.val := by
    intro j
    exact (Finset.single_le_sum (f := fun k => (y.val k).val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans y.property
  exact (d.unshifted_stable n h).entries _ (by omega) y.val hy x.val

end Data

end ProofAtlas.Nirenberg.Spectral

/-! # Translations in one finite Hermite coordinate

These estimates use the lowering matrix and a truncated coherent vector to
control centered moments of the finite quadrature in the product eigenbasis.
They keep all truncation errors and the upper boundary of the finite matrix.
-/

namespace ProofAtlas.Nirenberg.Spectral.Coherent

variable {q : ℕ} (μ : ℝ)

def down (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => if j.val = i.val + 1 then Real.sqrt j.val else 0

theorem jacobi_split : jacobi q = (down q)ᵀ + down q := by
  ext
  rfl

theorem down_apply (v : Fin q → ℝ) (i : Fin q) :
    (down q *ᵥ v) i =
      if h : i.val + 1 < q then Real.sqrt (i.val + 1) * v ⟨i.val + 1, h⟩ else 0 := by
  rw [mulVec_apply, dotProduct]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i.val+1,h⟩ : Fin q)]
    · simp [down, Matrix.row]
    · intro j _ hj
      have hne : j.val ≠ i.val + 1 := fun h' => hj (Fin.ext h')
      simp [down, Matrix.row, hne]
    · simp
  next h =>
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : j.val ≠ i.val + 1 := by omega
    simp [down, Matrix.row, hne]

theorem up_apply (v : Fin q → ℝ) (i : Fin q) :
    ((down q)ᵀ *ᵥ v) i =
      if h : 0 < i.val then Real.sqrt i.val * v ⟨i.val - 1, by omega⟩ else 0 := by
  rw [mulVec_apply, dotProduct]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i.val - 1,by omega⟩ : Fin q)]
    · simp [down, Matrix.row, Nat.sub_add_cancel h]
    · intro j _ hj
      have hne : i.val ≠ j.val + 1 := by
        intro h'
        apply hj
        ext
        dsimp
        omega
      simp [down, Matrix.row, hne]
    · simp
  next h =>
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : i.val ≠ j.val + 1 := by omega
    simp [down, Matrix.row, hne]

theorem up_down (v : Fin q → ℝ) (i : Fin q) :
    ((down q)ᵀ *ᵥ (down q *ᵥ v)) i = i.val * v i := by
  rw [up_apply]
  split
  next h =>
    rw [down_apply]
    simp only [← Nat.cast_add_one, Nat.sub_add_cancel h, dite_true, i.isLt, Fin.eta]
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  next h =>
    simp [show i.val = 0 by omega]

theorem down_up (v : Fin q → ℝ) (h : ∀ i : Fin q, q ≤ i.val + 1 → v i = 0) (i : Fin q) :
    (down q *ᵥ ((down q)ᵀ *ᵥ v)) i = (i.val + 1) * v i := by
  rw [down_apply]
  split
  next h' =>
    rw [up_apply]
    simp only [Nat.succ_pos, dite_true, Nat.add_sub_cancel, Fin.eta, Nat.cast_add,
      Nat.cast_one]
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  next h' =>
    rw [h i (by omega), mul_zero]

def centered (q : ℕ) := jacobi q - μ • (1 : Matrix (Fin q) (Fin q) ℝ)

theorem centered_apply (v : Fin q → ℝ) :
    centered μ q *ᵥ v = (down q)ᵀ *ᵥ v + down q *ᵥ v - μ • v := by
  rw [centered, sub_mulVec, jacobi_split, add_mulVec, smul_mulVec, one_mulVec]

theorem down_centered (v : Fin q → ℝ) (h : ∀ i : Fin q, q ≤ i.val + 1 → v i = 0) :
    down q *ᵥ (centered μ q *ᵥ v) = (centered μ q *ᵥ (down q *ᵥ v)) + v := by
  rw [centered_apply, centered_apply, mulVec_sub, mulVec_add, mulVec_smul]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, down_up v h, up_down, smul_eq_mul]
  ring


def cutoff (r : ℕ) (v : Fin q → ℝ) : Prop := ∀ i : Fin q, r < i.val → v i = 0

theorem centered_cutoff {r : ℕ} {v : Fin q → ℝ} (hv : cutoff r v) :
    cutoff (r+1) (centered μ q *ᵥ v) := by
  intro i hi
  rw [centered_apply]
  have hu : ((down q)ᵀ *ᵥ v) i = 0 := by
    rw [up_apply]
    split
    · rw [hv _ (by dsimp; omega), mul_zero]
    · rfl
  have hd : (down q *ᵥ v) i = 0 := by
    rw [down_apply]
    split
    · rw [hv _ (by dsimp; omega), mul_zero]
    · rfl
  simp [hu, hd, hv i (by omega)]

theorem power_cutoff {r : ℕ} {v : Fin q → ℝ} (hv : cutoff r v) (k : ℕ) :
    cutoff (r+k) ((centered μ q)^k *ᵥ v) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact centered_cutoff μ ih

theorem down_power {r : ℕ} {v : Fin q → ℝ} (hv : cutoff r v)
    (k : ℕ) (hk : r + k + 1 < q) :
    down q *ᵥ ((centered μ q)^(k+1) *ᵥ v) =
      (centered μ q)^(k+1) *ᵥ (down q *ᵥ v) + ((k+1 : ℕ) : ℝ) • ((centered μ q)^k *ᵥ v) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, one_mulVec, Nat.cast_one, one_smul]
    exact down_centered μ v fun i hi => hv i (by omega)
  | succ k ih =>
    have hs : ∀ i : Fin q, q ≤ i.val + 1 → ((centered μ q)^(k+1) *ᵥ v) i = 0 :=
      fun i hi => power_cutoff μ hv (k+1) i (by omega)
    rw [pow_succ' _ (k+1), ← mulVec_mulVec, down_centered μ _ hs, ih (by omega),
        mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_mulVec v _ (_^k), ← pow_succ' _ k,
        Nat.cast_add_one (k+1), add_smul, one_smul, add_assoc]

theorem centered_symm : (centered μ q).IsSymm := by
  unfold centered
  rw [jacobi_split]
  exact show ((down q)ᵀ + down q - μ • 1)ᵀ = _ by
    rw [transpose_sub, transpose_add, transpose_transpose, transpose_smul, transpose_one,
      add_comm]

def moment (v : Fin q → ℝ) (k : ℕ) := v ⬝ᵥ ((centered μ q)^k *ᵥ v)

theorem moment_recurrence {r : ℕ} {v : Fin q → ℝ} (hv : cutoff r v)
    (k : ℕ) (hk : r + k + 1 < q) :
    moment μ v (k+2) = ((k+1 : ℕ) : ℝ) * moment μ v k +
      2 * (((centered μ q)^(k+1) *ᵥ v) ⬝ᵥ (down q *ᵥ v - (μ/2) • v)) := by
  have hs : ((centered μ q)^(k+1)).IsSymm := (centered_symm μ).pow _
  have hs' : (centered μ q).IsSymm := centered_symm μ
  unfold moment
  rw [pow_succ' _ (k+1), ← mulVec_mulVec, hs'.dotProduct_mulVec_comm, centered_apply,
    dotProduct_sub, dotProduct_add, dotProduct_transpose_mulVec, down_power μ hv k hk,
    dotProduct_add, hs.dotProduct_mulVec_comm, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_comm (down q *ᵥ v)]
  simp only [smul_eq_mul]
  ring


/-- Coefficients of the exponential translation, up to a common factor. -/
def coeff : ℕ → ℝ
  | 0 => 1
  | k+1 => (μ/2) * coeff k / Real.sqrt (k + 1)

def state (q r : ℕ) (i : Fin q) : ℝ := if i.val ≤ r then coeff μ i.val else 0

theorem state_cutoff (r : ℕ) : cutoff r (state μ q r) :=
  fun _ hi => ite_eq_right (not_le.mpr hi)

theorem state_nonzero {r : ℕ} (hr : r < q) : state μ q r ≠ 0 := by
  intro h
  have h' := congrFun h ⟨0, by omega⟩
  simp [state, coeff] at h'

theorem state_error {r : ℕ} (hr : r < q) :
    down q *ᵥ state μ q r - (μ/2) • state μ q r =
      Pi.single ⟨r,hr⟩ (-(μ/2) * coeff μ r) := by
  funext i
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, down_apply, Pi.single_apply]
  by_cases hi : i.val < r
  · have hine : i ≠ ⟨r,hr⟩ := by
      intro h
      rw [h] at hi
      exact Nat.lt_irrefl _ hi
    rw [ite_eq_right hine, dite_eq_left (by omega)]
    simp only [state, hi.le, Nat.succ_le_of_lt hi, ite_true, coeff]
    have hn : Real.sqrt (i.val + 1) ≠ 0 := by positivity
    field_simp
    ring
  · have hz : (if h : i.val + 1 < q then
        Real.sqrt (i.val + 1) * state μ q r ⟨i.val + 1, h⟩ else 0) = 0 := by
      split
      · rw [state_cutoff _ _ _ (by dsimp; omega), mul_zero]
      · rfl
    rw [hz]
    by_cases hir : i = ⟨r,hr⟩
    · subst i
      simp [state]
    · have hri : r < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hi)
        (fun heq => hir (Fin.ext heq.symm))
      rw [ite_eq_right hir, state_cutoff _ _ _ hri, mul_zero, sub_zero]

theorem state_moment {r : ℕ} (k : ℕ) (hk : r + k + 1 < q) :
    moment μ (state μ q r) (k+2) = ((k+1 : ℕ) : ℝ) * moment μ (state μ q r) k -
      μ * (((centered μ q)^(k+1) *ᵥ state μ q r) ⟨r,by omega⟩) * coeff μ r := by
  rw [moment_recurrence μ (state_cutoff μ r) k hk, state_error μ (by omega), dotProduct_single]
  ring


theorem abs_entry_le (v : Fin q → ℝ) (i : Fin q) : |v i| ≤ Real.sqrt (v ⬝ᵥ v) := by
  rw [← Real.sqrt_sq_eq_abs, sq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => v j * v j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

theorem coeff_tail {t : ℕ} (hμ : μ^2 ≤ t) (w : ℕ) :
    2^w * |coeff μ (t+w)| ≤ |coeff μ t| := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hs : |μ| ≤ Real.sqrt (((t+w : ℕ) : ℝ) + 1) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) w]
    apply le_trans _ ih
    rw [pow_succ, ← Nat.add_assoc, coeff, abs_div, abs_mul, abs_div,
      abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hp : 0 < Real.sqrt (((t+w : ℕ) : ℝ) + 1) := by positivity
    calc
      _ ≤ 2^w * 2 * (Real.sqrt (((t+w : ℕ) : ℝ) + 1) / 2 * |coeff μ (t+w)| /
          Real.sqrt (((t+w : ℕ) : ℝ) + 1)) := by gcongr
      _ = _ := by field_simp

theorem centered_bound {v : Fin q → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hv : ∀ i, |v i| ≤ a) (hμ : |μ| ≤ q) (i : Fin q) :
    |(centered μ q *ᵥ v) i| ≤ 3 * q * a := by
  have hs (n : ℕ) (hn : n < q) : Real.sqrt n ≤ (q : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    have h : (n : ℝ) + 1 ≤ q := by exact_mod_cast hn
    exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hu : |((down q)ᵀ *ᵥ v) i| ≤ q * a := by
    rw [up_apply]
    split
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (hs _ i.isLt) (hv _) (abs_nonneg _) (by positivity)
    · rw [abs_zero]; positivity
  have hd : |(down q *ᵥ v) i| ≤ q * a := by
    rw [down_apply]
    split
    next h =>
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hs' := hs _ h
      push_cast at hs'
      exact mul_le_mul hs' (hv _) (abs_nonneg _) (by positivity)
    · rw [abs_zero]; positivity
  rw [centered_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hm := mul_le_mul hμ (hv i) (abs_nonneg _) (by positivity : (0:ℝ) ≤ q)
  linarith [abs_add_le (((down q)ᵀ *ᵥ v) i) ((down q *ᵥ v) i)]

theorem power_bound (v : Fin q → ℝ) (hμ : |μ| ≤ q) (k : ℕ) (i : Fin q) :
    |((centered μ q)^k *ᵥ v) i| ≤ (3 * q)^k * Real.sqrt (v ⬝ᵥ v) := by
  induction k generalizing i with
  | zero => simpa using abs_entry_le v i
  | succ k ih =>
    rw [pow_succ' _ k, ← mulVec_mulVec, pow_succ' _ k, mul_assoc]
    exact centered_bound μ (by positivity) ih hμ i


theorem moment_error {t w : ℕ} (hμ : μ^2 ≤ t) (hw : (3 * (q : ℝ))^8 ≤ 2^w)
    (k : ℕ) (hk : k ≤ 6) (h : t + w + 7 < q) :
    |moment μ (state μ q (t+w)) (k+2) -
      ((k+1 : ℕ) : ℝ) * moment μ (state μ q (t+w)) k| ≤
      state μ q (t+w) ⬝ᵥ state μ q (t+w) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have htq : (t : ℝ) ≤ q := by exact_mod_cast (show t ≤ q by omega)
  have hm : |μ| ≤ q := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  let v := state μ q (t+w)
  let a := Real.sqrt (v ⬝ᵥ v)
  have htail : 2^w * |coeff μ (t+w)| ≤ a := by
    apply (coeff_tail μ hμ w).trans
    have ht : t < q := by omega
    simpa [v, state] using (show |v ⟨t,ht⟩| ≤ a from abs_entry_le ..)
  have hM : |μ| * (3 * (q : ℝ))^(k+1) ≤ 2^w := by
    apply le_trans _ hw
    calc
      _ ≤ 3 * (q : ℝ) * (3 * (q : ℝ))^(k+1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by linarith) (by omega)
  rw [state_moment μ k (by omega), sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul,
    abs_mul]
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  calc
    _ ≤ |μ| * ((3 * (q : ℝ))^(k+1) * a) * |coeff μ (t+w)| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (power_bound μ v hm _ _)
        (abs_nonneg _)) (abs_nonneg _)
    _ = (|μ| * (3 * (q : ℝ))^(k+1)) * |coeff μ (t+w)| * a := by ring
    _ ≤ 2^w * |coeff μ (t+w)| * a := by gcongr
    _ ≤ a * a := mul_le_mul_of_nonneg_right htail ha
    _ = v ⬝ᵥ v := Real.mul_self_sqrt (dot_self_pos (state_nonzero μ (by omega))).le

/-- Uniform eighth moment of the finite translated Jacobi coordinate, including the
boundary error of the truncated vector. -/
theorem eighth_moment {t w : ℕ} (hμ : μ^2 ≤ t) (hw : (3 * (q : ℝ))^8 ≤ 2^w)
    (h : t + w + 7 < q) :
    moment μ (state μ q (t+w)) 8 ≤ 253 * (state μ q (t+w) ⬝ᵥ state μ q (t+w)) := by
  have hm (k : ℕ) (hk : k ≤ 6) := (abs_le.mp (moment_error μ hμ hw k hk h)).2
  have a := hm 0 (by decide)
  have b := hm 2 (by decide)
  have c := hm 4 (by decide)
  have d := hm 6 (by decide)
  have hz : moment μ (state μ q (t+w)) 0 = state μ q (t+w) ⬝ᵥ state μ q (t+w) := by
    rw [moment, pow_zero, one_mulVec]
  norm_num [hz] at a b c d
  linarith

theorem moment_eq_sum (v : Fin q → ℝ) (k : ℕ) :
    moment μ v k = ∑ i, ((jacobi_hermitian q).eigenvalues i - μ)^k *
      mass (jacobi_hermitian q).eigenvectorUnitary id v i := by
  let h := jacobi_hermitian q
  have hf : spectralMap h.eigenvectorUnitary ((h.eigenvalues - μ • 1)^k) =
      (centered μ q)^k := by
    rw [map_pow, map_sub, map_smul, map_one, spectralMap_self, centered]
  have ht := compressed_quadratic h.eigenvectorUnitary ((h.eigenvalues - μ • 1)^k) id v
  rw [hf, submatrix_id_id] at ht
  simpa only [moment, Pi.pow_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    using ht


theorem state_eighth {t w : ℕ} (hμ : μ^2 ≤ t) (hw : (3 * (q : ℝ))^8 ≤ 2^w)
    (h : t + w + 7 < q) :
    (∑ i, ((jacobi_hermitian q).eigenvalues i - μ)^8 *
      mass (jacobi_hermitian q).eigenvectorUnitary id (state μ q (t+w)) i) ≤
      253 * (state μ q (t+w) ⬝ᵥ state μ q (t+w)) := by
  rw [← moment_eq_sum]
  exact eighth_moment μ hμ hw h

end ProofAtlas.Nirenberg.Spectral.Coherent


namespace ProofAtlas.Nirenberg.Spectral.Coherent

section Product

variable {D : Type*} [Fintype D] [DecidableEq D] {q : ℕ}

def product (v : D → Fin q → ℝ) (x : D → Fin q) : ℝ := ∏ i, v i (x i)

omit [DecidableEq D] in
theorem product_ne_zero {v : D → Fin q → ℝ} (hv : ∀ i, v i ≠ 0) : product v ≠ 0 := by
  choose k hk using fun i => Function.ne_iff.mp (hv i)
  exact Function.ne_iff.mpr ⟨k, Finset.prod_ne_zero_iff.mpr fun i _ => hk i⟩

theorem dot_product (v : D → Fin q → ℝ) : product v ⬝ᵥ product v = ∏ i, v i ⬝ᵥ v i := by
  simp only [dotProduct, product, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : D => Fin q) fun i k => v i k * v i k).symm

theorem mass_product (U : Matrix.unitaryGroup (Fin q) ℝ) (v : D → Fin q → ℝ) (k : D → Fin q) :
    mass (tensorUnitary D U) id (product v) k = ∏ i, mass U id (v i) (k i) := by
  simp only [mass, submatrix_id_id, vecMul, dotProduct, product, tensorUnitary, tensor,
    of_apply, ← Finset.prod_mul_distrib, Finset.prod_pow]
  congr 1
  exact (Fintype.prod_sum (κ := fun _ : D => Fin q)
    fun i j => v i j * U.val j (k i)).symm

theorem product_coordinate (U : Matrix.unitaryGroup (Fin q) ℝ) (v : D → Fin q → ℝ)
    (f : Fin q → ℝ) (j : D) :
    (∑ k : D → Fin q, f (k j) * mass (tensorUnitary D U) id (product v) k) =
      (∑ l, f l * mass U id (v j) l) *
        ∏ i ∈ Finset.univ.erase j, v i ⬝ᵥ v i := by
  let g : D → Fin q → ℝ := fun i l => (if j = i then f l else 1) * mass U id (v i) l
  have hf (k : D → Fin q) : f (k j) * mass (tensorUnitary D U) id (product v) k =
      ∏ i, g i (k i) := by
    simp only [g, Finset.prod_mul_distrib, mass_product]
    rw [Fintype.prod_ite_eq j (fun i => f (k i))]
  simp_rw [hf]
  rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp [g]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hne := (Finset.mem_erase.mp hi).1.symm
    simpa [g, hne] using mass_total U id Function.injective_id (v i)

theorem product_eighth {μ : D → ℝ} {t : D → ℕ} {w : ℕ} (hμ : ∀ i, (μ i)^2 ≤ t i)
    (hw : (3 * (q : ℝ))^8 ≤ 2^w) (h : ∀ i, t i + w + 7 < q) (j : D) :
    let v := product (fun i => state (μ i) q (t i+w))
    (∑ k : D → Fin q, ((jacobi_hermitian q).eigenvalues (k j) - μ j)^8 *
      mass (tensorUnitary D (jacobi_hermitian q).eigenvectorUnitary) id v k) ≤ 253 * (v ⬝ᵥ v) := by
  dsimp only
  rw [product_coordinate _ _ (fun l => ((jacobi_hermitian q).eigenvalues l - μ j)^8),
      dot_product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (state_eighth _ (hμ j) hw (h j)) ?_
  exact Finset.prod_nonneg fun i _ => (dot_self_pos (state_nonzero (μ i)
    (show t i + w < q by have := h i; omega))).le

end Product


open Data

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

theorem restricted_product {v : Option I → Fin (n^3+9) → ℝ} {r : Option I → ℕ}
    (hv : ∀ j, cutoff (r j) (v j)) (hr : ∑ j, r j ≤ n^3)
    (U : Matrix.unitaryGroup (Box I n) ℝ) :
    ∃ x : Low I n → ℝ, x ⬝ᵥ x = product v ⬝ᵥ product v ∧
      ∀ k, mass U Subtype.val x k = mass U id (product v) k := by
  have hz (i : Box I n) (hi : i ∉ Set.range (Subtype.val : Low I n → Box I n)) :
      product v i = 0 := by
    by_contra hne
    have hd : ∀ j, (i j).val ≤ r j := by
      intro j
      by_contra! hgt
      exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (hv j _ hgt))
    exact hi ⟨⟨i, (Finset.sum_le_sum fun j _ => hd j).trans hr⟩, rfl⟩
  refine ⟨fun i => product v i.val, ?_, ?_⟩
  · unfold dotProduct
    exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => by rw [hz i hi, zero_mul]) (fun _ => rfl)
  · intro k
    unfold mass vecMul dotProduct
    congr 1
    exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => by rw [hz i hi, zero_mul]) (fun _ => rfl)

theorem exists_product_eighth (μ : Option I → ℝ) (t : Option I → ℕ) (w : ℕ)
    (hμ : ∀ i, (μ i)^2 ≤ t i) (hw : (3 * ((n^3+9 : ℕ) : ℝ))^8 ≤ 2^w)
    (hr : ∑ i, (t i+w) ≤ n^3) :
    ∃ x : Low I n → ℝ, x ≠ 0 ∧ ∀ j,
      (∑ k, (node n k j - μ j)^8 * mass (transform I n) Subtype.val x k) ≤
        253 * (x ⬝ᵥ x) := by
  have h (i : Option I) : t i + w + 7 < n^3 + 9 := by
    have h' : t i + w ≤ n^3 := (Finset.single_le_sum (f := fun j => t j + w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hr
    omega
  let v := fun i => state (μ i) (n^3+9) (t i+w)
  obtain ⟨x, hx, hx'⟩ := restricted_product (v := v)
    (fun i => state_cutoff (μ i) (t i+w)) hr (transform I n)
  have hne : product v ≠ 0 := product_ne_zero fun i =>
    state_nonzero (μ i) (show t i + w < n^3 + 9 by have := h i; omega)
  refine ⟨x, ?_, fun j => ?_⟩
  · intro hz
    rw [hz, zero_dotProduct] at hx
    exact hne (dotProduct_self_eq_zero.mp hx.symm)
  · simp_rw [hx, hx']
    exact product_eighth hμ hw h j


theorem exponential_bound (w : ℕ) (hw : 512 ≤ w) :
    (2 : ℝ)^128 * (w : ℝ)^24 ≤ 2^w := by
  induction w, hw using Nat.le_induction with
  | base =>
    rw [show ((512:ℕ):ℝ) = 2^9 by norm_num, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  | succ w hw ih =>
    have hw' : (512:ℝ) ≤ w := by exact_mod_cast hw
    have hstep : ((w : ℝ) + 1)^24 ≤ 2 * (w : ℝ)^24 := by
      calc
        _ ≤ (65/64 * (w : ℝ))^24 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [Nat.cast_add_one, pow_succ _ w]
    calc
      _ ≤ (2:ℝ)^128 * (2 * (w : ℝ)^24) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2^128 * (w : ℝ)^24 * 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by norm_num)

theorem window (hn : 4096 ≤ n) :
    (3 * ((n^3+9 : ℕ) : ℝ))^8 ≤ 2^(n/8) := by
  let w := n/8
  have hw : 512 ≤ w := by dsimp [w]; omega
  have h1 : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hnw : (n:ℝ) ≤ 16 * w := by
    exact_mod_cast (show n ≤ 16 * w by dsimp [w]; omega)
  have hq : 3 * ((n^3+9 : ℕ) : ℝ) ≤ (2:ℝ)^16 * (w : ℝ)^3 := by
    push_cast
    have h3 := pow_le_pow_left₀ (by positivity) hnw 3
    have hw3 := one_le_pow₀ h1 (n := 3)
    linarith
  calc
    _ ≤ ((2:ℝ)^16 * (w : ℝ)^3)^8 := pow_le_pow_left₀ (by positivity) hq _
    _ = (2:ℝ)^128 * (w : ℝ)^24 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ _ := exponential_bound w hw

omit [DecidableEq I] in
theorem cutoff_budget {μ : Option I → ℝ} (hn : 4096 ≤ n)
    (hcard : Fintype.card I ≤ (n+1)^2)
    (hμ : ∑ i, (μ i)^2 ≤ (n:ℝ)^3/2) :
    ∑ i, (⌈(μ i)^2⌉₊ + n/8) ≤ n^3 := by
  have hdim : (Fintype.card (Option I) : ℝ) ≤ 2 * (n:ℝ)^2 := by
    rw [Fintype.card_option]
    have hdim' : Fintype.card I + 1 ≤ 2 * n^2 := by nlinarith
    exact_mod_cast hdim'
  have hn' : (4096:ℝ) ≤ n := by exact_mod_cast hn
  have hn8 : ((n/8 : ℕ) : ℝ) ≤ (n:ℝ)/8 := by
    exact_mod_cast (Nat.cast_div_le (m := n) (n := 8) (α := ℝ))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum, Nat.cast_pow]
  calc
    _ ≤ ∑ i, ((μ i)^2 + (n:ℝ)/4) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Nat.cast_add]
      linarith [Nat.ceil_lt_add_one (sq_nonneg (μ i))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc
        _ ≤ (n:ℝ)^3/2 + 2 * (n:ℝ)^2 * ((n:ℝ)/4) :=
          add_le_add hμ (mul_le_mul_of_nonneg_right hdim (by positivity))
        _ = _ := by ring

/-- A single vector of total degree at most `n³` controls every translated coordinate,
even when their number grows quadratically in `n`. -/
theorem translated_coordinates (μ : Option I → ℝ) (hn : 4096 ≤ n)
    (hcard : Fintype.card I ≤ (n+1)^2) (hμ : ∑ i, (μ i)^2 ≤ (n:ℝ)^3/2) :
    ∃ x : Low I n → ℝ, x ≠ 0 ∧ ∀ j,
      (∑ k, (node n k j - μ j)^8 * mass (transform I n) Subtype.val x k) ≤
        253 * (x ⬝ᵥ x) :=
  exists_product_eighth μ (fun i => ⌈(μ i)^2⌉₊) (n/8) (fun _ => Nat.le_ceil _)
    (window hn) (cutoff_budget hn hcard hμ)

end ProofAtlas.Nirenberg.Spectral.Coherent


namespace ProofAtlas.Nirenberg.Spectral.Coherent

section Weighted

variable {D K : Type*} [Fintype D] [Fintype K]

theorem weighted_square {w : D → ℝ} (hw : ∀ i, 0 ≤ w i) (z : D → ℝ) :
    (∑ i, w i * z i)^2 ≤ (∑ i, w i) * (∑ i, w i * z i^2) :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))

theorem weighted_fourth {w : D → ℝ} (hw : ∀ i, 0 ≤ w i) (z : D → ℝ) :
    (∑ i, w i * z i)^4 ≤ (∑ i, w i)^3 * (∑ i, w i * z i^4) := by
  have hw' := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw i)
  calc
    _ = ((∑ i, w i * z i)^2)^2 := by ring
    _ ≤ ((∑ i, w i) * (∑ i, w i * z i^2))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (weighted_square hw z) _
    _ = (∑ i, w i)^2 * (∑ i, w i * z i^2)^2 := mul_pow ..
    _ ≤ (∑ i, w i)^2 * ((∑ i, w i) * ∑ i, w i * (z i^2)^2) :=
      mul_le_mul_of_nonneg_left (weighted_square hw (fun i => z i^2)) (sq_nonneg _)
    _ = _ := by simp_rw [← pow_mul]; ring

theorem aggregate_fourth {m : K → ℝ} {z : K → D → ℝ} (hm : ∀ k, 0 ≤ m k)
    (hz : ∀ i, ∑ k, z k i^4 * m k ≤ 253 * ∑ k, m k)
    (w : D → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ k, (∑ i, w i * z k i)^4 * m k ≤ 253 * (∑ i, w i)^4 * ∑ k, m k := by
  have hw' := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw i)
  calc
    _ ≤ ∑ k, (∑ i, w i)^3 * ∑ i, w i * (z k i^4 * m k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (weighted_fourth hw (z k)) (hm k)
    _ = (∑ i, w i)^3 * ∑ i, w i * ∑ k, z k i^4 * m k := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ (∑ i, w i)^3 * ∑ i, w i * (253 * ∑ k, m k) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hz i) (hw i)) (by positivity)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem weighted_mixed {m f g : K → ℝ} {F G : ℝ}
    (hm : ∀ k, 0 ≤ m k) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∑ k, f k^4 * m k ≤ 253 * F^4 * ∑ k, m k)
    (hg : ∑ k, g k^4 * m k ≤ 253 * G^4 * ∑ k, m k) :
    ∑ k, f k^3 * g k * m k ≤ 253 * F^3 * G * ∑ k, m k := by
  have hm' := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hm i)
  have hgg : 0 ≤ ∑ k, g k^4 * m k := Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (hm k)
  have hfg : 0 ≤ ∑ k, f k^2 * g k^2 * m k := Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (hm k)
  have hfg' : ∑ k, f k^2 * g k^2 * m k ≤ 253 * F^2 * G^2 * ∑ k, m k := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (∑ k, f k^4 * m k) * (∑ k, g k^4 * m k) :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
          (fun i _ => mul_nonneg (by positivity) (hm i))
          (fun i _ => mul_nonneg (by positivity) (hm i)) (fun _ _ => le_of_eq (by ring))
      _ ≤ (253 * F^4 * ∑ k, m k) * (253 * G^4 * ∑ k, m k) :=
        mul_le_mul hf hg hgg (by positivity)
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (∑ k, f k^4 * m k) * (∑ k, f k^2 * g k^2 * m k) :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun i _ => mul_nonneg (by positivity) (hm i))
        (fun i _ => mul_nonneg (by positivity) (hm i)) (fun _ _ => le_of_eq (by ring))
    _ ≤ (253 * F^4 * ∑ k, m k) * (253 * F^2 * G^2 * ∑ k, m k) :=
      mul_le_mul hf hfg' hfg (by positivity)
    _ = _ := by ring


theorem aggregate_affine {m : K → ℝ} {z : K → D → ℝ} (hm : ∀ k, 0 ≤ m k)
    (hz : ∀ i, ∑ k, z k i^4 * m k ≤ 253 * ∑ k, m k)
    (w : D → ℝ) (hw : ∀ i, 0 ≤ w i) {c : ℝ} (hc : 0 ≤ c) :
    ∑ k, (c + ∑ i, w i * z k i)^4 * m k ≤ 253 * (c + ∑ i, w i)^4 * ∑ k, m k := by
  let z' (k : K) : Option D → ℝ := fun i => Option.elim i 1 (z k)
  let w' : Option D → ℝ := fun i => Option.elim i c w
  have hw' : ∀ i, 0 ≤ w' i := by
    rintro (_ | i)
    · exact hc
    · exact hw i
  have hz' : ∀ i, ∑ k, z' k i^4 * m k ≤ 253 * ∑ k, m k := by
    rintro (_ | i)
    · simp only [z', Option.elim_none, one_pow, one_mul]
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hm i)]
    · exact hz i
  simpa only [Fintype.sum_option, z', w', Option.elim_none, Option.elim_some, mul_one]
    using aggregate_fourth hm hz' w' hw'

end Weighted

/-- An index for each of the `2ℓ + 1` harmonics of each degree through `n`. -/
abbrev Mode (n : ℕ) := Σ l : Fin (n+1), Fin (2*l.val+1)

theorem card_mode (n : ℕ) : Fintype.card (Mode n) = (n+1)^2 := by
  simp only [Mode, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2*i+1)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

def harmonic (n : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range n, ((j:ℝ)+1)⁻¹

def strongWeight (n : ℕ) (_ : Option (Mode n)) : ℝ := 1 / (n:ℝ)^2

def weakWeight (n : ℕ) : Option (Mode n) → ℝ
  | none => 1 / (n:ℝ)^2
  | some i => (1 + (i.1.val:ℝ) * (i.1.val + 1))⁻¹ / (n:ℝ)^2

theorem sum_strongWeight {n : ℕ} (hn : 1 ≤ n) :
    ∑ i, strongWeight n i ≤ 5 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [strongWeight, Finset.sum_const, Finset.card_univ, Fintype.card_option, card_mode,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  rw [← mul_div_assoc, mul_one]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n^2)).mpr
  nlinarith

theorem weakWeight_numerator (n : ℕ) :
    1 + (∑ j ∈ Finset.range (n+1),
      (2*(j:ℝ)+1) * (1 + (j:ℝ)*(j+1))⁻¹) ≤ 2 * harmonic n := by
  induction n with
  | zero => norm_num [harmonic]
  | succ n ih =>
    have h : (2*((n:ℝ)+1)+1) * (1 + ((n:ℝ)+1)*(n+1+1))⁻¹ ≤
        2 * ((n:ℝ)+1)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Finset.sum_range_succ, Nat.cast_add_one]
    unfold harmonic at *
    conv_rhs => rw [Finset.sum_range_succ _ n]
    linarith

theorem sum_weakWeight (n : ℕ) :
    ∑ i, weakWeight n i ≤ 2 * harmonic n / (n:ℝ)^2 := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [weakWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← mul_div_assoc,
    ← Finset.sum_div, ← add_div]
  rw [Fin.sum_univ_eq_sum_range (fun j => (2*(j:ℝ)+1) * (1 + (j:ℝ)*(j+1))⁻¹)]
  exact div_le_div_of_nonneg_right (weakWeight_numerator n) (sq_nonneg _)


open Data

variable {n : ℕ}

def energy (w : Option (Mode n) → ℝ) (μ : Option (Mode n) → ℝ)
    (k : Box (Mode n) n) : ℝ :=
  ∑ i, w i * (node n k i - μ i)^2

/-- The two Sobolev scales in Proposition 4.3. The powers on the left are
applied to the squared lengths. Constants `a`, `b` allow deterministic offsets
for a translated profile and its projection error respectively. -/
theorem translated_mixed (μ : Option (Mode n) → ℝ) (hn : 4096 ≤ n)
    (hμ : ∑ i, (μ i)^2 ≤ (n:ℝ)^3/2) :
    ∃ x : Low (Mode n) n → ℝ, x ≠ 0 ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (∑ k, (a + energy (strongWeight n) μ k)^3 * (b + energy (weakWeight n) μ k) *
        mass (transform (Mode n) n) Subtype.val x k) ≤
          253 * (a+5)^3 * (b + 2 * harmonic n / (n:ℝ)^2) * (x ⬝ᵥ x) := by
  obtain ⟨x, hx, hx'⟩ := translated_coordinates μ hn (card_mode n).le hμ
  refine ⟨x, hx, fun a b ha hb => ?_⟩
  let m := mass (transform (Mode n) n) (Subtype.val : Low (Mode n) n → Box (Mode n) n) x
  let z := fun k i => (node n k i - μ i)^2
  have hm : ∀ k, 0 ≤ m k := fun k => mass_nonneg ..
  have htot : ∑ k, m k = x ⬝ᵥ x :=
    mass_total _ _ Subtype.val_injective _
  have hz (i : Option (Mode n)) : ∑ k, z k i^4 * m k ≤ 253 * ∑ k, m k := by
    rw [htot]
    simp only [z, ← pow_mul]
    exact hx' i
  have hs : ∀ i, 0 ≤ strongWeight n i := by intro i; unfold strongWeight; positivity
  have hw : ∀ i, 0 ≤ weakWeight n i := by
    rintro (_ | i) <;> unfold weakWeight <;> positivity
  have hs' : 0 ≤ a + ∑ i, strongWeight n i :=
    add_nonneg ha (Finset.sum_nonneg fun i _ => hs i)
  have hw' : 0 ≤ b + ∑ i, weakWeight n i :=
    add_nonneg hb (Finset.sum_nonneg fun i _ => hw i)
  have ht := weighted_mixed hm hs' hw' (aggregate_affine hm hz _ hs ha)
    (aggregate_affine hm hz _ hw hb)
  rw [htot] at ht
  refine ht.trans ?_
  have hx0 := (dot_self_pos hx).le
  have hsn := sum_strongWeight (show 1 ≤ n by omega)
  have hwn := sum_weakWeight n
  gcongr


end ProofAtlas.Nirenberg.Spectral.Coherent
