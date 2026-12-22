module

public import ProofAtlas.Nirenberg.MetricSelection
public import ProofAtlas.Nirenberg.FirstJacobi
public import ProofAtlas.Nirenberg.KazdanWarner

/-!
# The universal first-level obstruction to a positive finite score

Condition on all harmonic coordinates in the quadrature. For the scalar
coordinate the Rayleigh weight is the square of a linear Hermite combination.
The residual of the constant mode is a monic even quartic, independently
of the other coordinates and the target.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Spectral.Data
open Matrix

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
   [DecidableEq I] [DecidableEq J] (d : Data I J L)

def splitNode (I : Type*) : ((I → Fin 10) × Fin 10) ≃ Box I 1 where
  toFun k := fun
    | none => k.2
    | some j => k.1 j
  invFun k := (fun j => k (some j), k none)
  left_inv _ := rfl
  right_inv _ := by funext j; cases j <;> rfl

theorem mass_linear (x : Low I 1 → ℝ) (k : I → Fin 10) :
    ∃ c b : ℝ, ∀ a : Fin 10, mass (transform I 1) Subtype.val x (splitNode I (k,a)) =
      (c * (jacobi_hermitian 10).eigenvectorUnitary.val 0 a +
       b * (jacobi_hermitian 10).eigenvectorUnitary.val 1 a)^2 := by
  let U := (jacobi_hermitian 10).eigenvectorUnitary.val
  let weight (j : Low I 1) := x j * ∏ i, U (j.val (some i)) (k i)
  let coeff (t : Fin 10) := ∑ j : Low I 1, if j.val none = t then weight j else 0
  refine ⟨coeff 0,coeff 1, fun a => ?_⟩
  unfold mass
  congr 1
  change (x ᵥ* (transform I 1).val.submatrix Subtype.val id) (splitNode I (k,a)) =
    coeff 0 * U 0 a + coeff 1 * U 1 a
  unfold coeff
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hl : (j.val none).val ≤ 1 := by
    refine le_trans ?_ j.property
    exact Finset.single_le_sum (f := fun i => (j.val i).val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ none)
  have he : j.val none = 0 ∨ j.val none = 1 := by
    rcases Nat.eq_zero_or_pos (j.val none).val with h|h
    · exact .inl (Fin.ext h)
    · exact .inr (Fin.ext (le_antisymm hl h))
  change x j * (∏ i, U (j.val i) (splitNode I (k,a) i)) = _
  rw [Fintype.prod_option]
  change x j * (U (j.val none) a * ∏ i, U (j.val (some i)) (k i)) = _
  rcases he with he|he <;> simp [he, weight] <;> ring

private theorem quartic (p : J) (w : J → J → ℝ) (hw : w p p = 1) (v : J → ℝ) (y : ℝ) :
    ∃ t u : ℝ, ∀ a : ℝ, (∑ i, ∑ j, w i j *
      (((if i = p then a^2 else 0) + v i) * ((if j = p then a^2 else 0) + v j))) - y =
      a^4 + t*a^2 + u := by
  let e (i : J) : ℝ := if i = p then 1 else 0
  refine ⟨∑ i, ∑ j, w i j * (e i * v j + v i * e j), (∑ i, ∑ j, w i j * (v i * v j)) - y, ?_⟩
  intro a
  have h (i j : J) : w i j *
      (((if i = p then a^2 else 0) + v i) * ((if j = p then a^2 else 0) + v j)) =
      (if i = p then if j = p then w i j * a^4 else 0 else 0) +
      (w i j * (e i * v j + v i * e j)) * a^2 + w i j * (v i * v j) := by
    by_cases hi : i = p <;> by_cases hj : j = p <;> simp [e,hi,hj] <;> ring
  simp_rw [h,Finset.sum_add_distrib,← Finset.sum_mul]
  have hc : (∑ i, ∑ j, if i = p then if j = p then w i j * a^4 else 0 else 0) = a^4 := by
    rw [Finset.sum_eq_single p]
    · simp [hw]
    · intro i _ hi
      simp [hi]
    · simp
  rw [hc]
  ring

omit [DecidableEq I] [Fintype L] in
theorem first_quartic (j : L) (hz : d.eig₄ j = 0) (hv : d.eig₂ d.zeroMode = 0)
    (hc : d.triple₄ j d.zeroMode d.zeroMode = 1) (k : I → Fin 10) :
    ∃ t u : ℝ, ∀ a : Fin 10,
      d.R 1 (node 1 (splitNode I (k,a))) j - d.target j =
      let z := (jacobi_hermitian 10).eigenvalues a
      z^4 + t*z^2 + u := by
  let w (p q : J) := (1 + d.eig₄ j / 2 - d.eig₂ p - d.eig₂ q) * d.triple₄ j p q
  let X := node 1 (splitNode I (k,0))
  let v (p : J) := ∑ r, ∑ s, (d.triple₂ p r s) • (d.c 1 X r * d.c 1 X s)
  obtain ⟨t,u,h⟩ := quartic d.zeroMode w (by simp [w,hz,hv,hc]) v (d.target j)
  refine ⟨t,u,fun a => ?_⟩
  have hV (p : J) : d.V 1 (node 1 (splitNode I (k,a))) p =
      (if p = d.zeroMode then ((jacobi_hermitian 10).eigenvalues a)^2 else 0) + v p := by
    simp only [V, Data.a, Nat.cast_one, inv_one, one_smul]
    rfl
  simp only [R,hV,smul_eq_mul]
  exact h _

omit [DecidableEq I] in
theorem first_node_bound (j : L) (hz : d.eig₄ j = 0) (hv : d.eig₂ d.zeroMode = 0)
    (hc : d.triple₄ j d.zeroMode d.zeroMode = 1) (he : ∀ i, 0 ≤ d.eig₄ i)
    (k : I → Fin 10) :
    ∃ t u : ℝ, ∀ a : Fin 10, d.score 1 (node 1 (splitNode I (k,a))) ≤
      let z := (jacobi_hermitian 10).eigenvalues a
      z^2 - (z^4 + t*z^2 + u)^2 := by
  obtain ⟨t,u,h⟩ := d.first_quartic j hz hv hc k
  refine ⟨t,u,fun a => ?_⟩
  simp only [score, Data.a, Nat.cast_one, inv_one, one_smul, one_mul]
  apply sub_le_sub_left
  let r i := (d.R 1 (node 1 (splitNode I (k,a))) i - d.target i)^2 / (1 + d.eig₄ i)
  have h₀ (i) : 0 ≤ r i := div_nonneg (sq_nonneg _) (add_nonneg zero_le_one (he i))
  have hs := Finset.single_le_sum (f := r) (fun i _ => h₀ i) (Finset.mem_univ j)
  apply le_trans _ hs
  unfold r
  rw [hz, h]
  simp


theorem first_nonpos (j : L) (hz : d.eig₄ j = 0) (hv : d.eig₂ d.zeroMode = 0)
    (hc : d.triple₄ j d.zeroMode d.zeroMode = 1) (he : ∀ i, 0 ≤ d.eig₄ i) :
    d.rho 1 ≤ 0 := by
  obtain ⟨x,hx,hr⟩ := (d.rho_rayleigh 1).1
  rw [hr, div_le_iff₀ (dot_self_pos hx), zero_mul,
    ← Equiv.sum_comp (splitNode I), Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun k _ => ?_
  obtain ⟨c,b,hm⟩ := mass_linear x k
  obtain ⟨t,u,hs⟩ := d.first_node_bound j hz hv hc he k
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (first_jacobi c b t u)
  have h := mul_le_mul_of_nonneg_right (hs a)
    (mass_nonneg (transform I 1) Subtype.val x (splitNode I (k,a)))
  rw [hm] at h ⊢
  exact h

end ProofAtlas.Nirenberg.Spectral.Data

namespace ProofAtlas.Nirenberg.Spectral.Series
open Harmonic Surface Filter Topology

theorem gaunt_constant : gaunt ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ = 1 := by
  simp [gaunt, coefficient, pairing, average_one]

/-- In fact the positive part in the first test vanishes for every target. -/
theorem score_one_zero (K : Sphere → ℝ) : spectralScore K 1 = 0 := by
  refine max_eq_left ((table gaunt (coefficient K) 1).first_nonpos ⟨0,0⟩ ?_ ?_
    gaunt_constant (fun i => eigen_nonneg (incl i)))
  · simp [table,incl,eigen]
  · simp [table,incl,eigen]

/-- The two targets in §7 have identical s₁ and different limits. -/
theorem first_example :
    spectralScore (fun _ => 1) 1 = 0 ∧ spectralScore (fun s => 1 + z s / 2) 1 = 0 ∧
    Tendsto (spectralScore (fun _ => 1)) atTop (𝓝 1) ∧
    Tendsto (spectralScore (fun s => 1 + z s / 2)) atTop (𝓝 0) := by
  refine ⟨score_one_zero _,score_one_zero _,?_,?_⟩
  · simpa only [beta_const, Real.sqrt_one] using score_tendsto (smooth_const 1)
  · have h : (fun s => 1 + z s / 2) = fun s => 1 + (1/2)*z s := by
      funext s
      ring
    rw [h]
    exact Height.affine_height_score 1 (1/2) (by norm_num)

end ProofAtlas.Nirenberg.Spectral.Series
