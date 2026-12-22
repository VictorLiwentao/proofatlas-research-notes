module

public import ProofAtlas.Nirenberg.FirstPolynomial
public import ProofAtlas.Nirenberg.FirstUnivariate

/-!
# Exact Gaussian quadrature for the six first-level states

The score is expanded once, with a common denominator. Multiplication
of the one-dimensional moments gives an integer numerator on each
diagonal entry and zero on the other entries.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.First

private abbrev Row := Fin 5 → Fin 10
private abbrev Monomials (A : Type) := Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → A

private def numerator {A : Type} [AddCommGroup A] (m : Monomials A) : A :=
    (-48759165 : ℤ) • m 4 0 0 0 0 +
    (-195036660 : ℤ) • m 3 1 0 0 0 +
    (-21670740 : ℤ) • m 3 0 1 0 0 +
    (-21670740 : ℤ) • m 3 0 0 1 0 +
    (-21670740 : ℤ) • m 3 0 0 0 1 +
    (-292554990 : ℤ) • m 2 2 0 0 0 +
    (65012220 : ℤ) • m 2 1 1 0 0 +
    (65012220 : ℤ) • m 2 1 0 1 0 +
    (65012220 : ℤ) • m 2 1 0 0 1 +
    (5882058 : ℤ) • m 2 0 2 0 0 +
    (11764116 : ℤ) • m 2 0 1 1 0 +
    (11764116 : ℤ) • m 2 0 1 0 1 +
    (5882058 : ℤ) • m 2 0 0 2 0 +
    (11764116 : ℤ) • m 2 0 0 1 1 +
    (5882058 : ℤ) • m 2 0 0 0 2 +
    (-195036660 : ℤ) • m 1 3 0 0 0 +
    (195036660 : ℤ) • m 1 2 1 0 0 +
    (195036660 : ℤ) • m 1 2 0 1 0 +
    (195036660 : ℤ) • m 1 2 0 0 1 +
    (40658436 : ℤ) • m 1 1 2 0 0 +
    (81316872 : ℤ) • m 1 1 1 1 0 +
    (81316872 : ℤ) • m 1 1 1 0 1 +
    (40658436 : ℤ) • m 1 1 0 2 0 +
    (81316872 : ℤ) • m 1 1 0 1 1 +
    (40658436 : ℤ) • m 1 1 0 0 2 +
    (1562652 : ℤ) • m 1 0 3 0 0 +
    (4687956 : ℤ) • m 1 0 2 1 0 +
    (4687956 : ℤ) • m 1 0 2 0 1 +
    (4687956 : ℤ) • m 1 0 1 2 0 +
    (9375912 : ℤ) • m 1 0 1 1 1 +
    (4687956 : ℤ) • m 1 0 1 0 2 +
    (1562652 : ℤ) • m 1 0 0 3 0 +
    (4687956 : ℤ) • m 1 0 0 2 1 +
    (4687956 : ℤ) • m 1 0 0 1 2 +
    (1562652 : ℤ) • m 1 0 0 0 3 +
    (48759165 : ℤ) • m 1 0 0 0 0 +
    (-48759165 : ℤ) • m 0 4 0 0 0 +
    (108353700 : ℤ) • m 0 3 1 0 0 +
    (108353700 : ℤ) • m 0 3 0 1 0 +
    (108353700 : ℤ) • m 0 3 0 0 1 +
    (-51906582 : ℤ) • m 0 2 2 0 0 +
    (-103813164 : ℤ) • m 0 2 1 1 0 +
    (-103813164 : ℤ) • m 0 2 1 0 1 +
    (-51906582 : ℤ) • m 0 2 0 2 0 +
    (-103813164 : ℤ) • m 0 2 0 1 1 +
    (-51906582 : ℤ) • m 0 2 0 0 2 +
    (-19227852 : ℤ) • m 0 1 3 0 0 +
    (-57683556 : ℤ) • m 0 1 2 1 0 +
    (-57683556 : ℤ) • m 0 1 2 0 1 +
    (-57683556 : ℤ) • m 0 1 1 2 0 +
    (-115367112 : ℤ) • m 0 1 1 1 1 +
    (-57683556 : ℤ) • m 0 1 1 0 2 +
    (-19227852 : ℤ) • m 0 1 0 3 0 +
    (-57683556 : ℤ) • m 0 1 0 2 1 +
    (-57683556 : ℤ) • m 0 1 0 1 2 +
    (-19227852 : ℤ) • m 0 1 0 0 3 +
    (-514709 : ℤ) • m 0 0 4 0 0 +
    (-2058836 : ℤ) • m 0 0 3 1 0 +
    (-2058836 : ℤ) • m 0 0 3 0 1 +
    (-3088254 : ℤ) • m 0 0 2 2 0 +
    (-6176508 : ℤ) • m 0 0 2 1 1 +
    (-3088254 : ℤ) • m 0 0 2 0 2 +
    (-2058836 : ℤ) • m 0 0 1 3 0 +
    (-6176508 : ℤ) • m 0 0 1 2 1 +
    (-6176508 : ℤ) • m 0 0 1 1 2 +
    (-2058836 : ℤ) • m 0 0 1 0 3 +
    (-514709 : ℤ) • m 0 0 0 4 0 +
    (-2058836 : ℤ) • m 0 0 0 3 1 +
    (-3088254 : ℤ) • m 0 0 0 2 2 +
    (-2058836 : ℤ) • m 0 0 0 1 3 +
    (-514709 : ℤ) • m 0 0 0 0 4

private def monomial (a b c d e : Fin 5) (z : Fin 5 → ℝ) : ℝ :=
  z 0^(2*a.val) * z 1^(2*b.val) * z 2^(2*c.val) * z 3^(2*d.val) * z 4^(2*e.val)

set_option maxHeartbeats 3000000 in
private theorem polynomial : (48759165 : ℝ) • firstScore = numerator monomial := by
  funext z
  simp only [numerator, firstScore, penalty, Pi.smul_apply, Pi.add_apply,
    zsmul_eq_mul, smul_eq_mul]
  norm_num [monomial]
  ring

private theorem numerator_map {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (m : Monomials A) :
    f (numerator m) = numerator (fun a b c d e => f (m a b c d e)) := by
  simp only [numerator, map_add, map_zsmul]

private def mz : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n+2 => ((n:ℤ)+1) * mz n

private theorem mz_cast (n : ℕ) : (mz n : ℝ) = moment n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [moment,mz]
  | one => simp [moment,mz]
  | more n h _ => simp [moment,mz,h]

private theorem mz_odd (n : ℕ) : mz (2*n+1) = 0 := by
  induction n with
  | zero => rfl
  | succ n h => rw [show 2*(n+1)+1 = 2*n+1+2 by omega,mz,h,mul_zero]

private def im (i j : Row) (a b c d e : Fin 5) : ℤ :=
  ∏ k : Fin 5, mz (2 * (![a,b,c,d,e] k).val + (i k).val + (j k).val)

private def z := (jacobi_hermitian 10).eigenvalues
private def U := (jacobi_hermitian 10).eigenvectorUnitary.val

private def gauss (i j : Row) : ((Fin 5 → ℝ) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ k : Row, f (fun d => z (k d)) * ∏ d, U (i d) (k d) * U (j d) (k d)
  map_add' f g := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,
    Finset.mul_sum]

private theorem low_bound {i : Row} (hi : ∑ k, (i k).val ≤ 1) (d : Fin 5) :
    (i d).val ≤ 1 :=
  (Finset.single_le_sum (f := fun k => (i k).val) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ d)).trans hi

private theorem gauss_im (i j : Row) (hi : ∑ k, (i k).val ≤ 1) (hj : ∑ k, (j k).val ≤ 1)
    (a b c d e : Fin 5) :
    gauss i j (monomial a b c d e) = (im i j a b c d e : ℝ) := by
  let v : Fin 5 → Fin 5 := ![a,b,c,d,e]
  have h (k : Row) : monomial a b c d e (fun t => z (k t)) =
      ∏ t : Fin 5, z (k t)^(2*(v t).val) := by
    simp [monomial, v, Fin.prod_univ_succ, mul_assoc]
  let m (t : Fin 5) (k : Fin 10) :=
    z k ^ (2*(v t).val) * (U (i t) k * U (j t) k)
  have hh (t : Fin 5) : (∑ k, m t k) =
      moment (2*(v t).val+(i t).val+(j t).val) :=
    univariate _ _ (low_bound hi t) (low_bound hj t) _ (by omega)
  change (∑ k : Row, monomial a b c d e (fun t => z (k t)) *
    ∏ t, U (i t) (k t) * U (j t) (k t)) = _
  simp_rw [h, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin 5 => Fin 10) m]
  simp only [hh,im,Int.cast_prod,mz_cast]
  rfl

private theorem im_zero {i j : Row} (hi : ∑ k, (i k).val ≤ 1)
    (hj : ∑ k, (j k).val ≤ 1) (hne : i ≠ j) : im i j = 0 := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
  have hti := low_bound hi t
  have htj := low_bound hj t
  have ht' : (i t).val + (j t).val = 1 := by omega
  funext a b c d e
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  rw [add_assoc,ht',mz_odd]

private def diag (i : Row) : ℤ :=
  -(if i 0 = 1 then 280717266 else if i 1 = 1 then 209029776
    else if i 2 = 1 ∨ i 3 = 1 ∨ i 4 = 1 then 60413776 else 51543048)

private theorem rows (i : Row) (hi : ∑ k, (i k).val ≤ 1) :
    i = ![0,0,0,0,0] ∨ i = ![1,0,0,0,0] ∨ i = ![0,1,0,0,0] ∨
    i = ![0,0,1,0,0] ∨ i = ![0,0,0,1,0] ∨ i = ![0,0,0,0,1] := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hi
  simp [funext_iff, Fin.forall_fin_succ] at hi ⊢
  omega

private theorem computation (i : Row) (hi : ∑ k, (i k).val ≤ 1) :
    numerator (im i i) = 315 * diag i := by
  rcases rows i hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem gauss_int (i j : Row) (hi : ∑ k, (i k).val ≤ 1) (hj : ∑ k, (j k).val ≤ 1) :
    48759165 * gauss i j firstScore = (numerator (A := ℤ) (im i j) : ℝ) := by
  rw [← smul_eq_mul, ← map_smul, polynomial]
  change (gauss i j).toAddMonoidHom (numerator monomial) =
    (Int.castRingHom ℝ).toAddMonoidHom (numerator (im i j))
  rw [numerator_map,numerator_map]
  exact congrArg numerator (funext fun a => funext fun b => funext fun c => funext fun d =>
    funext fun e => gauss_im i j hi hj a b c d e)

/-- Exact values of all entries of the shifted matrix in degree at most one. -/
theorem gaussian (i j : Fin 5 → Fin 10) (hi : ∑ k, (i k).val ≤ 1) (hj : ∑ k, (j k).val ≤ 1) :
    (∑ k : Fin 5 → Fin 10, firstScore (fun d => (jacobi_hermitian 10).eigenvalues (k d)) *
      (∏ d, (jacobi_hermitian 10).eigenvectorUnitary.val (i d) (k d) *
        (jacobi_hermitian 10).eigenvectorUnitary.val (j d) (k d))) =
      if i = j then diagonalEntry i else 0 := by
  change gauss i j firstScore = _
  apply mul_left_cancel₀ (by norm_num : (48759165 : ℝ) ≠ 0)
  rw [gauss_int i j hi hj]
  by_cases h : i = j
  · subst j
    rw [computation i hi, ite_eq_left rfl, diag, diagonalEntry]
    push_cast
    split_ifs <;> norm_num
  · rw [ite_eq_right h,im_zero hi hj h]
    simp only [numerator, Pi.zero_apply, smul_zero, add_zero,Int.cast_zero,mul_zero]

end ProofAtlas.Nirenberg.Spectral.First
