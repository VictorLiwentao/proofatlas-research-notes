module

public import ProofAtlas.Nirenberg.Spectral

/-!
# An explicit scalar test vector at level 64

Translate the scalar coordinate by 64, then multiply the state by
1 − (z−64)²/8. The extra factor reduces the cost of the scalar part
of the residual. The following estimates concern the exact spectral
weights of the finite Jacobi matrix, including the truncation error.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Spectral.Round
open Matrix Coherent

variable {q r : ℕ}

private theorem state_moment_first (μ : ℝ) (hr : r < q) :
    moment μ (state μ q r) 1 =
      -(μ * (((centered μ q)^0 *ᵥ state μ q r) ⟨r,hr⟩) * coeff μ r) := by
  let v := state μ q r
  have h : moment μ v 1 = 2 * (v ⬝ᵥ (down q *ᵥ v - (μ/2) • v)) := by
    rw [moment,pow_one,centered_apply,dotProduct_sub,dotProduct_add,
      dotProduct_transpose_mulVec,dotProduct_sub,dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  rw [h,show v = state μ q r from rfl,state_error μ hr,dotProduct_single,pow_zero,one_mulVec]
  ring

private theorem truncation (μ : ℝ) {t w : ℕ} (hμ : μ^2 ≤ t)
    (hw : 10^7 * |μ| * (3 * (q:ℝ))^11 ≤ 2^w) (h : t+w+11 < q)
    (k : ℕ) (hk : k ≤ 11) :
    let M := moment μ (state μ q (t+w))
    |M (k+1) - (k:ℝ) * M (k-1)| ≤ M 0 / 10^7 := by
  let v := state μ q (t+w)
  let a := Real.sqrt (v ⬝ᵥ v)
  have hp : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have htq : (t:ℝ) ≤ q := by exact_mod_cast (show t ≤ q by omega)
  have hμ' : |μ| ≤ q := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have htail : 2^w * |coeff μ (t+w)| ≤ a := by
    apply (coeff_tail μ hμ w).trans
    have ht : t < q := by omega
    simpa [v,state] using (show |v ⟨t,ht⟩| ≤ a from abs_entry_le ..)
  have hw' : 10^7 * |μ| * (3 * (q:ℝ))^k ≤ 2^w :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hk) (by positivity)).trans hw
  intro M
  have herr : M (k+1) - (k:ℝ) * M (k-1) =
      -(μ * (((centered μ q)^k *ᵥ v) ⟨t+w,by omega⟩) * coeff μ (t+w)) := by
    cases k with
    | zero =>
      rw [Nat.cast_zero,zero_mul,sub_zero]
      exact state_moment_first _ (by omega)
    | succ k =>
      unfold M
      rw [Nat.succ_sub_one,state_moment μ k (by omega)]
      ring
  have h₀ : M 0 = a*a := by
    rw [show a*a = v ⬝ᵥ v from Real.mul_self_sqrt (dot_self_pos
      (state_nonzero μ (by omega : t+w < q))).le]
    simp [M,moment,v]
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  rw [herr,abs_neg,abs_mul,abs_mul,h₀,le_div_iff₀ (by norm_num)]
  calc
    _ ≤ |μ| * ((3*q)^k * a) * |coeff μ (t+w)| * 10^7 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (power_bound μ v hμ' k _) (abs_nonneg _)) (abs_nonneg _))
        (by positivity)
    _ = (10^7 * |μ| * (3*q)^k) * |coeff μ (t+w)| * a := by ring
    _ ≤ 2^w * |coeff μ (t+w)| * a := by gcongr
    _ ≤ a*a := mul_le_mul_of_nonneg_right htail ha

private def squeeze (v : Fin q → ℝ) :=
  v - (1/8:ℝ) • ((centered 64 q)^2 *ᵥ v)

private theorem squeeze_cutoff {v : Fin q → ℝ} (h : cutoff r v) :
    cutoff (r+2) (squeeze v) := by
  intro i hi
  rw [squeeze,Pi.sub_apply,Pi.smul_apply,h i (by omega),power_cutoff 64 h 2 i hi]
  simp

private def squeezed (M : ℕ → ℝ) (k : ℕ) := M k - M (k+2)/4 + M (k+4)/64

private theorem squeeze_moment (v : Fin q → ℝ) (k : ℕ) :
    moment 64 (squeeze v) k = squeezed (moment 64 v) k := by
  let A := centered 64 q
  have hd (m : ℕ) : (A^2 *ᵥ v) ⬝ᵥ (A^m *ᵥ v) = v ⬝ᵥ (A^(m+2) *ᵥ v) := by
    rw [dotProduct_comm,((centered_symm 64).pow 2).dotProduct_mulVec_comm,mulVec_mulVec,
      ← pow_add,add_comm 2 m]
  change (v - (1/8:ℝ) • (A^2 *ᵥ v)) ⬝ᵥ (A^k *ᵥ (v - (1/8:ℝ) • (A^2 *ᵥ v))) =
    (v ⬝ᵥ (A^k *ᵥ v)) - (v ⬝ᵥ (A^(k+2) *ᵥ v))/4 + (v ⬝ᵥ (A^(k+4) *ᵥ v))/64
  rw [mulVec_sub,mulVec_smul,mulVec_mulVec,← pow_add,sub_dotProduct,smul_dotProduct,
    dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,hd,hd]
  simp only [smul_eq_mul]
  ring

private def second (M : ℕ → ℝ) :=
  M 0 + (2/64)*M 1 + (1/64^2)*M 2

private def fourth (M : ℕ → ℝ) :=
  M 0 + (4/64)*M 1 + (6/64^2)*M 2 + (4/64^3)*M 3 + (1/64^4)*M 4

private def residual (M : ℕ → ℝ) :=
  (16/64^2)*M 2 + (48/64^3)*M 3 + (68/64^4)*M 4 + (56/64^5)*M 5 +
    (28/64^6)*M 6 + (8/64^7)*M 7 + (1/64^8)*M 8

private theorem scalar_sums (v : Fin q → ℝ) :
    let m := mass (jacobi_hermitian q).eigenvectorUnitary id v
    let a := fun i => (jacobi_hermitian q).eigenvalues i / 64
    (∑ i, m i * a i^2) = second (moment 64 v) ∧
    (∑ i, m i * a i^4) = fourth (moment 64 v) ∧
    (∑ i, m i * (a i^4 - 1)^2) = residual (moment 64 v) := by
  simp only [second,fourth,residual,moment_eq_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine ⟨Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_⟩
  all_goals intro i hi; ring

set_option maxHeartbeats 1600000 in
private theorem scalar_bounds (M : ℕ → ℝ) (h : 0 < M 0)
    (he : ∀ k : ℕ, k ≤ 11 → |M (k+1) - (k:ℝ) * M (k-1)| ≤ M 0 / 10^7) :
    0 < squeezed M 0 ∧ squeezed M 0 ≤ second (squeezed M) ∧
    fourth (squeezed M) ≤ 1.01 * squeezed M 0 ∧
    residual (squeezed M) ≤ 0.0026 * squeezed M 0 := by
  have h₀ := abs_le.mp (he 0 (by decide))
  have h₁ := abs_le.mp (he 1 (by decide))
  have h₂ := abs_le.mp (he 2 (by decide))
  have h₃ := abs_le.mp (he 3 (by decide))
  have h₄ := abs_le.mp (he 4 (by decide))
  have h₅ := abs_le.mp (he 5 (by decide))
  have h₆ := abs_le.mp (he 6 (by decide))
  have h₇ := abs_le.mp (he 7 (by decide))
  have h₈ := abs_le.mp (he 8 (by decide))
  have h₉ := abs_le.mp (he 9 (by decide))
  have h₁₀ := abs_le.mp (he 10 (by decide))
  have h₁₁ := abs_le.mp (he 11 (by decide))
  clear he
  simp only [second,fourth,residual,squeezed]
  norm_num at *
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [h,h₁,h₃]
  · linarith only [h,h₀,h₁,h₂,h₃,h₄,h₅]
  · linarith only [h,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  · linarith

theorem scalar :
    ∃ x : Fin (64^3+9) → ℝ, x ≠ 0 ∧ cutoff (64^3) x ∧
      let m := mass (jacobi_hermitian (64^3+9)).eigenvectorUnitary id x
      let a := fun i => (jacobi_hermitian (64^3+9)).eigenvalues i / 64
      (x ⬝ᵥ x) ≤ (∑ i, m i * a i^2) ∧
      (∑ i, m i * a i^4) ≤ 1.01 * (x ⬝ᵥ x) ∧
      (∑ i, m i * (a i^4-1)^2) ≤ 0.0026 * (x ⬝ᵥ x) := by
  let v := state 64 (64^3+9) (4096+250)
  have hv : 0 < moment 64 v 0 := by
    rw [moment,pow_zero,one_mulVec]
    exact dot_self_pos (state_nonzero 64 (by decide : 4096+250 < 64^3+9))
  have ht := scalar_bounds _ hv (truncation 64 (t:=4096) (w:=250) (q:=64^3+9)
    (by norm_num) (by norm_num) (by decide))
  rw [show squeezed (moment 64 v) = moment 64 (squeeze v) from
    funext fun k => (squeeze_moment v k).symm] at ht
  have he : moment 64 (squeeze v) 0 = squeeze v ⬝ᵥ squeeze v := by
    rw [moment,pow_zero,one_mulVec]
  rw [he] at ht
  obtain ⟨h₂,h₄,hr⟩ := scalar_sums (squeeze v)
  refine ⟨squeeze v,?_,?_,?_⟩
  · intro hz
    have hp := ht.1
    rw [hz,zero_dotProduct] at hp
    exact lt_irrefl _ hp
  · exact fun i hi => squeeze_cutoff (state_cutoff 64 (4096+250)) i
      (lt_of_le_of_lt (by decide : 4096+250+2 ≤ 64^3) hi)
  · dsimp only
    rw [h₂,h₄,hr]
    exact ht.2

end ProofAtlas.Nirenberg.Spectral.Round
