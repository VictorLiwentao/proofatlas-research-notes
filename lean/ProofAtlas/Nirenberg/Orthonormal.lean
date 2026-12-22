module

public import ProofAtlas.Nirenberg.Azimuth

/-! # Nonvanishing and orthonormality of all real spherical modes -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic

open Surface MeasureTheory

theorem tower_d_pos (m j : ℕ) : 0 < (tower m true (j+1)).d := by
  induction j with
  | zero => simp [tower, Level.up, nextD]
  | succ j ih =>
    change 0 < 1 + (2 * ((m : ℝ) + (↑(j+1 : ℕ))) - 1) * (tower m true (j+1)).d /
      (2 * ((m : ℝ) + (↑(j+1 : ℕ))) + 1)
    have hp : 0 < 2 * ((m : ℝ) + (↑(j+1 : ℕ))) - 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
    positivity

theorem sector_at_equator (m : ℕ) :
    (sector m).1 (chart true (1,0)) = 1 ∧ (sector m).2 (chart true (1,0)) = 0 := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    have hx : x (chart true (1,0)) = 1 := by norm_num [x, chart, den]
    have hy : y (chart true (1,0)) = 0 := by norm_num [y, chart, den]
    simp only [sector, hx, hy, ih.1, ih.2]
    norm_num

theorem tower_nonzero (m j : ℕ) : ∃ p : Plane, (tower m true j).F (chart true p) ≠ 0 := by
  induction j with
  | zero =>
    refine ⟨(1,0), ?_⟩
    change (sector m).1 _ ≠ 0
    exact (sector_at_equator m).1.trans_ne one_ne_zero
  | succ j ih =>
    obtain ⟨p,hp⟩ := ih
    by_contra! hz
    let u := (tower m true (j+1)).F
    have he : u ∘ chart true = fun _ => 0 := funext hz
    have hg : G z u true p = 0 := by simp [G, gradPair, he]
    have hg' := (tower_valid m true (j+1)).principal_z true p
    rw [show G z (tower m true (j+1)).F true p = 0 from hg, hz, mul_zero, sub_zero] at hg'
    exact mul_ne_zero (tower_d_pos m j).ne' hp hg'.symm

theorem pairing_positive {f : Sphere → ℝ} (hf : Smooth f) {p : Plane}
    (hp : f (chart true p) ≠ 0) : 0 < pairing f f := by
  have hc : Continuous (fun p => f (chart true p)) := (hf.reg true 0).cont
  refine div_pos (integral_pos_of_integrable_nonneg_nonzero (x := p)
    ((hc.mul hc).mul continuous_area) (surface_integrable (hf.mul hf)) ?_ ?_) total_pos
  · exact fun i => mul_nonneg (mul_self_nonneg _) (area_pos i).le
  · exact mul_ne_zero (mul_ne_zero hp hp) (area_pos p).ne'

theorem tower_positive (m j : ℕ) :
    0 < pairing (tower m true j).F (tower m true j).F := by
  obtain ⟨p,hp⟩ := tower_nonzero m j
  exact pairing_positive (tower_valid m true j).principal.1 hp

theorem pairing_Y_pos (i : Mode) : 0 < pairing (Y i) (Y i) := by
  unfold Y
  dsimp only
  split
  · exact tower_positive _ _
  next h =>
    rw [pairing_tower_equal (by omega : 0 < i.2.val - i.1)]
    exact tower_positive _ _

theorem Ynorm_pos (i : Mode) : 0 < Ynorm i := Real.sqrt_pos.mpr (pairing_Y_pos i)

private theorem eigen_strict {i j : Mode} (h : i.1 < j.1) : eigen i < eigen j := by
  have h' : (i.1 : ℝ) < j.1 := by exact_mod_cast h
  unfold eigen
  exact mul_lt_mul h' (by linarith) (by positivity) (by positivity)

theorem pairing_Y_cross {l : ℕ} (a b : Fin (2*l+1))
    (ha : a.val ≤ l) (hb : l < b.val) :
    pairing (Y ⟨l,a⟩) (Y ⟨l,b⟩) = 0 := by
  simp only [Y, ite_eq_left ha, ite_eq_right (not_le.mpr hb)]
  by_cases h : a.val = b.val-l
  · rw [h]
    exact pairing_tower_cross (by omega) _
  · exact pairing_tower_diff h _ _ _ _

theorem pairing_Y_off {i j : Mode} (h : i ≠ j) : pairing (Y i) (Y j) = 0 := by
  by_cases hij : i.1 = j.1
  · rcases i with ⟨l,a⟩
    rcases j with ⟨l',b⟩
    change l = l' at hij
    subst l'
    have hab : a.val ≠ b.val := fun e => h (by rw [Fin.ext e])
    rcases le_or_gt a.val l with ha | ha <;> rcases le_or_gt b.val l with hb | hb
    · simp only [Y, ite_eq_left ha, ite_eq_left hb]
      exact pairing_tower_diff hab _ _ _ _
    · exact pairing_Y_cross a b ha hb
    · rw [pairing_comm]
      exact pairing_Y_cross b a hb ha
    · simp only [Y, ite_eq_right (not_le.mpr ha), ite_eq_right (not_le.mpr hb)]
      exact pairing_tower_diff (by omega) _ _ _ _
  · apply eigenfunction_orthogonality (smooth_Y i) (smooth_Y j) (lap_Y i true) (lap_Y j true)
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact (eigen_strict h').ne
    · exact (eigen_strict h').ne'

theorem pairing_Yhat (i j : Mode) :
    pairing (Yhat i) (Yhat j) = if i = j then 1 else 0 := by
  unfold Yhat
  rw [pairing_scale, pairing_comm, pairing_scale, pairing_comm]
  split
  next h =>
    subst j
    have hz := Ynorm_pos i
    have he : pairing (Y i) (Y i) = Ynorm i ^ 2 :=
      (Real.sq_sqrt (pairing_Y_pos i).le).symm
    rw [he]
    field_simp
  next h => rw [pairing_Y_off h, mul_zero, mul_zero]

end ProofAtlas.Nirenberg.Harmonic
