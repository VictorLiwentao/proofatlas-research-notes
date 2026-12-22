module

public import ProofAtlas.Nirenberg.Orthonormal

/-!
# Exact spherical monomial integrals by removing coordinate pairs

For a word w of length d in x,y,z, the integral of coordinate i times
w is the integral with a matching i erased from w, times its multiplicity
divided by d+2. This includes the case of an absent coordinate.
-/

@[expose] public section
namespace ProofAtlas.Nirenberg.Harmonic.Exact

open Surface

abbrev Word := List (Fin 3)

def moment : Word → ℚ
  | [] => 1
  | i :: w => w.count i * moment (w.erase i) / ((w.length : ℚ) + 2)
termination_by w => w.length
decreasing_by exact Nat.lt_succ_of_le List.length_erase_le

noncomputable section

def coord3 : Fin 3 → Sphere → ℝ
  | 0 => x
  | 1 => y
  | 2 => z

def mono (w : Word) (s : Sphere) : ℝ := (w.map fun i => coord3 i s).prod

@[simp] theorem mono_nil : mono [] = fun _ => 1 := rfl

theorem mono_cons (i : Fin 3) (w : Word) :
    mono (i::w) = fun s => coord3 i s * mono w s := rfl

theorem smooth_coord3 (i : Fin 3) : Smooth (coord3 i) := by
  fin_cases i
  · exact smooth_x
  · exact smooth_y
  exact smooth_z

theorem smooth_mono (w : Word) : Smooth (mono w) := by
  induction w with
  | nil => exact smooth_const _
  | cons i w ih => exact (smooth_coord3 i).mul ih

theorem lap_coord3 (i : Fin 3) (p : Plane) :
    L (coord3 i) true p = -2 * coord3 i (chart true p) := by
  fin_cases i
  · exact L_x true p
  · exact L_y true p
  exact L_z true p

theorem grad_coord3 (i j : Fin 3) (p : Plane) :
    G (coord3 i) (coord3 j) true p = (if j = i then 1 else 0) -
      coord3 i (chart true p) * coord3 j (chart true p) := by
  have hx := G_comm x z true p
  have hy := G_comm y z true p
  fin_cases i <;> fin_cases j <;> norm_num [coord3, hx, hy] <;> ring

theorem grad_mono (i : Fin 3) (w : Word) (p : Plane) :
    G (coord3 i) (mono w) true p =
      (w.count i : ℝ) * mono (w.erase i) (chart true p) -
      (w.length : ℝ) * mono (i::w) (chart true p) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [mono_cons j, G_mul _ (smooth_coord3 j) (smooth_mono w), grad_coord3, ih]
    by_cases he : j = i
    · subst j
      rw [List.erase_cons_head]
      simp only [List.count_cons_self, List.length_cons, Nat.cast_add, Nat.cast_one,
        ite_true, mono_cons]
      by_cases hi : i ∈ w
      · have hw : mono w (chart true p) = coord3 i (chart true p) * mono (w.erase i) (chart true p) :=
          ((List.perm_cons_erase hi).map (fun k => coord3 k (chart true p))).prod_eq
        rw [hw]
        ring
      rw [List.count_eq_zero.mpr hi]
      push_cast
      ring
    rw [List.erase_cons_tail (by simpa using he)]
    simp only [List.count_cons, beq_iff_eq, he, ite_false, Nat.add_zero, List.length_cons,
      Nat.cast_add, Nat.cast_one, mono_cons]
    ring

theorem average_step (i : Fin 3) (w : Word) :
    average (mono (i::w)) =
      (w.count i : ℝ) * average (mono (w.erase i)) / ((w.length : ℝ) + 2) := by
  let f := fun s => (w.count i : ℝ) * mono (w.erase i) s +
    (-(w.length:ℝ)) * mono (i::w) s
  have e : average f = 2 * average (mono (i::w)) := by
    have h := green (smooth_mono w) (smooth_coord3 i) ((smooth_coord3 i).scale (-2)) (lap_coord3 i)
    rw [pairing_scale, pairing_comm] at h
    have he (p : Plane) : G (mono w) (coord3 i) true p = f (chart true p) := by
      rw [G_comm, grad_mono]
      unfold f
      ring
    simp_rw [he] at h
    rw [neg_div] at h
    change -2 * average (mono (i::w)) = -average f at h
    linarith
  unfold f at e
  rw [average_add ((smooth_mono _).scale _) ((smooth_mono _).scale _),
    average_scale, average_scale] at e
  rw [eq_div_iff (by positivity)]
  linarith

theorem average_mono (w : Word) : average (mono w) = (moment w : ℝ) := by
  match w with
  | [] => simp [moment, average_one]
  | i :: v =>
    rw [average_step, average_mono (v.erase i), moment]
    push_cast
    rfl
termination_by w.length
decreasing_by exact Nat.lt_succ_of_le List.length_erase_le

end
end ProofAtlas.Nirenberg.Harmonic.Exact
