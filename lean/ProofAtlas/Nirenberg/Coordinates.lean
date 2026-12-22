module

public import ProofAtlas.Nirenberg.Calculus
public import ProofAtlas.Nirenberg.Modes

/-! # Laplacians and gradient pairings of the coordinate functions -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic

def invDen (p : Plane) := (den p)⁻¹

theorem reg_coord (a : Bool) (n : ℕ) : Reg n (coord a) := by
  refine Reg.of_derivs ?_ (fun b p => (coord_deriv b a p).differentiableAt) ?_
  · cases a
    · exact continuous_snd
    · exact continuous_fst
  · intro m hm b
    have e : D b (coord a) = (fun _ => if b = a then 1 else 0) :=
      funext fun p => (coord_deriv b a p).deriv
    rw [e]
    exact Reg.const _ _

theorem reg_invDen (n : ℕ) : Reg n invDen := by
  have hx := reg_coord true n
  have hy := reg_coord false n
  have h : Reg n den := by
    unfold den
    simp only [sq]
    exact ((Reg.const _ 1).add (hx.mul hx)).add (hy.mul hy)
  exact h.inv (fun p => (den_pos p).ne')

theorem smooth_x : Smooth x := by
  rw [smooth_iff_reg]
  intro c n
  change Reg n (fun p => 2 * p.1 / den p)
  simp only [div_eq_mul_inv]
  exact ((Reg.const _ 2).mul (reg_coord true _)).mul (reg_invDen _)

theorem smooth_y : Smooth y := by
  rw [smooth_iff_reg]
  intro c n
  change Reg n (fun p => 2 * p.2 / den p)
  simp only [div_eq_mul_inv]
  exact ((Reg.const _ 2).mul (reg_coord false _)).mul (reg_invDen _)

theorem smooth_z : Smooth z := by
  rw [smooth_iff_reg]
  intro c n
  change Reg n (fun p => pole c * (1 - 2 / den p))
  simp only [div_eq_mul_inv, sub_eq_add_neg]
  exact (Reg.const _ _).mul ((Reg.const _ _).add (((Reg.const _ _).mul (reg_invDen _)).neg))

theorem D_invDen (a : Bool) : D a invDen = fun p => (-2 * coord a p) * (invDen p * invDen p) := by
  ext p
  have h := (den_deriv a p).fun_inv (by simp [(den_pos p).ne'])
  change deriv (fun t => (den (step a p t))⁻¹) 0 = _
  rw [h.deriv, step_zero]
  simp only [invDen, div_eq_mul_inv, ← inv_pow]
  ring

theorem D_coord (a b : Bool) (p : Plane) :
    D a (coord b) p = if a = b then 1 else 0 := (coord_deriv a b p).deriv

theorem D2_invDen (a : Bool) (p : Plane) :
    D a (D a invDen) p = -2 * invDen p ^ 2 + 8 * coord a p ^ 2 * invDen p ^ 3 := by
  have ha := reg_coord a 0
  have hi := reg_invDen 0
  rw [D_invDen, ((Reg.const 0 (-2)).mul ha).D_mul (hi.mul hi),
    (Reg.const 0 (-2)).D_mul ha, hi.D_mul hi, D_const]
  simp only [D_coord, D_invDen, ↓reduceIte]
  ring

theorem lap_invDen (p : Plane) : lap invDen p = 1 - 2 * invDen p := by
  rw [lap, D2_invDen, D2_invDen]
  have hd := den_pos p
  unfold invDen
  field_simp
  simp [coord, den]
  ring

theorem lap_coordinate (a : Bool) (p : Plane) :
    lap (fun q => 2 * coord a q * invDen q) p = -2 * (2 * coord a p * invDen p) := by
  have ha := reg_coord a 1
  have hi := reg_invDen 1
  have e (b : Bool) : D b (fun q => 2 * coord a q) = fun _ => 2 * (if b = a then 1 else 0) := by
    rw [(Reg.const 1 2).D_mul ha, D_const]
    ext s
    simp only [D_coord, zero_mul, zero_add]
  conv_lhs =>
    unfold lap
    rw [((Reg.const 1 2).mul ha).D2_mul hi, ((Reg.const 1 2).mul ha).D2_mul hi,
      e, e, D_const, D_const]
    dsimp only
    rw [D2_invDen, D2_invDen, D_invDen, D_invDen]
  have hd := den_pos p
  unfold invDen
  cases a <;> simp [coord] <;> field_simp <;> unfold den <;> ring

@[simp] theorem L_x (c : Bool) (p : Plane) : L x c p = -2 * x (chart c p) := by
  change lap (fun q => 2 * q.1 / den q) p = -2 * (2 * p.1 / den p)
  simp only [div_eq_mul_inv]
  exact lap_coordinate true p

@[simp] theorem L_y (c : Bool) (p : Plane) : L y c p = -2 * y (chart c p) := by
  change lap (fun q => 2 * q.2 / den q) p = -2 * (2 * p.2 / den p)
  simp only [div_eq_mul_inv]
  exact lap_coordinate false p

@[simp] theorem L_z (c : Bool) (p : Plane) : L z c p = -2 * z (chart c p) := by
  have e (a : Bool) : D a (D a (z ∘ chart c)) =
      fun q => pole c * (0 + -2 * D a (D a invDen) q) := by
    have hi := reg_invDen 1
    have h0 := hi.deriv (Nat.zero_lt_succ 0) a
    have e1 : D a (z ∘ chart c) = fun q => (-2 * pole c) * D a invDen q := by
      ext q
      change D a (Z c) q = _
      rw [D_chart_z, D_invDen]
      simp only [invDen, div_eq_mul_inv, ← inv_pow]
      ring
    rw [e1, (Reg.const 0 _).D_mul h0, D_const]
    ext
    ring
  unfold L lap
  rw [e, e]
  change _ = -2 * (pole c * (1 - 2 / den p))
  have hi := lap_invDen p
  unfold lap invDen at hi
  unfold invDen
  rw [div_eq_mul_inv (2 : ℝ) (den p), ← hi]
  ring

theorem D_x (a c : Bool) (p : Plane) :
    D a (x ∘ chart c) p =
      (2 * (if a = true then 1 else 0) * den p - 4 * p.1 * coord a p) / den p ^ 2 :=
  D_chart_coord c a true p

theorem D_y (a c : Bool) (p : Plane) :
    D a (y ∘ chart c) p =
      (2 * (if a = false then 1 else 0) * den p - 4 * p.2 * coord a p) / den p ^ 2 :=
  D_chart_coord c a false p

theorem D_z (a c : Bool) (p : Plane) :
    D a (z ∘ chart c) p = pole c * 4 * coord a p / den p ^ 2 := D_chart_z c a p

@[simp] theorem G_xx (c : Bool) (p : Plane) :
    G x x c p = 1 - x (chart c p)^2 := by
  have hd := den_pos p
  simp only [G, gradPair, D_x, coord, Bool.false_eq_true, ↓reduceIte]
  change _ = 1 - (2*p.1 / den p)^2
  field_simp
  unfold den
  ring

@[simp] theorem G_yy (c : Bool) (p : Plane) :
    G y y c p = 1 - y (chart c p)^2 := by
  have hd := den_pos p
  simp only [G, gradPair, D_y, coord, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  change _ = 1 - (2*p.2 / den p)^2
  field_simp
  unfold den
  ring

@[simp] theorem G_zz (c : Bool) (p : Plane) :
    G z z c p = 1 - z (chart c p)^2 := by
  have hd := den_pos p
  simp only [G, gradPair, D_z, coord, Bool.false_eq_true, ↓reduceIte]
  change _ = 1 - (pole c * (1 - 2 / den p))^2
  field_simp
  unfold den
  cases c <;> simp only [pole, Bool.false_eq_true, ↓reduceIte] <;> ring

@[simp] theorem G_xy (c : Bool) (p : Plane) :
    G x y c p = -x (chart c p) * y (chart c p) := by
  have hd := den_pos p
  simp only [G, gradPair, D_x, D_y, coord, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  change _ = -(2*p.1 / den p) * (2*p.2 / den p)
  field_simp
  unfold den
  ring

@[simp] theorem G_yx (c : Bool) (p : Plane) :
    G y x c p = -x (chart c p) * y (chart c p) := by rw [G_comm, G_xy]

@[simp] theorem G_zx (c : Bool) (p : Plane) :
    G z x c p = -z (chart c p) * x (chart c p) := by
  have hd := den_pos p
  simp only [G, gradPair, D_z, D_x, coord, Bool.false_eq_true, ↓reduceIte]
  change _ = -(pole c * (1 - 2 / den p)) * (2*p.1 / den p)
  field_simp
  unfold den
  ring

@[simp] theorem G_zy (c : Bool) (p : Plane) :
    G z y c p = -z (chart c p) * y (chart c p) := by
  have hd := den_pos p
  simp only [G, gradPair, D_z, D_y, coord, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  change _ = -(pole c * (1 - 2 / den p)) * (2*p.2 / den p)
  field_simp
  unfold den
  ring

end ProofAtlas.Nirenberg.Harmonic
