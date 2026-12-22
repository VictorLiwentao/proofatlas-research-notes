module

public import ProofAtlas.Nirenberg.Coordinates
public import Mathlib.Tactic.LinearCombination

/-!
# The spherical harmonic eigenvalue equation

Start with powers of x + iy. For the real and imaginary parts u and v,
two linear combinations of their gradient pairings are enough to carry
the induction. The vertical recurrence then raises the degree one at a time.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic

def HasDegree (f : Sphere → ℝ) (k : ℝ) : Prop :=
  Smooth f ∧ ∀ c p, L f c p = -(k * (k+1)) * f (chart c p)

structure SectorEq (u v : Sphere → ℝ) (k : ℝ) : Prop where
  re : HasDegree u k
  im : HasDegree v k
  zx : ∀ c p, G z u c p = -k * z (chart c p) * u (chart c p)
  zy : ∀ c p, G z v c p = -k * z (chart c p) * v (chart c p)
  xx : ∀ c p, G x u c p - G y v c p =
    -k * (x (chart c p) * u (chart c p) - y (chart c p) * v (chart c p))
  yy : ∀ c p, G y u c p + G x v c p =
    -k * (y (chart c p) * u (chart c p) + x (chart c p) * v (chart c p))

theorem SectorEq.up {u v : Sphere → ℝ} {k : ℝ} (h : SectorEq u v k) :
    SectorEq (fun s => x s * u s - y s * v s)
      (fun s => y s * u s + x s * v s) (k+1) := by
  have hx := smooth_x
  have hy := smooth_y
  have hu := h.re.1
  have hv := h.im.1
  have hu' := (hx.mul hu).sub (hy.mul hv)
  have hv' := (hy.mul hu).add (hx.mul hv)
  refine ⟨⟨hu', ?_⟩, ⟨hv', ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro c p
    rw [L_sub (hx.mul hu) (hy.mul hv), L_mul hx hu, L_mul hy hv, L_x, L_y, h.re.2, h.im.2]
    linear_combination 2 * h.xx c p
  · intro c p
    rw [L_add (hy.mul hu) (hx.mul hv), L_mul hy hu, L_mul hx hv, L_x, L_y, h.re.2, h.im.2]
    linear_combination 2 * h.yy c p
  · intro c p
    rw [G_sub z (hx.mul hu) (hy.mul hv), G_mul z hx hu, G_mul z hy hv, G_zx, G_zy, h.zx, h.zy]
    ring
  · intro c p
    rw [G_add z (hy.mul hu) (hx.mul hv), G_mul z hy hu, G_mul z hx hv, G_zx, G_zy, h.zx, h.zy]
    ring
  · intro c p
    rw [G_sub x (hx.mul hu) (hy.mul hv), G_add y (hy.mul hu) (hx.mul hv),
      G_mul x hx hu, G_mul x hy hv, G_mul y hy hu, G_mul y hx hv, G_xx, G_yy, G_xy, G_yx]
    linear_combination x (chart c p) * h.xx c p - y (chart c p) * h.yy c p
  · intro c p
    rw [G_sub y (hx.mul hu) (hy.mul hv), G_add x (hy.mul hu) (hx.mul hv),
      G_mul y hx hu, G_mul y hy hv, G_mul x hy hu, G_mul x hx hv, G_xx, G_yy, G_xy, G_yx]
    linear_combination y (chart c p) * h.xx c p + x (chart c p) * h.yy c p

theorem sector_eq (m : ℕ) : SectorEq (sector m).1 (sector m).2 m := by
  induction m with
  | zero =>
    simp only [sector, Nat.cast_zero]
    refine ⟨⟨smooth_const _,?_⟩, ⟨smooth_const _,?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact ih.up

structure Level.Valid (u : Level) (k : ℝ) : Prop where
  principal : HasDegree u.F k
  companion : HasDegree u.W (k-1)
  principal_z : ∀ c p, G z u.F c p = u.W (chart c p) - k * z (chart c p) * u.F (chart c p)
  companion_z : ∀ c p, G z u.W c p = k * z (chart c p) * u.W (chart c p) -
    (2*k-1) * u.d * u.F (chart c p)

theorem Level.Valid.up {u : Level} {k : ℝ} (h : u.Valid k) (hk : 0 ≤ k) :
    (u.up k).Valid (k+1) := by
  have hz := smooth_z
  have hu := h.principal.1
  have hw := h.companion.1
  have hden : 0 < 2*k+1 := by positivity
  refine ⟨⟨(hz.mul hu).sub (hw.scale _), ?_⟩, ⟨hu.scale _, ?_⟩, ?_, ?_⟩
  · intro c p
    simp only [Level.up]
    rw [L_sub (hz.mul hu) (hw.scale _), L_mul hz hu, L_scale _ hw,
      L_z, h.principal.2, h.companion.2, h.principal_z]
    field_simp
    ring
  · intro c p
    simp only [Level.up]
    rw [L_scale _ hu, h.principal.2]
    ring
  · intro c p
    simp only [Level.up]
    rw [G_sub z (hz.mul hu) (hw.scale _), G_mul z hz hu, G_scale z _ hw,
      G_zz, h.principal_z, h.companion_z]
    unfold nextD
    field_simp
    ring
  · intro c p
    simp only [Level.up]
    rw [G_scale z _ hu, h.principal_z]
    field_simp
    ring

theorem tower_valid (m : ℕ) (b : Bool) (j : ℕ) :
    (tower m b j).Valid ((m:ℝ) + j) := by
  induction j with
  | zero =>
    have hs := sector_eq m
    simp only [tower, Nat.cast_zero, add_zero]
    refine ⟨?_, ⟨smooth_const _,?_⟩, ?_, ?_⟩
    · cases b
      · exact hs.im
      · exact hs.re
    · simp
    · intro c p
      cases b <;> simp [hs.zx, hs.zy]
    · simp
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact ih.up (by positivity)

theorem Y_hasDegree (i : Mode) : HasDegree (Y i) i.1 := by
  unfold Y
  dsimp only
  split
  next h =>
    have e : (i.2.val : ℝ) + ↑(i.1 - i.2.val) = i.1 := by
      rw [Nat.cast_sub h]
      ring
    exact e ▸ (tower_valid i.2.val true (i.1 - i.2.val)).principal
  next h =>
    have hle : i.2.val - i.1 ≤ i.1 := by omega
    have e : ((i.2.val - i.1 : ℕ) : ℝ) + ↑(i.1 - (i.2.val - i.1)) = i.1 := by
      rw [Nat.cast_sub hle]
      ring
    exact e ▸ (tower_valid (i.2.val-i.1) false (i.1-(i.2.val-i.1))).principal

theorem smooth_Y (i : Mode) : Smooth (Y i) := (Y_hasDegree i).1

theorem lap_Y (i : Mode) (c : Bool) (p : Plane) :
    L (Y i) c p = -eigen i * Y i (chart c p) := (Y_hasDegree i).2 c p

@[simp] theorem Y_zero : Y ⟨0,0⟩ = fun _ => 1 := rfl

end ProofAtlas.Nirenberg.Harmonic
