module

public import ProofAtlas.Nirenberg.Normalization

/-! # Angular derivative and its action on real spherical modes -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic

open Surface MeasureTheory

def az (u : Sphere → ℝ) (c : Bool) (p : Plane) : ℝ :=
  x (chart c p) * G y u c p - y (chart c p) * G x u c p

variable {u v w : Sphere → ℝ}

theorem az_mul (hu : Smooth u) (hv : Smooth v) (c : Bool) (p : Plane) :
    az (fun s => u s * v s) c p =
      az u c p * v (chart c p) + u (chart c p) * az v c p := by
  unfold az
  rw [G_mul y hu hv, G_mul x hu hv]
  ring

theorem az_sub (hu : Smooth u) (hv : Smooth v) (c : Bool) (p : Plane) :
    az (fun s => u s - v s) c p = az u c p - az v c p := by
  unfold az
  rw [G_sub y hu hv, G_sub x hu hv]
  ring

theorem az_add (hu : Smooth u) (hv : Smooth v) (c : Bool) (p : Plane) :
    az (fun s => u s + v s) c p = az u c p + az v c p := by
  unfold az
  rw [G_add y hu hv, G_add x hu hv]
  ring

theorem az_scale (r : ℝ) (hu : Smooth u) (c : Bool) (p : Plane) :
    az (fun s => r * u s) c p = r * az u c p := by
  unfold az
  rw [G_scale y r hu, G_scale x r hu]
  ring

theorem az_x (c : Bool) (p : Plane) : az x c p = -y (chart c p) := by
  unfold az
  rw [G_yx, G_xx]
  ring

theorem az_y (c : Bool) (p : Plane) : az y c p = x (chart c p) := by
  unfold az
  rw [G_yy, G_xy]
  ring

theorem az_z (c : Bool) (p : Plane) : az z c p = 0 := by
  unfold az
  rw [G_comm y z, G_comm x z, G_zx, G_zy]
  ring

theorem az_sector (m : ℕ) (c : Bool) (p : Plane) :
    az (sector m).1 c p = -(m:ℝ) * (sector m).2 (chart c p) ∧
    az (sector m).2 c p = (m:ℝ) * (sector m).1 (chart c p) := by
  induction m with
  | zero => simp [sector, az]
  | succ m ih =>
    have hu := (sector_eq m).re.1
    have hv := (sector_eq m).im.1
    simp only [sector, Nat.cast_succ]
    rw [az_sub (smooth_x.mul hu) (smooth_y.mul hv), az_add (smooth_y.mul hu) (smooth_x.mul hv),
      az_mul smooth_x hu, az_mul smooth_y hv, az_mul smooth_y hu, az_mul smooth_x hv,
      az_x, az_y, ih.1, ih.2]
    constructor <;> ring

def angularSpeed (m : ℕ) (b : Bool) : ℝ := if b then -(m : ℝ) else m

theorem tower_d (m j : ℕ) (b : Bool) : (tower m b j).d = (tower m (!b) j).d := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [tower, Level.up, ih]

theorem az_tower (m : ℕ) (b : Bool) (j : ℕ) (c : Bool) (p : Plane) :
    az (tower m b j).F c p =
      angularSpeed m b * (tower m (!b) j).F (chart c p) ∧
    az (tower m b j).W c p =
      angularSpeed m b * (tower m (!b) j).W (chart c p) := by
  induction j with
  | zero =>
    cases b
    · exact ⟨(az_sector m c p).2, by simp [tower, az]⟩
    · exact ⟨(az_sector m c p).1, by simp [tower, az]⟩
  | succ j ih =>
    have hu := (tower_valid m b j).principal.1
    have hw := (tower_valid m b j).companion.1
    simp only [tower, Level.up]
    rw [az_sub (smooth_z.mul hu) (hw.scale _), az_mul smooth_z hu, az_scale _ hw,
      az_scale _ hu, az_z, ih.1, ih.2, tower_d m j b]
    constructor <;> ring

/-- Rotation around the vertical axis has zero average. This follows by
applying Green's formula to the coordinate functions and their products. -/
theorem average_az (hu : Smooth u)
    (he : ∀ p, az u true p = v (chart true p)) : Surface.average v = 0 := by
  have hx := green (smooth_y.mul hu) smooth_x (smooth_x.scale (-2)) (L_x true)
  have hy := green (smooth_x.mul hu) smooth_y (smooth_y.scale (-2)) (L_y true)
  have heq :
      pairing (fun s => y s * u s) (fun s => -2 * x s) =
      pairing (fun s => x s * u s) (fun s => -2 * y s) := by
    unfold pairing
    congr 1
    funext s
    ring
  rw [hx, hy] at heq
  have hei : (fun p => v (chart true p) * area p) =
      (fun p => G (fun s => x s * u s) y true p * area p -
       G (fun s => y s * u s) x true p * area p) := by
    funext p
    rw [← he, az, G_comm _ y, G_comm _ x, G_mul y smooth_x hu,
      G_mul x smooth_y hu, G_yx, G_xy]
    ring
  unfold Surface.average
  rw [hei, integral_sub (integrable_gradPair (smooth_x.mul hu) smooth_y)
    (integrable_gradPair (smooth_y.mul hu) smooth_x)]
  rw [sub_div]
  simp only [neg_div] at heq
  linarith


theorem pairing_az (hu : Smooth u) (hv : Smooth v) {u' v' : Sphere → ℝ}
    (hu' : Smooth u') (hv' : Smooth v')
    (eu : ∀ p, az u true p = u' (chart true p))
    (ev : ∀ p, az v true p = v' (chart true p)) :
    pairing u' v + pairing u v' = 0 := by
  unfold pairing
  rw [← average_add (hu'.mul hv) (hu.mul hv')]
  exact average_az (hu.mul hv) (fun p => by rw [az_mul hu hv, eu, ev])

theorem pairing_tower (m : ℕ) (b : Bool) (j l : ℕ) (d : Bool) (k : ℕ) :
    angularSpeed m b * pairing (tower m (!b) j).F (tower l d k).F +
    angularSpeed l d * pairing (tower m b j).F (tower l (!d) k).F = 0 := by
  have h := pairing_az (tower_valid m b j).principal.1 (tower_valid l d k).principal.1
    ((tower_valid m (!b) j).principal.1.scale (angularSpeed m b))
    ((tower_valid l (!d) k).principal.1.scale (angularSpeed l d))
    (fun p => (az_tower m b j true p).1) (fun p => (az_tower l d k true p).1)
  rw [pairing_comm, pairing_scale, pairing_comm (tower l d k).F, pairing_scale] at h
  exact h

theorem pairing_tower_diff {m l : ℕ} (hml : m ≠ l) (b : Bool) (j : ℕ) (d : Bool) (k : ℕ) :
    pairing (tower m b j).F (tower l d k).F = 0 := by
  have h1 := pairing_tower m (!b) j l d k
  have h2 := pairing_tower m b j l (!d) k
  simp only [Bool.not_not] at h1 h2
  have h3 : ((m:ℝ)^2 - (l:ℝ)^2) * pairing (tower m b j).F (tower l d k).F = 0 := by
    cases b <;> cases d <;>
      simp only [angularSpeed, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2
    · linear_combination -(m:ℝ) * h1 + (l:ℝ) * h2
    · linear_combination -(m:ℝ) * h1 - (l:ℝ) * h2
    · linear_combination (m:ℝ) * h1 + (l:ℝ) * h2
    · linear_combination (m:ℝ) * h1 - (l:ℝ) * h2
  have hn : (m:ℝ)^2 ≠ (l:ℝ)^2 := by
    intro he
    have e := (sq_eq_sq₀ (Nat.cast_nonneg m) (Nat.cast_nonneg l)).mp he
    exact hml (by exact_mod_cast e)
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hn)

theorem pairing_tower_cross {m : ℕ} (hm : 0 < m) (j : ℕ) :
    pairing (tower m true j).F (tower m false j).F = 0 := by
  have h := pairing_tower m false j m false j
  simp only [angularSpeed, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h
  rw [pairing_comm (tower m false j).F] at h
  apply (mul_eq_zero.mp (show (m:ℝ) * pairing (tower m true j).F (tower m false j).F = 0 by
    linarith)).resolve_left
  positivity

theorem pairing_tower_equal {m : ℕ} (hm : 0 < m) (j : ℕ) :
    pairing (tower m false j).F (tower m false j).F =
      pairing (tower m true j).F (tower m true j).F := by
  have h := pairing_tower m false j m true j
  simp only [angularSpeed, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  apply mul_left_cancel₀ (by positivity : (m:ℝ) ≠ 0)
  linarith

end ProofAtlas.Nirenberg.Harmonic
