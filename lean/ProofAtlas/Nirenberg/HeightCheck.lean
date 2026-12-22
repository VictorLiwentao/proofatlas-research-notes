module

public import ProofAtlas.Nirenberg.Interpolation

/-!
# The explicit Legendre polynomial in §7

A positive reciprocal conformal factor with minimum strictly above one
has the same constant and first curvature coefficients as the impossible
target −1. Its curvature has only degrees zero, two, and four.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.HeightCheck
open Harmonic Surface Interpolation

def t : ℝ := 5/(2*Real.sqrt 11)

def v (s : Sphere) : ℝ := 2-t + (3*t)*(z s*z s)

theorem legendre_formula (s : Sphere) :
    v s = 2 + 5 / Real.sqrt 11 * ((3*z s^2 - 1)/2) := by
  unfold v t
  ring

theorem t_sq : t^2 = 25/44 := by
  rw [t,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
  norm_num

theorem v_floor (s : Sphere) : 1 < v s := by
  have ht : 0 < t := by unfold t; positivity
  have hh : t < 1 := by nlinarith [t_sq]
  unfold v
  linarith [mul_nonneg (by positivity : 0 ≤ 3*t) (mul_self_nonneg (z s))]

theorem smooth_v : Smooth v :=
  (smooth_const _).add ((smooth_z.mul smooth_z).scale _)

theorem v_lap (c : Bool) (p : Plane) :
    L v c p = 3*t*(2-6*z (chart c p)^2) := by
  unfold v
  rw [L_add (smooth_const _) ((smooth_z.mul smooth_z).scale _),L_const,
    L_scale _ (smooth_z.mul smooth_z),L_mul smooth_z smooth_z,G_zz,L_z]
  ring

theorem v_grad (f : Sphere → ℝ) (c : Bool) (p : Plane) :
    G f v c p = 6*t*z (chart c p) * G f z c p := by
  unfold v
  rw [G_add f (smooth_const _) ((smooth_z.mul smooth_z).scale _),G_const,
    G_scale _ _ (smooth_z.mul smooth_z),G_mul f smooth_z smooth_z]
  ring

theorem Y_two (s : Sphere) : Harmonic.Y ⟨2,0⟩ s = z s^2 - 1/3 := by
  norm_num [Harmonic.Y,tower,Level.up,sector,nextD]
  ring

theorem Y_four (s : Sphere) : Harmonic.Y ⟨4,0⟩ s = z s^4 - 6/7*z s^2 + 3/35 := by
  norm_num [Harmonic.Y,tower,Level.up,sector,nextD]
  ring

theorem curvature_expansion :
    curvature v = (fun _ => (-1:ℝ)) +
      ((-24*t-96/7*t^2) • Harmonic.Y ⟨2,0⟩ + (-9*t^2) • Harmonic.Y ⟨4,0⟩) := by
  funext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  rw [← curvature_chart smooth_v,Q_divergence smooth_v,L_mul smooth_v smooth_v,
    v_lap,v_grad,G_comm v z,v_grad,G_zz]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,Y_two,Y_four,v]
  linear_combination (-44/5) * t_sq

theorem low_orthogonal (i : Mode) (hi : i ∈ modes 1) (j : Mode) (hj : 2 ≤ j.1) :
    pairing (Yhat i) (Harmonic.Y j) = 0 := by
  refine eigenfunction_orthogonality (smooth_Yhat i) (smooth_Y j)
    (lap_Yhat i true) (lap_Y j true) ?_
  have h₁ : (i.1:ℝ) ≤ 1 := by exact_mod_cast mem_modes.mp hi
  have h₂ : (2:ℝ) ≤ j.1 := by exact_mod_cast hj
  unfold eigen
  nlinarith [Nat.cast_nonneg (α := ℝ) i.1]

theorem low_match (i : Mode) (hi : i ∈ modes 1) :
    coefficient (curvature v) i = coefficient (fun _ => -1) i := by
  have ha : Smooth ((-24*t-96/7*t^2) • Harmonic.Y ⟨2,0⟩) := (smooth_Y ⟨2,0⟩).scale (-24*t-96/7*t^2)
  have hb : Smooth ((-9*t^2) • Harmonic.Y ⟨4,0⟩) := (smooth_Y ⟨4,0⟩).scale (-9*t^2)
  have hab : Smooth (((-24*t-96/7*t^2) • Harmonic.Y ⟨2,0⟩) + ((-9*t^2) • Harmonic.Y ⟨4,0⟩)) :=
    ha.add hb
  rw [curvature_expansion, coefficient, coefficient]
  rw [pairing_add (smooth_Yhat i) (smooth_const _) hab,
    pairing_add (smooth_Yhat i) ha hb, pairing_smul,pairing_smul,
    low_orthogonal i hi ⟨2,0⟩ (by decide),low_orthogonal i hi ⟨4,0⟩ (by decide)]
  ring

theorem example_match :
    Match (fun _ => -1) 1 1 (curvature v) v ∧
      1 < minimum v ∧ ¬Prescribable (fun _ => -1) := by
  refine ⟨⟨⟨smooth_v,fun s => zero_lt_one.trans (v_floor s),curvature_chart smooth_v⟩,
    fun s => (v_floor s).le,low_match⟩,?_,by rw [prescribable_const_iff]; norm_num⟩
  obtain ⟨s,hs⟩ := smooth_v.minimum_attained
  rw [← hs]
  exact v_floor s

end ProofAtlas.Nirenberg.HeightCheck
