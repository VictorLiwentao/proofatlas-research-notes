module

public import ProofAtlas.Nirenberg.Rotation

/-! # The spherical addition formula on the diagonal

The sum of squared normalized modes through a given degree is invariant
under every infinitesimal rotation. Green's formula then forces every
nonconstant coefficient to vanish. The constant follows by integration.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic

open Surface MeasureTheory

theorem G_coordinates (f g : Sphere → ℝ) (c : Bool) (p : Plane) :
    G x f c p * G x g c p + G y f c p * G y g c p + G z f c p * G z g c p =
      G f g c p := by
  let a := D true (f ∘ chart c) p
  let b := D false (f ∘ chart c) p
  let d := D true (g ∘ chart c) p
  let e := D false (g ∘ chart c) p
  calc
    _ = (den p ^ 2 / 4)^2 *
        (a*d*induced c true true p + (a*e+b*d)*induced c true false p +
          b*e*induced c false false p) := by
      unfold G gradPair a b d e induced
      ring!
    _ = _ := by
      simp only [round_metric, ↓reduceIte, Bool.true_eq_false, mul_zero, add_zero]
      have := den_pos p
      unfold G gradPair a b d e
      field_simp

theorem tangent (f : Sphere → ℝ) (c : Bool) (p : Plane) :
    x (chart c p) * G x f c p + y (chart c p) * G y f c p + z (chart c p) * G z f c p = 0 := by
  have e : (fun s => x s * x s + y s * y s + z s * z s) = fun _ => 1 := by
    funext s
    simp only [← sq]
    exact s.property
  have h := congrArg (fun g => G f g c p) e
  rw [G_add f ((smooth_x.mul smooth_x).add (smooth_y.mul smooth_y)) (smooth_z.mul smooth_z),
    G_add f (smooth_x.mul smooth_x) (smooth_y.mul smooth_y), G_mul f smooth_x smooth_x,
    G_mul f smooth_y smooth_y, G_mul f smooth_z smooth_z, G_const, G_comm f x,
    G_comm f y, G_comm f z] at h
  linear_combination h / 2

theorem spin_pair (f g : Sphere → ℝ) (c : Bool) (p : Plane) :
    spin x y f c p * spin x y g c p + spin x z f c p * spin x z g c p +
    spin y z f c p * spin y z g c p = G f g c p := by
  have e : x (chart c p)^2 + y (chart c p)^2 + z (chart c p)^2 = 1 := (chart c p).property
  rw [← G_coordinates]
  unfold spin
  linear_combination (G x f c p * G x g c p + G y f c p * G y g c p + G z f c p * G z g c p) * e -
    (x (chart c p) * G x g c p + y (chart c p) * G y g c p + z (chart c p) * G z g c p) * tangent f c p


theorem spin_sum {ι : Type*} {f : ι → Sphere → ℝ} (u v : Sphere → ℝ)
    (s : Finset ι) (hf : ∀ i, Smooth (f i)) (c : Bool) (p : Plane) :
    spin u v (∑ i ∈ s, f i) c p = ∑ i ∈ s, spin u v (f i) c p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change spin u v (fun _ => 0) c p = 0
    simp [spin]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, spin_add _ _ (hf i) (smooth_sum s hf), ih]

def diagonal (n : ℕ) : Sphere → ℝ := ∑ i ∈ modes n, Yhat i * Yhat i

theorem diagonal_mem (n : ℕ) : diagonal n ∈ space (n+n) :=
  (space _).sum_mem fun i hi =>
    mul_mem (Yhat_mem i (mem_modes.mp hi)) (Yhat_mem i (mem_modes.mp hi))

theorem Rotation.spin_diagonal {u v : Sphere → ℝ}
    (h : Rotation u v) (n : ℕ) (c : Bool) (p : Plane) :
    spin u v (diagonal n) c p = 0 := by
  choose F hF eF using fun i => (h.derived (Yhat_mem i le_rfl)).2
  have skew (i j : Mode) : coefficient (F i) j + coefficient (F j) i = 0 := by
    rw [coefficient, coefficient, pairing_comm _ (F i)]
    exact h.skew (smooth_Yhat i) (smooth_Yhat j) (smooth_mem (hF i)) (smooth_mem (hF j))
      (eF i true) (eF j true)
  let yv := fun i => Yhat i (chart c p)
  let A : Mode → Mode → ℝ := fun i j => coefficient (F i) j * yv j * yv i
  have e (i : Mode) (hi : i ∈ modes n) :
      F i (chart c p) * yv i = ∑ j ∈ modes n, A i j := by
    have hFn : F i ∈ space n := space_mono (mem_modes.mp hi) (hF i)
    have eq := congrFun (synth_coefficient hFn) (chart c p)
    rw [← eq]
    simp only [synth, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, A, yv]
  unfold diagonal
  rw [spin_sum _ _ _ (fun i => show Smooth (Yhat i * Yhat i) from
    (smooth_Yhat i).mul (smooth_Yhat i))]
  calc
    _ = ∑ i ∈ modes n, ((∑ j ∈ modes n, A i j) + (∑ j ∈ modes n, A i j)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [spin_mul _ _ (smooth_Yhat i) (smooth_Yhat i), eF, ← e i hi]
      unfold yv
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib]
      nth_rw 1 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold A
      linear_combination yv i * yv j * skew i j


theorem G_diagonal (n : ℕ) (f : Sphere → ℝ) (c : Bool) (p : Plane) :
    G (diagonal n) f c p = 0 := by
  rw [← spin_pair, rotation_xy.spin_diagonal, rotation_xz.spin_diagonal,
    rotation_yz.spin_diagonal]
  ring

theorem coefficient_diagonal (n : ℕ) (i : Mode) :
    coefficient (diagonal n) i = coefficient (fun _ => ∑ _i ∈ modes n, (1 : ℝ)) i := by
  rw [coefficient_const]
  split
  next h =>
    obtain ⟨l,m⟩ := i
    change l = 0 at h
    subst l
    have e : m = 0 := by ext; omega
    subst m
    rw [coefficient, Yhat_zero, diagonal, pairing_sum (smooth_const 1) _
      (fun i => show Smooth (Yhat i * Yhat i) from (smooth_Yhat i).mul (smooth_Yhat i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := pairing_Yhat i i
    simpa only [pairing, Pi.mul_apply, one_mul, ↓reduceIte] using h
  next h =>
    have he := green (smooth_mem (diagonal_mem n)) (smooth_Yhat i)
      ((smooth_Yhat i).scale (-eigen i)) (lap_Yhat i true)
    simp only [G_diagonal, zero_mul, integral_zero, neg_zero, zero_div, pairing_scale] at he
    have hi : 0 < eigen i := by
      have hl : 0 < (i.1:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      unfold eigen
      positivity
    rw [coefficient,pairing_comm]
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hi.ne')

theorem diagonal_eq (n : ℕ) (s : Sphere) :
    ∑ i ∈ modes n, (Yhat i s)^2 = ∑ _i ∈ modes n, (1:ℝ) := by
  have ec : (fun _ : Sphere => ∑ _i ∈ modes n, (1:ℝ)) ∈ space (n+n) := by
    rw [show (fun _ : Sphere => ∑ _i ∈ modes n, (1:ℝ)) =
      (∑ _i ∈ modes n, (1:ℝ)) • (1 : Sphere → ℝ) by ext; simp]
    exact (space _).smul_mem _ (one_mem _)
  have e := congrArg (synth (n+n)) (funext (coefficient_diagonal n))
  rw [synth_coefficient (diagonal_mem n), synth_coefficient ec] at e
  simpa only [diagonal, Finset.sum_apply, Pi.mul_apply, sq] using congrFun e s

theorem addition_diagonal (n : ℕ) (s : Sphere) :
    ∑ j : Fin (2*n+1), (Yhat ⟨n,j⟩ s)^2 = 2 * (n:ℝ) + 1 := by
  have e (k) := diagonal_eq k s
  simp only [modes, Finset.sum_sigma] at e
  cases n with
  | zero => simp
  | succ n =>
    have e' := e (n+1)
    rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ (n+1), e n] at e'
    simpa using add_left_cancel e'

end ProofAtlas.Nirenberg.Harmonic
