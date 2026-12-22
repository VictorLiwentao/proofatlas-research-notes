module

public import ProofAtlas.Nirenberg.GradientBound

/-! # Chain rule and norm estimate for the positive square-root profile -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic

open Surface MeasureTheory

variable {u w : Sphere → ℝ} {a : ℝ}

private theorem D_root (hu : Smooth u) (hw : Smooth w) (he : profile a w = reciprocal u)
    (hp : ∀ s, 0 < w s) (c i : Bool) (p : Plane) :
    D i (w ∘ chart c) p =
      -(reciprocal u (chart c p) / (2*w (chart c p))) * D i (u ∘ chart c) p := by
  have he' : reciprocal u ∘ chart c =
      (fun q => a^2 + ((w ∘ chart c) q * (w ∘ chart c) q)) := by
    rw [← he]
    ext
    simp [profile,sq]
  have hd := congrFun (D_reciprocal hu c i) p
  rw [he', (Reg.const 0 _).D_add ((hw.reg c 0).mul (hw.reg c 0)),
    (hw.reg c 0).D_mul (hw.reg c 0)] at hd
  simp only [D, deriv_const', Function.comp_apply, zero_add] at hd
  have hw' := hp (chart c p)
  field_simp
  simp only [D, Function.comp_apply]
  linarith

theorem profile_chain (hu : Smooth u) (hw : Smooth w) (he : profile a w = reciprocal u)
    (hp : ∀ s, 0 < w s) (s : Sphere) :
    let v := reciprocal u s
    let A := v / (2*w s)
    w s - lapSphere w s =
      w s + A * lapSphere u s + A * (v / (2 * (w s)^2) - 1) * gradLengthSq u s := by
  obtain ⟨c,p,rfl⟩ := chart_covers s
  intro v A
  have hg : G w w c p = A^2 * G u u c p := by
    unfold G gradPair
    rw [D_root hu hw he hp, D_root hu hw he hp]
    unfold A v
    ring
  have hv : L (reciprocal u) c p = v * (G u u c p - L u c p) := by
    unfold L lap G gradPair
    rw [D2_reciprocal hu, D2_reciprocal hu]
    unfold v
    ring
  have hq : reciprocal u = fun s => a^2 + w s * w s := by
    rw [← he]
    ext
    simp [profile,sq]
  rw [hq, L_add (smooth_const _) (hw.mul hw), L_const, zero_add, L_mul hw hw, hg,
    isLap hw, isLap hu] at hv
  rw [gradLengthSq_eq hu]
  have hw' := hp (chart c p)
  unfold A at *
  field_simp at hv ⊢
  linarith

private theorem three_square (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  linarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]

private theorem pairing_bound_three {f g h : Sphere → ℝ} {A B C : ℝ}
    (hf : Smooth f) (hg : Smooth g) (hh : Smooth h)
    (hp : ∀ s, (f s)^2 ≤ 3 * (A + B * (g s)^2 + C * (h s)^2)) :
    pairing f f ≤ 3 * (A + B * pairing g g + C * pairing h h) := by
  let U := fun s => A + B * (g s * g s) + C * (h s * h s)
  have hs := ((smooth_const A).add ((hg.mul hg).scale B)).add ((hh.mul hh).scale C)
  have hu : Smooth U := hs
  calc
    _ ≤ average (fun s => 3 * U s) := by
      unfold pairing Surface.average
      apply div_le_div_of_nonneg_right _ total_pos.le
      refine integral_mono (surface_integrable (hf.mul hf)) (surface_integrable (hu.scale _)) ?_
      intro q
      have ht : f (chart true q) * f (chart true q) ≤ 3 * U (chart true q) := by
        simpa only [sq,U] using hp (chart true q)
      exact mul_le_mul_of_nonneg_right ht (area_pos _).le
    _ = _ := by
      rw [average_scale, average_add ((smooth_const A).add ((hg.mul hg).scale B)) ((hh.mul hh).scale C),
        average_add (smooth_const A) ((hg.mul hg).scale B), Surface.average_const, average_scale, average_scale]
      rfl

theorem profile_norm_bound (hu : Smooth u) (hw : Smooth w) (he : profile a w = reciprocal u)
    (hp : ∀ s, 0 < w s) {E S : ℝ} (hE : ∀ s, reciprocal u s ≤ E)
    (hS : ∀ s, (w s)⁻¹ ≤ S) (hS' : ∀ s, 1/(w s)^2 ≤ S) :
    let A := E*S/2
    pairing (w - lapSphere w) (w - lapSphere w) ≤
      3 * (E + A^2 * pairing (lapSphere u) (lapSphere u) +
        (A*(A+1))^2 * pairing (gradLengthSq u) (gradLengthSq u)) := by
  intro A
  apply pairing_bound_three (hw.sub (smooth_lapSphere hw)) (smooth_lapSphere hu)
    (smooth_gradLengthSq hu)
  intro s
  let v := reciprocal u s
  let r := v / (2*w s)
  let q := v / (2*(w s)^2)
  have hv : 0 < v := Real.exp_pos _
  have hEp := hv.trans_le (hE s)
  have hw' := hp s
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hrA : r ≤ A := by
    change v / (2*w s) ≤ E*S/2
    rw [show v / (2*w s) = v * (w s)⁻¹ / 2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul (hE s) (hS s) (by positivity) hEp.le)
      (by norm_num)
  have hqA : q ≤ A := by
    have h := mul_le_mul (hE s) (hS' s) (by positivity) hEp.le
    change v / (2*(w s)^2) ≤ E*S/2
    rw [show v / (2*(w s)^2) = v * (1/(w s)^2) / 2 by ring]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hq' : |q - 1| ≤ A + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hwE : (w s)^2 ≤ E := by
    have hv' := hE s
    rw [← he, profile] at hv'
    linarith [sq_nonneg a]
  rw [profile_chain hu hw he hp]
  refine (three_square _ _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hwE ?_) ?_) (by norm_num))
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrA _) (sq_nonneg _)
  · rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change (r * (q - 1))^2 ≤ _
    rw [sq_le_sq, abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul hrA hq' (abs_nonneg _) (hr.trans hrA)).trans (le_abs_self _)

end ProofAtlas.Nirenberg.Harmonic
