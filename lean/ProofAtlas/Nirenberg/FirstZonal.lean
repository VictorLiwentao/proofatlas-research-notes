module

public import ProofAtlas.Nirenberg.Inversion
public import ProofAtlas.Nirenberg.FirstPolynomial
public import ProofAtlas.Nirenberg.LogEnergy

/-!
# Exact zonal penalty for the first matrix

An arbitrary linear harmonic y satisfies Δy = −2y and |∇y|² = s − y².
These identities determine its spherical moments, even for the zero
harmonic. Invert 1 − Δ on quartics in y and compute the H⁻¹ norm by
pairing the residual with its inverse.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.First
open Harmonic Surface

variable {y : Sphere → ℝ} {s : ℝ}

private theorem smooth_powers (hy : Smooth y) (n : ℕ) : Smooth (fun x => y x ^ n) := by
  induction n with
  | zero => simpa using (smooth_const 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hy

private theorem grad_power (hy : Smooth y)
    (hg : ∀ c p, G y y c p = s - y (chart c p)^2) (n : ℕ) (c : Bool) (p : Plane) :
    G y (fun x => y x ^ (n+1)) c p =
      (n+1 : ℝ) * y (chart c p)^n * (s-y (chart c p)^2) := by
  induction n with
  | zero => simp [hg]
  | succ n ih =>
    simp only [pow_succ _ (n+1)]
    rw [G_mul _ (smooth_powers hy _) hy, ih, hg, pow_succ, Nat.cast_succ]
    ring

private theorem zonal_mean (hy : Smooth y)
    (hl : ∀ c p, L y c p = -2*y (chart c p)) : average y = 0 := by
  have h := green (smooth_const 1) hy (hy.scale (-2)) (hl true)
  rw [pairing_scale, pairing_const] at h
  simp at h
  linarith

private theorem moment_step (hy : Smooth y) (hl : ∀ c p, L y c p = -2*y (chart c p))
    (hg : ∀ c p, G y y c p = s - y (chart c p)^2) (n : ℕ) :
    average (fun x => y x^(n+2)) =
      ((n:ℝ)+1)*s * average (fun x => y x^n) / ((n:ℝ)+3) := by
  let f := fun x => (((n:ℝ)+1)*s) * y x ^ n + (-((n:ℝ)+1)) * y x ^ (n+2)
  have e : average f = 2 * average (fun x => y x^(n+2)) := by
    have h := green (smooth_powers hy (n+1)) hy (hy.scale (-2)) (hl true)
    rw [pairing_scale] at h
    have he (p : Plane) : G (fun x => y x^(n+1)) y true p = f (chart true p) := by
      rw [G_comm,grad_power hy hg]
      unfold f
      ring
    simp_rw [he] at h
    rw [neg_div] at h
    change -2 * average (fun x => y x^(n+1)*y x) = -average f at h
    simpa only [pow_succ _ (n+1)] using (show average f =
      2 * average (fun x => y x^(n+1)*y x) by linarith)
  unfold f at e
  rw [average_add ((smooth_powers hy _).scale _) ((smooth_powers hy _).scale _),
    average_scale, average_scale] at e
  rw [eq_div_iff (by positivity)]
  linarith

private def meanPower (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => ((n:ℝ)+1)*s*meanPower s n / ((n:ℝ)+3)

private theorem power_mean (hy : Smooth y) (hl : ∀ c p, L y c p = -2*y (chart c p))
    (hg : ∀ c p, G y y c p = s - y (chart c p)^2) (n : ℕ) :
    average (fun x => y x^n) = meanPower s n := by
  match n with
  | 0 => simp [average_one,meanPower]
  | 1 => simp [zonal_mean hy hl,meanPower]
  | n+2 => rw [moment_step hy hl hg, power_mean hy hl hg n,meanPower]
termination_by n

private def quartic (y : Sphere → ℝ) (a b c d e : ℝ) (x : Sphere) : ℝ :=
  a * y x^0 + b * y x^1 + c * y x^2 + d * y x^3 + e * y x^4

private theorem quartic_smooth (hy : Smooth y) (a b c d e : ℝ) :
    Smooth (quartic y a b c d e) :=
  (((((smooth_powers hy 0).scale a).add ((smooth_powers hy 1).scale b)).add
    ((smooth_powers hy 2).scale c)).add ((smooth_powers hy 3).scale d)).add
    ((smooth_powers hy 4).scale e)

private theorem quartic_paired (hy : Smooth y) {f : Sphere → ℝ} (hf : Smooth f)
    (a b c d e : ℝ) :
    pairing (quartic y a b c d e) f =
      a * pairing (fun x => y x^0) f + b * pairing (fun x => y x^1) f +
      c * pairing (fun x => y x^2) f + d * pairing (fun x => y x^3) f +
      e * pairing (fun x => y x^4) f := by
  have h := ((smooth_powers hy 0).scale a).add ((smooth_powers hy 1).scale b)
  have hc := (smooth_powers hy 2).scale c
  have hd := (smooth_powers hy 3).scale d
  have he := (smooth_powers hy 4).scale e
  have split {u v : Sphere → ℝ} (hu : Smooth u) (hv : Smooth v) :
      pairing f (fun x => u x + v x) = pairing f u + pairing f v := pairing_add hf hu hv
  unfold quartic
  rw [pairing_comm, split ((h.add hc).add hd) he, split (h.add hc) hd,
    split h hc, split ((smooth_powers hy 0).scale a) ((smooth_powers hy 1).scale b)]
  simp only [pairing_scale]
  simp only [pairing_comm f]

private theorem power_paired (hy : Smooth y) (hl : ∀ c p, L y c p = -2*y (chart c p))
    (hg : ∀ c p, G y y c p = s - y (chart c p)^2)
    (a b c d e : ℝ) (n : ℕ) :
    pairing (fun x => y x^n) (quartic y a b c d e) =
      a * meanPower s (0+n) + b * meanPower s (1+n) + c * meanPower s (2+n) +
      d * meanPower s (3+n) + e * meanPower s (4+n) := by
  rw [pairing_comm, quartic_paired hy (smooth_powers hy _)]
  simp only [pairing, ← pow_add, power_mean hy hl hg]

private theorem quartic_lap (hy : Smooth y) (hl : ∀ c p, L y c p = -2*y (chart c p))
    (hg : ∀ c p, G y y c p = s - y (chart c p)^2)
    (a b c d e : ℝ) (j : Bool) (p : Plane) :
    L (quartic y a b c d e) j p =
      quartic y (2*s*c) (6*s*d-2*b) (12*s*e-6*c) (-12*d) (-20*e) (chart j p) := by
  have h := ((smooth_powers hy 0).scale a).add ((smooth_powers hy 1).scale b)
  have hc := (smooth_powers hy 2).scale c
  have hd := (smooth_powers hy 3).scale d
  have he := (smooth_powers hy 4).scale e
  have step (n : ℕ) :
      L (fun x => y x^(n+2)) j p =
        L (fun x => y x^(n+1)) j p * y (chart j p) +
        2*((n+1:ℝ)*y (chart j p)^n*(s-y (chart j p)^2)) +
        y (chart j p)^(n+1)*(-2*y (chart j p)) := by
    simp only [pow_succ _ (n+1)]
    rw [L_mul (smooth_powers hy _) hy, G_comm, grad_power hy hg, hl]
  unfold quartic
  rw [L_add ((h.add hc).add hd) he, L_add (h.add hc) hd, L_add h hc,
    L_add ((smooth_powers hy 0).scale a) ((smooth_powers hy 1).scale b),
    L_scale _ (smooth_powers hy _), L_scale _ (smooth_powers hy _),
    L_scale _ (smooth_powers hy _), L_scale _ (smooth_powers hy _),
    L_scale _ (smooth_powers hy _), step 2, step 1, step 0]
  have h1 : L (fun x => y x^(0+1)) j p = -2*y (chart j p) := by
    simpa using hl j p
  rw [h1]
  simp only [pow_zero,pow_one,L_const,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  ring

private theorem dual_inverse {f : Sphere → ℝ} (hf : Smooth f) (hy : Smooth y)
    (he : f = y - lapSphere y) : dualSq (coefficient f) = pairing f y := by
  rw [parseval_product hf hy, dualSq, pair]
  refine tsum_congr fun i => ?_
  have h : coefficient f i = weight i * coefficient y i := by
    rw [he, coefficient_sub hy (smooth_lapSphere hy), lapSphere_coeff hy, Pi.sub_apply,
      lapCoeffs, weight]
    ring
  rw [h]
  have hp := weight_pos i
  field_simp

private theorem quartic_product (hy : Smooth y) (hl : ∀ c p, L y c p = -2*y (chart c p))
    (hg : ∀ c p, G y y c p = s - y (chart c p)^2)
    (a b c d e u v w r t : ℝ) :
    pairing (quartic y a b c d e) (quartic y u v w r t) =
      a*u + (a*w+b*v+c*u)*s/3 + (a*t+b*r+c*w+d*v+e*u)*s^2/5 +
      (c*t+d*r+e*w)*s^3/7 + e*t*s^4/9 := by
  rw [quartic_paired hy (quartic_smooth hy _ _ _ _ _)]
  simp only [power_paired hy hl hg]
  norm_num [meanPower]
  ring

/-- Exact geometric penalty for a quadratic profile a²+(b+y)². The
linear harmonic y may be identically zero. -/
theorem zonal_energy (a b s : ℝ) (y : Sphere → ℝ) (hy : Smooth y)
    (hl : ∀ c p, L y c p = -2*y (chart c p))
    (hg : ∀ c p, G y y c p = s - y (chart c p)^2) :
    dualSq (coefficient (fun x => spot a b s (y x))) = penalty a b s := by
  let A := a^4 + 2*a^2*b^2 + 2*a^2*s + b^4 - 2*b^2*s
  let B := -4*b*s
  let C := -4*a^2 - 4*b^2 - 2*s
  let D := -4*b
  let E := (-1 : ℝ)
  have hspot : (fun x => spot a b s (y x)) = quartic y A B C D E := by
    funext x
    unfold spot quartic A B C D E
    ring
  let t := E / 21
  let r := D / 13
  let w := (C + 12*s*t) / 7
  let v := (B + 6*s*r) / 3
  let u := A + 2*s*w
  have hi := quartic_smooth hy u v w r t
  have he : quartic y A B C D E = quartic y u v w r t - lapSphere (quartic y u v w r t) := by
    funext x
    obtain ⟨j,p,rfl⟩ := chart_covers x
    rw [Pi.sub_apply, ← isLap hi, quartic_lap hy hl hg]
    unfold quartic u v w r t
    ring
  rw [hspot,dual_inverse (quartic_smooth hy _ _ _ _ _) hi he,
    quartic_product hy hl hg]
  unfold penalty u v w r t A B C D E
  ring

end ProofAtlas.Nirenberg.Spectral.First
