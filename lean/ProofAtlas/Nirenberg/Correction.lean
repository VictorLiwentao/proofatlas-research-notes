module

public import ProofAtlas.Nirenberg.Low
public import ProofAtlas.Nirenberg.QuadraticBall

/-!
# Exact finite-dimensional correction of an affine reciprocal profile

The error is a quadratic polynomial in the perturbation. A uniform
one-quarter bound on the ball suffices for exact interpolation by the
contraction argument in QuadraticBall.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Surface

variable {f g A B K : Sphere → ℝ} {n : ℕ}

theorem lap_add (hf : Smooth f) (hg : Smooth g) :
    lapSphere (f+g) = lapSphere f + lapSphere g :=
  (isLap (show Smooth (f+g) from hf.add hg)).unique ((isLap hf).add (isLap hg) hf hg)

theorem lap_sub (hf : Smooth f) (hg : Smooth g) :
    lapSphere (f-g) = lapSphere f - lapSphere g := by
  apply (isLap (show Smooth (f-g) from hf.sub hg)).unique
  intro c p
  rw [Pi.sub_apply, ← isLap hf, ← isLap hg]
  exact L_sub hf hg c p

theorem lap_smul (t : ℝ) (hf : Smooth f) :
    lapSphere (t • f) = t • lapSphere f := by
  apply (isLap (show Smooth (t • f) from hf.scale t)).unique
  intro c p
  rw [Pi.smul_apply, smul_eq_mul, ← isLap hf]
  exact L_scale t hf c p

theorem curvature_chord (hf : Smooth f) (hg : Smooth g) (t : ℝ) :
    curvature (f+t • g) - curvature (f-t • g) =
      t • (curvature (f+g) - curvature (f-g)) := by
  have hx : Smooth (t • g) := hg.scale t
  have hx₁ : Smooth (f+t • g) := hf.add hx
  have hx₂ : Smooth (f-t • g) := hf.sub hx
  have hy₁ : Smooth (f+g) := hf.add hg
  have hy₂ : Smooth (f-g) := hf.sub hg
  have hs : Smooth ((f+g)*(f+g)-(f-g)*(f-g)) :=
    (hy₁.mul hy₁).sub (hy₂.mul hy₂)
  have he : lapSphere ((f+t • g)*(f+t • g)) - lapSphere ((f-t • g)*(f-t • g)) =
      t • (lapSphere ((f+g)*(f+g)) - lapSphere ((f-g)*(f-g))) := by
    rw [← lap_sub (f := (f+t • g)*(f+t • g)) (g := (f-t • g)*(f-t • g))
        (hx₁.mul hx₁) (hx₂.mul hx₂),
      ← lap_sub (f := (f+g)*(f+g)) (g := (f-g)*(f-g)) (hy₁.mul hy₁) (hy₂.mul hy₂),
      ← lap_smul t hs]
    congr 1
    ext s
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold curvature
  rw [lap_add hf hx, lap_sub hf hx, lap_add hf hg, lap_sub hf hg, lap_smul t hg]
  ext s
  have h := congrFun he s
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linarith

def profileError (n : ℕ) (A B K : Sphere → ℝ) (x : Vec n) : Vec n :=
  low n (curvature (A+B*expand x) - K + expand x)

theorem profileError_eq (hA : Smooth A) (hB : Smooth B) (hK : Smooth K) (x : Vec n) :
    profileError n A B K x = low n (curvature (A+B*expand x)) - low n K + x := by
  have hs : Smooth (A+B*expand x) := hA.add (hB.mul (smooth_expand x))
  have ht := smooth_curvature hs
  rw [profileError, low_add (f := curvature (A+B*expand x) - K) (ht.sub hK)
    (smooth_expand x), low_sub ht hK, low_expand]

theorem profile_chord (hA : Smooth A) (hB : Smooth B) (hK : Smooth K) (n : ℕ) :
    Chord (profileError n A B K) := by
  intro x y t
  let f := A + B * expand x
  let g := B * expand y
  have hf : Smooth f := hA.add (hB.mul (smooth_expand x))
  have hg : Smooth g := hB.mul (smooth_expand y)
  have ht : Smooth (t • g) := hg.scale t
  have hc := congrArg (low n) (curvature_chord hf hg t)
  have hx₁ : Smooth (f+t • g) := hf.add ht
  have hx₂ : Smooth (f-t • g) := hf.sub ht
  have hy₁ : Smooth (f+g) := hf.add hg
  have hy₂ : Smooth (f-g) := hf.sub hg
  rw [low_sub (smooth_curvature hx₁) (smooth_curvature hx₂), low_smul,
    low_sub (smooth_curvature hy₁) (smooth_curvature hy₂)] at hc
  unfold f g at hc
  simp only [profileError_eq hA hB hK, expand_add, expand_sub, expand_smul, mul_add, mul_sub,
    mul_smul_comm, ← add_assoc, ← add_sub_assoc]
  rw [smul_sub] at hc
  linear_combination (norm := module) hc

theorem correct (hA : Smooth A) (hB : Smooth B) (hK : Smooth K) {r : ℝ} (hr : 0 < r)
    (he : ∀ f ∈ space n, roundNorm f ≤ r → ‖low n (curvature (A+B*f) - K + f)‖ ≤ r/4) :
    ∃ f ∈ space n, roundNorm f ≤ r ∧
      ∀ i ∈ modes n, coefficient (curvature (A+B*f)) i = coefficient K i := by
  have hb (x : Vec n) (hx : ‖x‖ ≤ r) : ‖profileError n A B K x‖ ≤ r/4 :=
    he _ (expand_mem x) ((roundNorm_expand x).trans_le hx)
  obtain ⟨x,hx,hh⟩ := (profile_chord hA hB hK n).fixed hr hb
  rw [profileError_eq hA hB hK, add_eq_right, sub_eq_zero] at hh
  exact ⟨_,expand_mem x,(roundNorm_expand x).trans_le hx,fun i hi =>
    congrArg (fun z : Vec n => z ⟨i,hi⟩) hh⟩

theorem correct_cost (hA : Smooth A) (hB : Smooth B) (hK : Smooth K) {r b C : ℝ}
    (hr : 0 < r) (hb : 0 < b)
    (he : ∀ f ∈ space n, roundNorm f ≤ r →
      ‖low n (curvature (A+B*f) - K + f)‖ ≤ r/4 ∧
      (∀ s, b ≤ (A+B*f) s) ∧ roundNorm (curvature (A+B*f)) ≤ C) :
    ∃ c ∈ costs K b n, c ≤ C := by
  obtain ⟨f,hf,hr',hm⟩ := correct hA hB hK hr (fun g hg h => (he g hg h).1)
  have ht : Smooth (A+B*f) := hA.add (hB.mul (smooth_mem hf))
  obtain ⟨hl,hc⟩ := (he f hf hr').2
  exact ⟨_, ⟨_,A+B*f,⟨⟨ht,fun s => hb.trans_le (hl s),curvature_chart ht⟩,hl,hm⟩, rfl⟩,hc⟩

end ProofAtlas.Nirenberg.Interpolation
