module

public import ProofAtlas.Nirenberg.UniformSynthesis

/-! # Recovering coordinate derivatives from the rotations

On each stereographic chart the two partial derivatives are smooth
linear combinations of the three rotations. The coefficients below
are computed directly from the round metric.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Sobolev

open Filter Topology

variable {f g u v : Sphere → ℝ} {n m : ℕ}

def frame (u v : Sphere → ℝ) (c a : Bool) (p : Plane) : ℝ :=
  D a (x ∘ chart c) p * spin u v x c p +
  D a (y ∘ chart c) p * spin u v y c p +
  D a (z ∘ chart c) p * spin u v z c p

private theorem reg_term (c a : Bool) (h : Derived u v n f) :
    Reg m (fun p => D a (f ∘ chart c) p * spin u v f c p) := by
  obtain ⟨hf, g, hg, he⟩ := h
  simp_rw [he]
  exact (((smooth_mem hf).reg c (m+1)).deriv (Nat.lt_succ_self _) a).mul
    ((smooth_mem hg).reg c m)

theorem reg_frame (hr : Rotation u v) (c a : Bool) (m : ℕ) : Reg m (frame u v c a) :=
  ((reg_term c a hr.dx).add (reg_term c a hr.dy)).add (reg_term c a hr.dz)

private theorem D_gradient (f : Sphere → ℝ) (c a : Bool) (p : Plane) :
    D a (f ∘ chart c) p = D a (x ∘ chart c) p * G x f c p +
      D a (y ∘ chart c) p * G y f c p + D a (z ∘ chart c) p * G z f c p := by
  calc
    _ = den p ^ 2 / 4 * (induced c a true p * D true (f ∘ chart c) p +
        induced c a false p * D false (f ∘ chart c) p) := by
      have := den_pos p
      cases a <;> simp [round_metric] <;> field_simp
    _ = _ := by
      unfold induced G gradPair
      ring!

theorem D_frame (hf : f ∈ space n) (c a : Bool) (p : Plane) :
    D a (f ∘ chart c) p =
      frame x y c a p * rot x y f (chart c p) +
      frame x z c a p * rot x z f (chart c p) +
      frame y z c a p * rot y z f (chart c p) := by
  rw [D_gradient, ← spin_pair, ← spin_pair, ← spin_pair,
    ← (rot_rep rotation_xy hf).2 c p, ← (rot_rep rotation_xz hf).2 c p,
    ← (rot_rep rotation_yz hf).2 c p]
  unfold frame
  ring

theorem rot_sub (u v : Sphere → ℝ) (hf : Smooth f) (hg : Smooth g) :
    rot u v (f - g) = rot u v f - rot u v g := by
  have hs : Smooth (f - g) := hf.sub hg
  ext s
  have h := spin_add u v hs hg (chart_covers s).choose (chart_covers s).choose_spec.choose
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

structure AllCauchy (U : ℕ → Sphere → ℝ) : Prop where
  mem : ∀ n, U n ∈ space n
  cauchy : ∀ k, CauchyAt k U

namespace AllCauchy

variable {U : ℕ → Sphere → ℝ} (h : AllCauchy U)
include h

theorem limit : ∃ f : Sphere → ℝ, Continuous f ∧ TendstoUniformly U f atTop :=
  (h.cauchy 2).uniform h.mem

private theorem rotated (hr : Rotation u v)
    (hrot : ∀ {n : ℕ} {g : Sphere → ℝ}, g ∈ space n → ∀ k,
      normSq k n (rot u v g) ≤ normSq (k+1) n g) :
    AllCauchy (fun j => rot u v (U j)) := by
  refine ⟨fun j => (rot_rep hr (h.mem j)).1, ?_⟩
  intro k ε hε
  filter_upwards [h.cauchy (k+1) ε hε] with n hn m hnm
  rw [← rot_sub u v (smooth_mem (h.mem m)) (smooth_mem (h.mem n))]
  exact (hrot ((space m).sub_mem (h.mem m) (space_mono hnm (h.mem n))) k).trans_lt (hn m hnm)

theorem xy : AllCauchy (fun j => rot x y (U j)) :=
  h.rotated rotation_xy (fun hf k => (rot_le hf k).1)

theorem xz : AllCauchy (fun j => rot x z (U j)) :=
  h.rotated rotation_xz (fun hf k => (rot_le hf k).2.1)

theorem yz : AllCauchy (fun j => rot y z (U j)) :=
  h.rotated rotation_yz (fun hf k => (rot_le hf k).2.2)

end AllCauchy

end ProofAtlas.Nirenberg.Harmonic.Sobolev
