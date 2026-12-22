module

public import ProofAtlas.Nirenberg.Bessel

/-! # The infinitesimal rotations act on each space of spherical polynomials -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic

open Surface MeasureTheory

def spin (u v f : Sphere → ℝ) (c : Bool) (p : Plane) : ℝ :=
  u (chart c p) * G v f c p - v (chart c p) * G u f c p

def Derived (u v : Sphere → ℝ) (n : ℕ) (f : Sphere → ℝ) : Prop :=
  f ∈ space n ∧ ∃ g ∈ space n, ∀ c p, spin u v f c p = g (chart c p)

structure Rotation (u v : Sphere → ℝ) : Prop where
  left : Smooth u
  right : Smooth v
  lapl : ∀ p, L u true p = -2 * u (chart true p)
  lapr : ∀ p, L v true p = -2 * v (chart true p)
  dx : Derived u v 1 x
  dy : Derived u v 1 y
  dz : Derived u v 1 z

variable {u v f g : Sphere → ℝ} {n m : ℕ}

theorem spin_mul (u v : Sphere → ℝ) (hf : Smooth f) (hg : Smooth g) (c : Bool) (p : Plane) :
    spin u v (f * g) c p = spin u v f c p * g (chart c p) + f (chart c p) * spin u v g c p := by
  change spin u v (fun s => f s * g s) c p = _
  unfold spin
  rw [G_mul v hf hg, G_mul u hf hg]
  ring

theorem spin_add (u v : Sphere → ℝ) (hf : Smooth f) (hg : Smooth g) (c : Bool) (p : Plane) :
    spin u v (f + g) c p = spin u v f c p + spin u v g c p := by
  change spin u v (fun s => f s + g s) c p = _
  unfold spin
  rw [G_add v hf hg, G_add u hf hg]
  ring

theorem Derived.up (h : Derived u v n f) (h' : n ≤ m) : Derived u v m f := by
  obtain ⟨hf,g,hg,e⟩ := h
  exact ⟨space_mono h' hf,g,space_mono h' hg,e⟩

theorem Derived.zero (u v : Sphere → ℝ) (n : ℕ) : Derived u v n 0 := by
  refine ⟨Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
  intro c p
  change spin u v (fun _ => 0) c p = 0
  simp [spin]

theorem Derived.one (u v : Sphere → ℝ) (n : ℕ) : Derived u v n 1 := by
  refine ⟨one_mem _, 0, Submodule.zero_mem _, ?_⟩
  intro c p
  change spin u v (fun _ => 1) c p = 0
  simp [spin]

theorem Derived.mul (h : Derived u v n f) (h' : Derived u v m g) :
    Derived u v (n + m) (f * g) := by
  obtain ⟨hf,F,hF,eF⟩ := h
  obtain ⟨hg,H,hH,eH⟩ := h'
  exact ⟨mul_mem hf hg,F*g+f*H,(space _).add_mem (mul_mem hF hg) (mul_mem hf hH),
    fun c p => by rw [spin_mul _ _ (smooth_mem hf) (smooth_mem hg), eF, eH]; rfl⟩

theorem Derived.add (h : Derived u v n f) (h' : Derived u v n g) :
    Derived u v n (f + g) := by
  obtain ⟨hf,F,hF,eF⟩ := h
  obtain ⟨hg,H,hH,eH⟩ := h'
  exact ⟨(space _).add_mem hf hg,F+H,(space _).add_mem hF hH,
    fun c p => by rw [spin_add _ _ (smooth_mem hf) (smooth_mem hg), eF, eH]; rfl⟩

theorem Derived.scale (r : ℝ) (h : Derived u v n f) : Derived u v n (r • f) := by
  obtain ⟨hf,F,hF,eF⟩ := h
  refine ⟨(space _).smul_mem _ hf,r • F,(space _).smul_mem _ hF, ?_⟩
  intro c p
  change spin u v (fun s => r * f s) c p = r * F (chart c p)
  rw [← eF]
  unfold spin
  rw [G_scale v r (smooth_mem hf), G_scale u r (smooth_mem hf)]
  ring

theorem Derived.sub (h : Derived u v n f) (h' : Derived u v n g) :
    Derived u v n (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (h'.scale (-1))

theorem Rotation.sector (h : Rotation u v) (m : ℕ) :
    Derived u v m (sectorPart m true) ∧ Derived u v m (sectorPart m false) := by
  induction m with
  | zero => exact ⟨Derived.one _ _ _, Derived.zero _ _ _⟩
  | succ m ih =>
    rw [re_next, im_next]
    exact ⟨((h.dx.mul ih.1).sub (h.dy.mul ih.2)).up (by omega),
      ((h.dy.mul ih.1).add (h.dx.mul ih.2)).up (by omega)⟩

theorem Rotation.level (h : Rotation u v) (m : ℕ) (b : Bool) (j : ℕ) :
    Derived u v (m+j) (tower m b j).F ∧ Derived u v (m+j) (tower m b j).W := by
  induction j with
  | zero =>
    refine ⟨?_,Derived.zero _ _ _⟩
    cases b
    · exact (h.sector m).2
    · exact (h.sector m).1
  | succ j ih =>
    rw [towerF, towerW]
    exact ⟨((h.dz.mul ih.1).up (by omega)).sub ((ih.2.scale _).up (by omega)),
      (ih.1.scale _).up (by omega)⟩

theorem Rotation.derived (h : Rotation u v) (hf : f ∈ space n) : Derived u v n f := by
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem f hmem =>
    obtain ⟨i,rfl⟩ := hmem
    obtain ⟨m,b,j,he,hy⟩ := Y_tower i
    dsimp only
    rw [hy]
    exact (h.level m b j).1.up (he.le.trans (mem_modes.mp i.property))
  | zero => exact Derived.zero _ _ _
  | add f g _ _ hf hg => exact hf.add hg
  | smul r f _ hf => exact hf.scale r


private theorem x1 : x ∈ space 1 := by
  have h := sectorPart_mem (0+1) true
  rw [re_next] at h
  change x * 1 - y * 0 ∈ _ at h
  simpa using h

private theorem y1 : y ∈ space 1 := by
  have h := sectorPart_mem (0+1) false
  rw [im_next] at h
  change y * 1 + x * 0 ∈ _ at h
  simpa using h

private theorem z1 : z ∈ space 1 := by
  simpa using mul_z (one_mem 0)

theorem rotation_xy : Rotation x y :=
  ⟨smooth_x,smooth_y,L_x true,L_y true,
    ⟨x1,-y,(space _).neg_mem y1,az_x⟩,⟨y1,x,x1,az_y⟩,⟨z1,0,Submodule.zero_mem _,az_z⟩⟩

theorem rotation_xz : Rotation x z := by
  refine ⟨smooth_x,smooth_z,L_x true,L_z true,
    ⟨x1,-z,(space _).neg_mem z1,?_⟩,⟨y1,0,Submodule.zero_mem _,?_⟩,⟨z1,x,x1,?_⟩⟩
  · intro c p
    simp only [spin,G_zx,G_xx,Pi.neg_apply]; ring
  · intro c p
    simp only [spin,G_zy,G_xy,Pi.zero_apply]; ring
  · intro c p
    rw [spin,G_comm x z,G_zx,G_zz]; ring

theorem rotation_yz : Rotation y z := by
  refine ⟨smooth_y,smooth_z,L_y true,L_z true,
    ⟨x1,0,Submodule.zero_mem _,?_⟩,⟨y1,-z,(space _).neg_mem z1,?_⟩,⟨z1,y,y1,?_⟩⟩
  · intro c p
    simp only [spin,G_zx,G_yx,Pi.zero_apply]; ring
  · intro c p
    simp only [spin,G_zy,G_yy,Pi.neg_apply]; ring
  · intro c p
    rw [spin,G_comm y z,G_zy,G_zz]; ring

theorem Rotation.average_spin (h : Rotation u v) (hf : Smooth f)
    (he : ∀ p, spin u v f true p = g (chart true p)) : Surface.average g = 0 := by
  have hx := green (h.right.mul hf) h.left (h.left.scale (-2)) h.lapl
  have hy := green (h.left.mul hf) h.right (h.right.scale (-2)) h.lapr
  have heq :
      pairing (fun s => v s * f s) (fun s => -2 * u s) =
      pairing (fun s => u s * f s) (fun s => -2 * v s) := by
    unfold pairing
    congr 1
    funext s
    ring
  rw [hx, hy] at heq
  have hei : (fun p => g (chart true p) * area p) =
      (fun p => G (fun s => u s * f s) v true p * area p -
       G (fun s => v s * f s) u true p * area p) := by
    funext p
    rw [← he, spin, G_comm _ v, G_comm _ u, G_mul v h.left hf,
      G_mul u h.right hf, G_comm u v]
    ring
  unfold Surface.average
  rw [hei, integral_sub (integrable_gradPair (h.left.mul hf) h.right)
    (integrable_gradPair (h.right.mul hf) h.left)]
  rw [sub_div]
  simp only [neg_div] at heq
  linarith

theorem Rotation.skew (h : Rotation u v) (hf : Smooth f) (hg : Smooth g)
    {a b : Sphere → ℝ} (ha : Smooth a) (hb : Smooth b)
    (ef : ∀ p, spin u v f true p = a (chart true p))
    (eg : ∀ p, spin u v g true p = b (chart true p)) :
    pairing a g + pairing f b = 0 := by
  unfold pairing
  rw [← average_add (ha.mul hg) (hf.mul hb)]
  exact h.average_spin (f := f * g) (hf.mul hg) (fun p => by rw [spin_mul _ _ hf hg, ef, eg])

end ProofAtlas.Nirenberg.Harmonic
