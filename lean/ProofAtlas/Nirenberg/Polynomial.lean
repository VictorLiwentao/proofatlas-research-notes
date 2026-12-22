module

public import ProofAtlas.Nirenberg.Cutoff

/-!
# The Laplacian and curvature preserve the required finite supports

For a spherical polynomial v the Laplacian has the same degree bound as v.
The product rule writes the polynomial curvature entirely in terms of v,
the Laplacian of v and the Laplacian of its square.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic

theorem smooth_mem {f : Sphere → ℝ} {n : ℕ} (hf : f ∈ space n) : Smooth f := by
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    exact smooth_Y _
  | zero => exact smooth_const _
  | add f g _ _ hf hg => exact hf.add hg
  | smul r f _ hf => exact hf.scale r

def IsLap (f h : Sphere → ℝ) : Prop :=
  ∀ c p, L f c p = h (chart c p)

theorem IsLap.unique {f h k : Sphere → ℝ} (hh : IsLap f h) (hk : IsLap f k) : h = k := by
  ext s
  obtain ⟨c,p,rfl⟩ := chart_covers s
  exact (hh c p).symm.trans (hk c p)

theorem lap_mem {f : Sphere → ℝ} {n : ℕ} (hf : f ∈ space n) :
    ∃ h ∈ space n, IsLap f h := by
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨-eigen i • Y i, (space n).smul_mem _ (Y_mem _ (mem_modes.mp i.property)), lap_Y i⟩
  | zero => exact ⟨0,(space n).zero_mem, L_const 0⟩
  | add f g hf hg hf' hg' =>
    obtain ⟨u,hu,he⟩ := hf'
    obtain ⟨v,hv,he'⟩ := hg'
    exact ⟨u+v, (space n).add_mem hu hv, fun c p =>
      (L_add (smooth_mem (n:=n) hf) (smooth_mem (n:=n) hg) c p).trans
        (congrArg₂ (· + ·) (he c p) (he' c p))⟩
  | smul r f hf hf' =>
    obtain ⟨u,hu,he⟩ := hf'
    exact ⟨r • u,(space n).smul_mem r hu, fun c p =>
      (L_scale r (smooth_mem (n:=n) hf) c p).trans (congrArg (r * ·) (he c p))⟩

theorem Q_lap {v : Sphere → ℝ} (hv : Smooth v) (c : Bool) (p : Plane) :
    Q (v ∘ chart c) p = v (chart c p)^2 + 2 * v (chart c p) * L v c p -
      L (fun s => v s * v s) c p / 2 := by
  rw [Q_divergence hv, L_mul hv hv]
  ring

theorem Q_mem {v : Sphere → ℝ} {n : ℕ} (hv : v ∈ space n) :
    ∃ K ∈ space (2*n), ∀ c p, Q (v ∘ chart c) p = K (chart c p) := by
  obtain ⟨h,hh,he⟩ := lap_mem hv
  obtain ⟨k,hk,he'⟩ := lap_mem (mul_mem hv hv)
  rw [two_mul]
  refine ⟨v*v + (2:ℝ) • (v*h) - (1/2:ℝ) • k, (space _).sub_mem
    ((space _).add_mem (mul_mem hv hv) ((space _).smul_mem _ (mul_mem hv hh)))
    ((space _).smul_mem _ hk), ?_⟩
  intro c p
  rw [Q_lap (smooth_mem hv), he]
  change _ + _ - L (v*v) c p / 2 = _
  rw [he']
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

theorem R_mem {w : Sphere → ℝ} {n : ℕ} (hw : w ∈ space n) (a : ℝ) :
    ∃ K ∈ space (4*n), ∀ c p, R a w c p = K (chart c p) := by
  rw [show 4*n = 2*(2*n) by omega]
  exact Q_mem (profile_mem a hw)

end ProofAtlas.Nirenberg.Harmonic
