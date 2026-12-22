module

public import ProofAtlas.Nirenberg.Bessel
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Density of finite spherical harmonics -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg
open Set

theorem continuous_chart (c : Bool) : Continuous (chart c) := by
  have hd : Continuous den := by unfold den; fun_prop
  have hn := fun p => (den_pos p).ne'
  unfold chart
  exact (((continuous_const.mul continuous_fst).div hd hn).prodMk
    (((continuous_const.mul continuous_snd).div hd hn).prodMk
      (continuous_const.mul (continuous_const.sub (continuous_const.div hd hn))))).subtype_mk _

theorem sphere_compact : IsCompact (univ : Set Sphere) := by
  let B := Metric.closedBall (0 : Plane) 1
  have he : (univ : Set Sphere) = (chart true '' B) ∪ (chart false '' B) := by
    refine eq_univ_iff_forall.mpr ?_ |>.symm
    intro s
    obtain ⟨c,p,hp,rfl⟩ := chart_covers_ball s
    have hm : p ∈ B := by simpa [B, Metric.mem_closedBall] using hp
    cases c
    · exact Or.inr ⟨p,hm,rfl⟩
    · exact Or.inl ⟨p,hm,rfl⟩
  rw [he]
  exact ((isCompact_closedBall _ _).image (continuous_chart true)).union
    ((isCompact_closedBall _ _).image (continuous_chart false))

theorem Smooth.continuous {f : Sphere → ℝ} (hf : Smooth f) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  let B := Metric.closedBall (0 : Plane) 1
  let A (c : Bool) := chart c '' (B ∩ (f ∘ chart c) ⁻¹' s)
  have hc (c : Bool) : IsCompact (A c) :=
    ((isCompact_closedBall _ _).inter_right (hs.preimage (hf.reg c 0).cont)).image
      (continuous_chart c)
  have he : f ⁻¹' s = A true ∪ A false := by
    ext q
    constructor
    · intro hq
      obtain ⟨c,p,hp,rfl⟩ := chart_covers_ball q
      have hm : p ∈ B := by simpa [B, Metric.mem_closedBall] using hp
      cases c
      · exact Or.inr ⟨p,⟨hm,hq⟩,rfl⟩
      · exact Or.inl ⟨p,⟨hm,hq⟩,rfl⟩
    · rintro (⟨p,⟨_,h⟩,rfl⟩|⟨p,⟨_,h⟩,rfl⟩) <;> exact h
  rw [he]
  exact ((hc true).union (hc false)).isClosed

namespace Harmonic
open Surface MeasureTheory

def polyAlgebra : Subalgebra ℝ C(Sphere,ℝ) where
  carrier := {f | ∃ n, (f : Sphere → ℝ) ∈ space n}
  zero_mem' := ⟨0,(space 0).zero_mem⟩
  one_mem' := ⟨0,one_mem 0⟩
  add_mem' := by
    rintro f g ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨max m n, (space _).add_mem (space_mono (le_max_left _ _) hm)
      (space_mono (le_max_right _ _) hn)⟩
  mul_mem' := by
    rintro f g ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m+n,mul_mem hm hn⟩
  algebraMap_mem' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨0,(space 0).smul_mem r (one_mem 0)⟩

theorem x_mem : x ∈ space 1 := by
  have h := sectorPart_mem 1 true
  rw [re_next] at h
  change x * 1 - y * 0 ∈ _ at h
  simpa using h

theorem y_mem : y ∈ space 1 := by
  have h := sectorPart_mem 1 false
  rw [im_next] at h
  change y * 1 + x * 0 ∈ _ at h
  simpa using h

theorem z_mem : z ∈ space 1 := by simpa using mul_z (one_mem 0)

theorem poly_separates : polyAlgebra.SeparatesPoints := by
  intro a b h
  have hm {u : Sphere → ℝ} (hu : u ∈ space 1) :
      u ∈ (fun f : C(Sphere, ℝ) => (f : Sphere → ℝ)) '' (polyAlgebra : Set C(Sphere,ℝ)) :=
    ⟨⟨u,(smooth_mem hu).continuous⟩, ⟨1,hu⟩, rfl⟩
  by_cases hx : x a = x b
  · by_cases hy : y a = y b
    · exact ⟨z,hm z_mem, fun hz => h (Subtype.ext (Prod.ext hx (Prod.ext hy hz)))⟩
    · exact ⟨y,hm y_mem,hy⟩
  · exact ⟨x,hm x_mem,hx⟩

theorem uniform_density {u : Sphere → ℝ} (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ f ∈ space n, ∀ s, |u s - f s| < ε := by
  let _ : CompactSpace Sphere := isCompact_univ_iff.mp sphere_compact
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    polyAlgebra poly_separates u hu ε hε
  obtain ⟨n,hn⟩ := g.property
  exact ⟨n,g.val,hn,fun s => by rw [abs_sub_comm, ← Real.norm_eq_abs]; exact hg s⟩

theorem mean_square_density {u : Sphere → ℝ} (hu : Smooth u) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ f ∈ space n, pairing (u-f) (u-f) ≤ ε := by
  obtain ⟨n,f,hf,he⟩ := uniform_density hu.continuous (Real.sqrt_pos.mpr hε)
  refine ⟨n,f,hf,?_⟩
  have h : Smooth (u-f) := hu.sub (smooth_mem hf)
  rw [pairing, Surface.average, div_le_iff₀ total_pos, total, ← integral_const_mul]
  refine integral_mono (surface_integrable (h.mul h)) (integrable_area.const_mul ε) ?_
  intro q
  dsimp only [Pi.sub_apply]
  apply mul_le_mul_of_nonneg_right _ (area_pos q).le
  rw [← sq]
  exact (sq_lt_sq.mpr (by simpa [abs_of_nonneg (Real.sqrt_nonneg ε)] using he (chart true q))).le.trans
    (Real.sq_sqrt hε.le).le

end Harmonic
end ProofAtlas.Nirenberg
