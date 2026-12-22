module

public import ProofAtlas.Nirenberg.Original

/-! # The smallest possible maximum length dilation in the original coordinates -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg
open Set
open scoped ContDiff

theorem maximum_dilation {u : Sphere → ℝ} (hu : Smooth u) :
    IsGreatest (range fun s => Real.exp (u s)) (minimum (reciprocal u))⁻¹ := by
  obtain ⟨p,hp⟩ := hu.reciprocal.minimum_attained
  have h (s : Sphere) : Real.exp (u s) = (reciprocal u s)⁻¹ := by
    rw [reciprocal,Real.exp_neg,inv_inv]
  refine ⟨⟨p,(h p).trans (congrArg Inv.inv hp)⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  change Real.exp (u s) ≤ _
  rw [h]
  simpa only [one_div] using one_div_le_one_div_of_le
    (show 0 < minimum (reciprocal u) by rw [← hp]; exact Real.exp_pos _) (hu.reciprocal.minimum_le s)

theorem least_dilation {K : Sphere → ℝ} (hK : ∀ c : Bool, ContDiff ℝ ∞ (K ∘ chart c))
    (hb : 0 < beta K) :
    IsLeast {D : ℝ | ∃ u, Realizes K u ∧ IsGreatest (range fun s => Real.exp (u s)) D}
      (beta K)⁻¹ := by
  obtain ⟨⟨u,hu,he⟩,h⟩ := (optimal_floor hK).2 hb
  refine ⟨⟨u,hu,?_⟩,?_⟩
  · rw [he]
    exact maximum_dilation hu.1
  rintro D ⟨v,hv,hD⟩
  rw [hD.unique (maximum_dilation hv.1)]
  have hm : minimum (reciprocal v) ≤ beta K := h ⟨v,hv,rfl⟩
  obtain ⟨p,hp⟩ := hv.1.reciprocal.minimum_attained
  simpa only [one_div] using one_div_le_one_div_of_le
    (show 0 < minimum (reciprocal v) by rw [← hp]; exact Real.exp_pos _) hm

end ProofAtlas.Nirenberg
