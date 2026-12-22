module

public import ProofAtlas.Nirenberg.Green
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # Normalization of the stereographic area integral -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Surface
open MeasureTheory Filter Set Topology Real

theorem radial_area : (∫ r in Ioi (0 : ℝ), r * (4 / (1+r^2)^2)) = 2 := by
  let g := fun r : ℝ => -2 / (1 + r^2)
  have hd (r : ℝ) (_ : r ∈ Ici (0 : ℝ)) : HasDerivAt g (r * (4 / (1+r^2)^2)) r := by
    have hh := ((hasDerivAt_id' r).pow 2).const_add 1
    simp only [Pi.pow_apply] at hh
    convert (hasDerivAt_const r (-2:ℝ)).fun_div hh (by positivity) using 1
    ring
  have hu : Tendsto (fun r : ℝ => 1+r^2) atTop atTop :=
    tendsto_atTop_mono (fun r => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop two_ne_zero)
  have ht : Tendsto g atTop (𝓝 0) := hu.const_div_atTop _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun r hr => by
    have := mem_Ioi.mp hr
    positivity) ht]
  norm_num [g]

theorem total_eq_four_pi : total = 4 * π := by
  calc
    total = ∫ p in polarCoord.target, p.1 • area (polarCoord.symm p) :=
      (integral_comp_polarCoord_symm area).symm
    _ = (∫ r in Ioi (0 : ℝ), r * (4 / (1+r^2)^2)) * ∫ _θ in Ioo (-π) π, (1:ℝ) := by
      rw [← setIntegral_prod_mul]
      congr with p : 1
      rw [mul_one,smul_eq_mul,area,den,polarCoord_symm_apply]
      dsimp only
      have h := congrArg ((p.1)^2 * ·) (Real.sin_sq_add_cos_sq p.2)
      congr 3
      linarith
    _ = 4 * π := by
      simp only [radial_area, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter, smul_eq_mul, mul_one]
      rw [Real.volume_real_Ioo_of_le (by linarith [pi_nonneg])]
      ring

theorem average_eq_integral (f : Sphere → ℝ) :
    average f = (∫ p, f (chart true p) * area p) / (4 * π) := by
  rw [average,total_eq_four_pi]

end ProofAtlas.Nirenberg.Surface
