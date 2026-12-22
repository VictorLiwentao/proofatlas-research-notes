module

public import ProofAtlas.Nirenberg.Approximation

/-! # Continuity of the round pairing on continuous functions -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic
open Surface MeasureTheory Filter Topology

variable {u v w : Sphere → ℝ}

theorem continuous_bound (hu : Continuous u) : ∃ C : ℝ, 0 < C ∧ ∀ s, |u s| ≤ C := by
  obtain ⟨C,hC⟩ := (sphere_compact.image hu).isBounded.exists_norm_le
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC (u s) ⟨s,Set.mem_univ _,rfl⟩).trans (le_max_left _ _)

theorem continuous_integrable (hu : Continuous u) :
    Integrable (fun p => u (chart true p) * area p) := by
  obtain ⟨C,_,hC⟩ := continuous_bound hu
  have hc : Continuous (fun p => u (chart true p)) := hu.comp (continuous_chart true)
  refine (integrable_area.const_mul C).mono' (hc.mul continuous_area).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (area_pos _)]
  exact mul_le_mul_of_nonneg_right (hC _) (area_pos _).le

theorem continuous_pairing_sub (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    pairing u (v-w) = pairing u v - pairing u w := by
  unfold pairing Surface.average
  simp only [Pi.sub_apply, mul_sub, sub_mul]
  rw [integral_sub (continuous_integrable (hu.mul hv) (u := fun s => u s * v s)) (continuous_integrable (hu.mul hw) (u := fun s => u s * w s)), sub_div]

theorem continuous_pairing_diff (hu : Continuous u) (hv : Continuous v) :
    pairing (u-v) (u-v) = pairing u u - 2 * pairing v u + pairing v v := by
  rw [continuous_pairing_sub (hu.sub hv) hu hv, pairing_comm (u-v) u, pairing_comm (u-v) v,
    continuous_pairing_sub hu hu hv, continuous_pairing_sub hv hu hv, pairing_comm u v]
  ring

theorem continuous_pairing_le {A : ℝ} (hu : Continuous u) (hv : Continuous v)
    (ha : ∀ s, |u s * v s| ≤ A) : |pairing u v| ≤ A := by
  unfold pairing Surface.average
  rw [abs_div, abs_of_pos total_pos, div_le_iff₀ total_pos, total, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (continuous_integrable (hu.mul hv)).norm (integrable_area.const_mul _) ?_
  intro q
  dsimp only
  rw [Real.norm_eq_abs, abs_mul _ (area q), abs_of_pos (area_pos _)]
  exact mul_le_mul_of_nonneg_right (ha _) (area_pos _).le

theorem coefficient_uniform {f : ℕ → Sphere → ℝ} {g : Sphere → ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g) (ht : TendstoUniformly f g atTop)
    (i : Mode) : Tendsto (fun n => coefficient (f n) i) atTop (𝓝 (coefficient g i)) := by
  obtain ⟨A,hA,ha⟩ := continuous_bound (smooth_Yhat i).continuous
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp ht (ε / 2 / A) (by positivity)] with n hn
  rw [Real.dist_eq, coefficient, coefficient, ← continuous_pairing_sub (smooth_Yhat i).continuous
    (hf n) hg]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine continuous_pairing_le (smooth_Yhat i).continuous ((hf n).sub hg) (fun s => ?_)
  rw [abs_mul, Pi.sub_apply, abs_sub_comm]
  have hh := hn s
  rw [Real.dist_eq] at hh
  exact (mul_le_mul_of_nonneg_right (ha s) (abs_nonneg _)).trans
    ((le_div_iff₀' hA).mp hh.le)

theorem coefficient_uniform_synth {a : Coeff} (hu : Continuous u)
    (ht : TendstoUniformly (fun n => synth n a) u atTop) : coefficient u = a := by
  ext i
  have h := coefficient_uniform (fun n => (smooth_synth _ _).continuous) hu ht i
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop i.1] with n hn
  rw [coefficient_synth, proj, ite_eq_left (mem_modes.mpr hn)]

end ProofAtlas.Nirenberg.Harmonic
