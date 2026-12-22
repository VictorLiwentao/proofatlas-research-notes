module

public import ProofAtlas.Nirenberg.WaveChoice
public import ProofAtlas.Nirenberg.WaveIncrement

/-!
# The cost of exact interpolation, Theorem 1.2

Every finite list of low harmonics can be matched at any fixed positive
floor. The least L² cost converges to the target norm in the realizable
case and grows linearly otherwise.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Surface Filter Topology

variable {K f w : Sphere → ℝ} {b c C : ℝ} {n N : ℕ}

theorem Prepared.two_defects (h : Prepared K c C n f w) (hn : 1 ≤ n) (hN : 400*n ≤ N) :
    ‖low n (defect x N (fun _ => c) w)‖ ≤ errorScale C / (N:ℝ)^2 ∧
    ‖low n (defect z (4*N) (firstWave c N w) w)‖ ≤ errorScale C / ((4*N:ℕ):ℝ)^2 := by
  have hc : roundNorm (fun _ => c) ≤ 2*C :=
    roundNorm_of_sup (smooth_const c) (by linarith [h.pos]) (fun _ => by linarith [h.const,h.pos])
  have hv := firstWave_mem c N h.mem
  exact ⟨h.defect_le axis_x (by omega) (smooth_const _) hc h.first
      (increment axis_x (const_mem c 0) h.mem (by omega)),
    h.defect_le axis_z (by omega) (smooth_mem hv)
      (h.firstWave_bound hn (by omega)) h.second (increment axis_z hv h.mem (by omega))⟩

/-- The interpolating reciprocals may converge to any sufficiently large
prescribed constant. Both bounds use constants independent of the cutoff. -/
theorem prescribed_constant (hK : Smooth K) (hb : 0 < b) (hbc : b < c)
    (hc : ∀ s, K s < c^2) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ᶠ L in atTop, ∃ F v, Match K b L F v ∧
      roundNorm F ≤ B * L ∧ ∀ s, |v s - c| ≤ R / (L:ℝ) := by
  obtain ⟨a,d,C,hC,hp⟩ := prepare hK hc
  obtain ⟨M,hM,he⟩ := choose_frequency (b := b) (c := c) hC
  obtain ⟨B,hB,hg⟩ := linear_cost (34+4*M) (2*C) c
  refine ⟨B,2*C,hB,by positivity,?_⟩
  filter_upwards [he] with L hL
  obtain ⟨hn,hl,hfit⟩ := hL
  have hN := Nat.mul_le_mul_right L hM
  obtain ⟨F,v,hm,hv,hx⟩ := choose_correction hK a d hb hbc hn (by omega) hl hfit (hp L hn)
    (fun f hf hr => (hp L hn f hf hr).two_defects hn hN)
  have he' : F = curvature v := by
    ext s
    obtain ⟨i,p,rfl⟩ := chart_covers s
    rw [← hm.1.2.2 i p, curvature_chart hm.1.1]
  refine ⟨F,v,hm,he' ▸ hg L _ v hn ?_ hv hx,hx⟩
  rw [Nat.add_mul,Nat.mul_assoc 4]
  omega

theorem linear_matches (hK : Smooth K) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in atTop, ∃ F v, Match K b L F v ∧ roundNorm F ≤ C * L := by
  obtain ⟨c,hc,hc'⟩ := large_constant hK b
  obtain ⟨B,_,hB,_,he⟩ := prescribed_constant hK hb hc hc'
  refine ⟨B,hB,?_⟩
  filter_upwards [he] with L hL
  obtain ⟨F,v,hm,hn,_⟩ := hL
  exact ⟨F,v,hm,hn⟩

theorem exact_match (hK : Smooth K) (hb : 0 < b) (L : ℕ) :
    ∃ F v, Match K b L F v := by
  obtain ⟨_,_,he⟩ := linear_matches hK hb
  obtain ⟨n,⟨F,v,hm,_⟩,hn⟩ := (he.and (eventually_ge_atTop L)).exists
  exact ⟨F,v,hm.1,hm.2.1,fun i hi => hm.2.2 i (mem_modes.mpr ((mem_modes.mp hi).trans hn))⟩

theorem costs_nonempty (hK : Smooth K) (hb : 0 < b) (L : ℕ) :
    (costs K b L).Nonempty := by
  obtain ⟨F,v,hm⟩ := exact_match hK hb L
  exact ⟨_,F,v,hm,rfl⟩

theorem cost_linear (hK : Smooth K) (hb : 0 < b) (h : beta K < b) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ L in atTop,
      A * L ≤ cost K b L ∧ cost K b L ≤ B * L := by
  obtain ⟨A,hA,ha⟩ := eventual_linear_lower hK h
  obtain ⟨B,hB,he⟩ := linear_matches hK hb
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [ha,he] with L hl hr
  obtain ⟨F,v,hm,hF⟩ := hr
  exact ⟨hl (costs_nonempty hK hb L), (cost_le_of_match hm).trans hF⟩

/-- Theorem 1.2. All cutoffs include degree zero. -/
theorem interpolation_cost (hK : Smooth K) (hb : 0 < b) :
    (∀ L : ℕ, (costs K b L).Nonempty) ∧
    (b ≤ beta K → Tendsto (cost K b) atTop (𝓝 (roundNorm K))) ∧
    (beta K < b → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ L in atTop,
      A * L ≤ cost K b L ∧ cost K b L ≤ B * L) :=
  ⟨costs_nonempty hK hb, cost_tendsto hK hb, cost_linear hK hb⟩

end ProofAtlas.Nirenberg.Interpolation
