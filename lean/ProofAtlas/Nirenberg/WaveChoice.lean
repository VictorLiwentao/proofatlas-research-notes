module

public import ProofAtlas.Nirenberg.DoubleEstimate

/-! # Choosing a correction from two estimates for separated waves -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Interpolation
open Harmonic Surface Filter Topology

variable {K u f w v : Sphere → ℝ} {b c C E : ℝ} {n N M : ℕ}

def errorScale (C : ℝ) := 100*5000^16 * (2*C+C)*C + C

theorem errorScale_pos (hC : 0 < C) : 0 < errorScale C := by unfold errorScale; positivity

theorem Prepared.defect_le (h : Prepared K c C n f w) (hu : Axis u) (hN : 1 ≤ N) (hv : Smooth v)
    (hr : roundNorm v ≤ 2*C) (ha : roundNorm (curvature (mask u 16 * w)) ≤ C)
    (he : ‖low n (defect u N v w - (1/(2*(N:ℝ)^2)) • curvature (mask u 16*w))‖ ≤
      (100*5000^16:ℝ) * (roundNorm v + roundNorm w) * roundNorm w / (N:ℝ)^3) :
    ‖low n (defect u N v w)‖ ≤ errorScale C / (N:ℝ)^2 := by
  have hp := h.pos
  have h₁ := roundNorm_nonneg v
  have h₂ := roundNorm_nonneg w
  have hw := h.l2
  apply defect_control hu hN hv (smooth_mem h.mem) ha (by positivity : 0 ≤ 100*5000^16 * (2*C+C)*C)
  apply he.trans
  gcongr

theorem choose_correction (hK : Smooth K) (a d : Sphere → ℝ) (hb : 0 < b) (hc : b < c)
    (hn : 1 ≤ n) (hN : n ≤ N) (hL : 2*C/(c-b) ≤ (n:ℝ))
    (hfit : 2*errorScale C/(N:ℝ)^2 + C/(n:ℝ)^3 ≤ (1/(n:ℝ)^2)/4)
    (hp : ∀ f ∈ space n, roundNorm f ≤ 1/(n:ℝ)^2 → Prepared K c C n f (amplitude a d n f))
    (he : ∀ f ∈ space n, roundNorm f ≤ 1/(n:ℝ)^2 →
      let w := amplitude a d n f
      ‖low n (defect x N (fun _ => c) w)‖ ≤ errorScale C / (N:ℝ)^2 ∧
      ‖low n (defect z (4*N) (firstWave c N w) w)‖ ≤ errorScale C / ((4*N:ℕ):ℝ)^2) :
    ∃ F v, Match K b n F v ∧ v ∈ space (2*n+32+4*N) ∧
      ∀ s, |v s - c| ≤ (2*C)/(n:ℝ) := by
  obtain ⟨A,B,hA,hB,hw⟩ := twoWaves_affine a d c N n
  have hsmall (f : Sphere → ℝ) (hf : f ∈ space n) (hr : roundNorm f ≤ 1/(n:ℝ)^2) :
      ‖low n (curvature (A+B*f) - K + f)‖ ≤ (1/(n:ℝ)^2)/4 := by
    have h := hp f hf hr
    obtain ⟨hx,hz⟩ := he f hf hr
    rw [hw]
    exact (h.combined hK (smooth_mem hf) (errorScale_pos h.pos).le (hn.trans hN) hx hz).trans hfit
  obtain ⟨f,hf,hr,hh⟩ := correct hA hB hK (by positivity) hsmall
  rw [hw] at hh
  have h := hp f hf hr
  have h₁ := h.twoWaves_floor hn hN hc hL
  have h₂ := twoWaves_mem c N h.mem
  have hs := smooth_mem h₂
  exact ⟨_,_,⟨⟨hs,fun s => hb.trans_le (h₁ s),curvature_chart hs⟩,h₁,hh⟩,
    h₂,h.twoWaves_close hn hN⟩

theorem large_constant (hK : Smooth K) (b : ℝ) :
    ∃ c : ℝ, b < c ∧ ∀ s, K s < c^2 := by
  obtain ⟨B,_,hB⟩ := bound_function hK
  let c := max b B + 2
  have hb : b < c := by unfold c; linarith [le_max_left b B]
  have hc : B < c^2 := by
    have h' : B < c - 1 := by unfold c; linarith [le_max_right b B]
    nlinarith [sq_nonneg (c - 1/2)]
  exact ⟨c,hb,fun s => ((le_abs_self _).trans (hB s)).trans_lt hc⟩

theorem choose_frequency (hC : 0 < C) {b c : ℝ} :
    ∃ M : ℕ, 400 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 2*C/(c-b) ≤ (n:ℝ) ∧
      2*errorScale C/((M*n:ℕ):ℝ)^2 + C/(n:ℝ)^3 ≤ (1/(n:ℝ)^2)/4 := by
  obtain ⟨M,hM,he⟩ := choose_scales C (errorScale C) hC (errorScale_pos hC).le
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (2*C/(c-b))), he] with
    n hn h₁ h₂
  exact ⟨hn,h₁,h₂⟩

end ProofAtlas.Nirenberg.Interpolation
