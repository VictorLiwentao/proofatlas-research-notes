module

public import ProofAtlas.Nirenberg.MetricSelection
public import ProofAtlas.Nirenberg.LogEnergy
public import ProofAtlas.Nirenberg.ProfileLimit

/-!
# The harmonic field in the round-sphere check at level 64

Separate the scalar coordinate and identify the two linear forms that
represent the random harmonic polynomial and its Laplacian. Work at an
arbitrary one-dimensional quadrature order until the final compression.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Round
open Harmonic Surface Series

abbrev Slot := Coherent.Mode 64
abbrev Input (q : ℕ) := Slot → Fin q

variable {q : ℕ}

def values (k : Input q) (z : ℝ) : Option Slot → ℝ
  | none => z
  | some i => (jacobi_hermitian q).eigenvalues (k i)

def coeffs (k : Input q) : Coeff := unpack 64 (values k 0)
def wave (k : Input q) : Sphere → ℝ := synth 64 (coeffs k)

theorem coeffs_eq (k : Input q) (a : ℝ) : unpack 64 (values k a) = coeffs k := by
  funext i
  simp only [coeffs,unpack,values]

theorem coeffs_val (k : Input q) (i : Slot) :
    coeffs k (incl i) =
      ((64:ℝ) * weight (incl i))⁻¹ * (jacobi_hermitian q).eigenvalues (k i) := by
  have hi : (incl i).1 ≤ 64 := Nat.le_of_lt_succ i.1.isLt
  rw [coeffs,unpack,dite_eq_left hi]
  norm_num [incl,values]
  exact Or.inl rfl

theorem wave_smooth (k : Input q) : Smooth (wave k) := smooth_synth _ _

theorem wave_value (k : Input q) (s : Sphere) :
    wave k s = ∑ i : Slot, Yhat (incl i) s / (64 * weight (incl i)) *
      (jacobi_hermitian q).eigenvalues (k i) := by
  simp only [wave,synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← sum_modes (n := 64) (fun i => coeffs k i * Yhat i s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffs_val]
  ring

theorem lap_value (k : Input q) (s : Sphere) :
    lapSphere (wave k) s = ∑ i : Slot, -eigen (incl i) * Yhat (incl i) s /
      (64 * weight (incl i)) * (jacobi_hermitian q).eigenvalues (k i) := by
  obtain ⟨c,p,rfl⟩ := chart_covers s
  rw [← isLap (wave_smooth k),wave,lap_synth]
  simp only [synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lapCoeffs]
  rw [← sum_modes (n := 64) (fun i => -eigen i * coeffs k i * Yhat i (chart c p))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffs_val]
  ring

def residualSq (a : ℝ) (k : Input q) :=
  dualSq (Series.R gaunt a (coeffs k) 64 - proj (4*64) (coefficient (fun _ => 1)))

theorem node_score (k : Input q) (z : ℝ) :
    (table gaunt (coefficient (fun _ => 1)) 64).score 64 (values k z) =
       (z/64)^2 - 64 * residualSq (z/64) k := by
  rw [score_identity gaunt_supported _ _ (by decide), coeffs_eq]
  have he : Data.a 64 (values k z) = z/64 := by
    norm_num [Data.a,values]
    ring
  rw [he]
  norm_num [residualSq]

theorem smooth_power {f : Sphere → ℝ} (hf : Smooth f) (n : ℕ) :
    Smooth (fun s => f s ^ n) := by
  induction n with
  | zero => simpa using smooth_const 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

open MeasureTheory (integral_mono)

theorem average_upper {f : Sphere → ℝ} (hf : Smooth f) {B : ℝ} (hb : ∀ s, f s ≤ B) :
    average f ≤ B := by
  refine le_trans ?_ (average_const B).le
  unfold average
  apply div_le_div_of_nonneg_right _ total_pos.le
  exact integral_mono (surface_integrable hf) (surface_integrable (smooth_const B))
    fun p => mul_le_mul_of_nonneg_right (hb _) (area_pos _).le

theorem weighted_power {ι : Type*} [Fintype ι] (m : ι → ℝ) (f : ι → Sphere → ℝ)
    (hf : ∀ i, Smooth (f i)) (n : ℕ) {B : ℝ} (hb : ∀ s, (∑ i, m i * f i s ^ n) ≤ B) :
    (∑ i, m i * average (fun s => f i s ^ n)) ≤ B := by
  let g i := fun s => m i * f i s ^ n
  have hg (i) : Smooth (g i) := (smooth_power (hf i) n).scale _
  have eq (t : Finset ι) : (∑ i ∈ t, m i * average (fun s => f i s ^ n)) =
      average (∑ i ∈ t, g i) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp [average]
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,← average_scale]
      exact (average_add (hg i) (smooth_sum t hg)).symm
  rw [eq]
  exact average_upper (smooth_sum _ hg) (fun s => by simpa only [Finset.sum_apply,g] using hb s)

end ProofAtlas.Nirenberg.Spectral.Round
