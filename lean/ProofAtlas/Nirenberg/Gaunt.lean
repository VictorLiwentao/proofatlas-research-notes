module

public import ProofAtlas.Nirenberg.Polynomial
public import ProofAtlas.Nirenberg.Normalization
public import ProofAtlas.Nirenberg.Projection

/-! # Triple integrals and the spherical curvature coefficients -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg

namespace Surface

variable {u v w : Sphere → ℝ}

theorem pairing_add (hu : Smooth u) (hv : Smooth v) (hw : Smooth w) :
    pairing u (v+w) = pairing u v + pairing u w := by
  unfold pairing
  simp only [Pi.add_apply, mul_add]
  exact average_add (hu.mul hv) (hu.mul hw)

theorem pairing_sub (hu : Smooth u) (hv : Smooth v) (hw : Smooth w) :
    pairing u (v-w) = pairing u v - pairing u w := by
  have he : v-w = v + (fun s => (-1:ℝ) * w s) := by ext; simp [sub_eq_add_neg]
  rw [he, pairing_add hu hv (hw.scale _), pairing_scale]
  ring

theorem pairing_smul (u v : Sphere → ℝ) (r : ℝ) :
    pairing u (r • v) = r * pairing u v := pairing_scale _ _ _

theorem smooth_sum {ι : Type*} {f : ι → Sphere → ℝ} (s : Finset ι)
    (h : ∀ i, Smooth (f i)) : Smooth (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact smooth_const _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem pairing_sum {ι : Type*} {f : ι → Sphere → ℝ} (hu : Smooth u)
    (s : Finset ι) (h : ∀ i, Smooth (f i)) :
    pairing u (∑ i ∈ s, f i) = ∑ i ∈ s, pairing u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing, average]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, pairing_add hu (h i) (smooth_sum s h), ih]

end Surface

namespace Harmonic
open Surface

def coefficient (f : Sphere → ℝ) (i : Mode) : ℝ := pairing (Yhat i) f

def synth (n : ℕ) (f : Coeff) : Sphere → ℝ := ∑ i ∈ modes n, f i • Yhat i

def gaunt (i p q : Mode) : ℝ := coefficient (Yhat p * Yhat q) i

theorem Yhat_mem {n : ℕ} (i : Mode) (h : i.1 ≤ n) : Yhat i ∈ space n :=
  (space _).smul_mem (Ynorm i)⁻¹ (Y_mem i h)

theorem synth_mem (n : ℕ) (f : Coeff) : synth n f ∈ space n :=
  (space _).sum_mem fun i h => (space _).smul_mem _ (Yhat_mem i (mem_modes.mp h))

theorem smooth_synth (n : ℕ) (f : Coeff) : Smooth (synth n f) :=
  smooth_mem (synth_mem n f)

theorem eigen_strict {i j : Mode} (h : i.1 < j.1) : eigen i < eigen j := by
  have h' : (i.1 : ℝ) < j.1 := by exact_mod_cast h
  unfold eigen
  nlinarith

theorem coefficient_zero {f : Sphere → ℝ} {n : ℕ} (hf : f ∈ space n)
    {i : Mode} (hi : n < i.1) : coefficient f i = 0 := by
  obtain ⟨a,rfl⟩ := (mem_space_iff n f).mp hf
  rw [coefficient, pairing_sum (f := fun j : modes n => a j • Y j) (smooth_Yhat i) _
    (fun j => (smooth_Y j).scale (a j))]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [pairing_smul, eigenfunction_orthogonality (smooth_Yhat i) (smooth_Y j)
    (lap_Yhat i true) (lap_Y j true)
    (eigen_strict ((mem_modes.mp j.property).trans_lt hi)).ne', mul_zero]

theorem gaunt_supported : Spectral.Series.Supported gaunt := by
  intro i p q h
  exact coefficient_zero (mul_mem (Yhat_mem p le_rfl) (Yhat_mem q le_rfl)) h

theorem gaunt_comm (i p q : Mode) : gaunt i p q = gaunt i q p := by
  unfold gaunt
  rw [mul_comm]

theorem coefficient_lap {f g : Sphere → ℝ} (hf : Smooth f) (hg : Smooth g)
    (h : IsLap f g) (i : Mode) : coefficient g i = -eigen i * coefficient f i := by
  rw [coefficient, coefficient,
    green_swap (smooth_Yhat i) hf hg ((smooth_Yhat i).scale (-eigen i)) (h true) (lap_Yhat i true),
    pairing_scale, pairing_comm f]

theorem coefficient_const (r : ℝ) (i : Mode) :
    coefficient (fun _ => r) i = if i.1 = 0 then r else 0 := by
  split
  next h =>
    obtain ⟨l,m⟩ := i
    change l = 0 at h
    subst l
    have e : m = 0 := by ext; omega
    subst m
    rw [coefficient, Yhat_zero, pairing]
    have he : (fun _ : Sphere => 1 * r) = fun _ => r * (1 : ℝ) := by ext; simp
    rw [he, average_scale, average_one, mul_one]
  next h =>
    rw [show (fun _ : Sphere => r) = r • (1 : Sphere → ℝ) by ext; simp]
    exact coefficient_zero ((space 0).smul_mem r (one_mem _)) (Nat.pos_of_ne_zero h)

theorem coefficient_mul (n : ℕ) (f g : Coeff) (i : Mode) :
    coefficient (synth n f * synth n g) i =
      ∑ p ∈ modes n, ∑ q ∈ modes n, gaunt i p q * (f p * g q) := by
  unfold coefficient
  conv_lhs =>
    arg 2
    lhs
    unfold synth
  rw [Finset.sum_mul]
  have hp (p : Mode) : Smooth (f p • Yhat p * synth n g) :=
    ((smooth_Yhat p).scale (f p)).mul (smooth_synth n g)
  rw [pairing_sum (smooth_Yhat i) _ hp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [synth, Finset.mul_sum]
  have hq (q : Mode) : Smooth (f p • Yhat p * (g q • Yhat q)) :=
    ((smooth_Yhat p).scale (f p)).mul ((smooth_Yhat q).scale (g q))
  rw [pairing_sum (smooth_Yhat i) _ hq]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, pairing_smul, pairing_smul, gaunt, coefficient]
  ring

theorem coefficient_profile (n : ℕ) (a : ℝ) (f : Coeff) :
    coefficient (profile a (synth n f)) = Spectral.Series.V gaunt a f n := by
  have e : profile a (synth n f) = (fun _ => a^2) + synth n f * synth n f := by
    ext
    simp [profile,sq]
  ext i
  rw [e, coefficient, pairing_add (w := synth n f * synth n f) (smooth_Yhat _) (smooth_const _)
    ((smooth_synth _ _).mul (smooth_synth _ _))]
  exact congrArg₂ (· + ·) (coefficient_const (a^2) i) (coefficient_mul n f f i)

end Harmonic
end ProofAtlas.Nirenberg
