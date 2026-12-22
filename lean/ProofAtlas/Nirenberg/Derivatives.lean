module

public import ProofAtlas.Nirenberg.L4
public import ProofAtlas.Nirenberg.Parseval

/-! # Sobolev norms via the three infinitesimal rotations -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Sobolev

open Surface MeasureTheory

variable {f g u v : Sphere → ℝ} {n m : ℕ}

def rot (u v f : Sphere → ℝ) (s : Sphere) :=
  spin u v f (chart_covers s).choose (chart_covers s).choose_spec.choose

theorem rot_rep (hr : Rotation u v) (hf : f ∈ space n) :
    rot u v f ∈ space n ∧ ∀ c p, spin u v f c p = rot u v f (chart c p) := by
  obtain ⟨g,hg,he⟩ := (hr.derived hf).2
  have e : rot u v f = g := by
    ext s
    rw [rot, he, (chart_covers s).choose_spec.choose_spec]
  rw [e]
  exact ⟨hg,he⟩

theorem rot_mul (hf : Smooth f) (hg : Smooth g) (u v : Sphere → ℝ) :
    rot u v (f*g) = rot u v f * g + f * rot u v g := by
  ext s
  rw [rot, spin_mul _ _ hf hg, (chart_covers s).choose_spec.choose_spec]
  rfl

theorem rot_skew (hr : Rotation u v) (hf : f ∈ space n) (hg : g ∈ space m) :
    pairing (rot u v f) g + pairing f (rot u v g) = 0 :=
  hr.skew (smooth_mem hf) (smooth_mem hg) (smooth_mem (rot_rep hr hf).1)
    (smooth_mem (rot_rep hr hg).1) ((rot_rep hr hf).2 true) ((rot_rep hr hg).2 true)

theorem rot_off (hr : Rotation u v) {i j : Mode} (h : i.1 ≠ j.1) :
    coefficient (rot u v (Yhat i)) j = 0 := by
  rcases lt_or_gt_of_ne h with hl | hl
  · exact coefficient_zero (rot_rep hr (Yhat_mem i le_rfl)).1 hl
  · have e := rot_skew hr (Yhat_mem i le_rfl) (Yhat_mem j le_rfl)
    have e' := coefficient_zero (rot_rep hr (Yhat_mem j le_rfl)).1 hl
    rw [coefficient] at e'
    rw [e', add_zero, pairing_comm] at e
    exact e

def weighted (k n : ℕ) (f : Sphere → ℝ) : Sphere → ℝ :=
  synth n fun i => weight i ^ k * coefficient f i

theorem weighted_mem (k n : ℕ) (f : Sphere → ℝ) : weighted k n f ∈ space n := synth_mem _ _

theorem coeff_weighted (k : ℕ) (f : Sphere → ℝ) {i : Mode} (h : i ∈ modes n) :
    coefficient (weighted k n f) i = weight i ^ k * coefficient f i := by
  rw [weighted, coefficient_synth]
  simp only [proj, ite_eq_left h]

theorem coeff_rot_weighted (hr : Rotation u v) (hf : f ∈ space n) (k : ℕ) (i : Mode) :
    coefficient (rot u v (weighted k n f)) i = weight i ^ k * coefficient (rot u v f) i := by
  have h (g : Sphere → ℝ) (hg : g ∈ space n) :
      coefficient (rot u v g) i =
        -∑ j ∈ modes n, coefficient g j * coefficient (rot u v (Yhat i)) j := by
    rw [coefficient, pairing_comm, eq_neg_iff_add_eq_zero.mpr (rot_skew hr hg (Yhat_mem i le_rfl))]
    rw [pairing_fin hg (smooth_mem (rot_rep hr (Yhat_mem i le_rfl)).1)]
  rw [h _ (weighted_mem _ _ _), h _ hf, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_weighted _ _ hj]
  by_cases he : i.1 = j.1
  · have hw : weight i = weight j := by simp only [weight, eigen, he]
    rw [hw, mul_assoc]
  · rw [rot_off hr he, mul_zero, mul_zero, mul_zero]

theorem pairing_rot_weighted (hr : Rotation u v) (hf : f ∈ space n) (k : ℕ) :
    pairing (rot u v f) (rot u v (weighted k n f)) = normSq k n (rot u v f) := by
  rw [pairing_fin (rot_rep hr hf).1 (smooth_mem (rot_rep hr (weighted_mem _ _ _)).1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_rot_weighted hr hf]
  ring


theorem rot_integral (hf : f ∈ space n) (hg : g ∈ space m) :
    (∫ p, G f g true p * area p) / total =
      pairing (rot x y f) (rot x y g) + pairing (rot x z f) (rot x z g) +
        pairing (rot y z f) (rot y z g) := by
  have h {a b : Sphere → ℝ} (hr : Rotation a b) :
      Smooth (fun s => rot a b f s * rot a b g s) :=
    (smooth_mem (rot_rep hr hf).1).mul (smooth_mem (rot_rep hr hg).1)
  unfold pairing
  rw [← average_add (h rotation_xy) (h rotation_xz),
    ← average_add ((h rotation_xy).add (h rotation_xz)) (h rotation_yz)]
  unfold Surface.average
  congr 2
  ext p
  rw [← spin_pair, (rot_rep rotation_xy hf).2, (rot_rep rotation_xy hg).2,
    (rot_rep rotation_xz hf).2, (rot_rep rotation_xz hg).2,
    (rot_rep rotation_yz hf).2, (rot_rep rotation_yz hg).2]

theorem normSq_succ (hf : f ∈ space n) (k : ℕ) :
    normSq (k+1) n f = normSq k n f +
      (normSq k n (rot x y f) + normSq k n (rot x z f) + normSq k n (rot y z f)) := by
  obtain ⟨g,hg,hL⟩ := lap_mem hf
  have e := green (smooth_mem (weighted_mem k n f)) (smooth_mem hf) (smooth_mem hg) (hL true)
  rw [neg_div, rot_integral (weighted_mem _ _ _) hf, pairing_comm _ (rot x y f),
    pairing_comm _ (rot x z f), pairing_comm _ (rot y z f),
    pairing_rot_weighted rotation_xy hf, pairing_rot_weighted rotation_xz hf,
    pairing_rot_weighted rotation_yz hf] at e
  rw [← neg_neg (normSq k n (rot x y f) + _ + _), ← e,
    pairing_fin (weighted_mem _ _ _) (smooth_mem hg), ← sub_eq_add_neg]
  unfold normSq
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_weighted _ _ hi, coefficient_lap (smooth_mem hf) (smooth_mem hg) hL,
    pow_succ, weight]
  ring

theorem normSq_zero (hf : f ∈ space n) : normSq 0 n f = pairing f f := by
  rw [pairing_fin hf (smooth_mem hf)]
  simp only [normSq,pow_zero,one_mul,sq]

theorem normSq_le_succ (hf : f ∈ space n) (k : ℕ) : normSq k n f ≤ normSq (k+1) n f := by
  rw [normSq_succ hf k]
  exact le_add_of_nonneg_right (add_nonneg (add_nonneg (normSq_nonneg _ _ _)
    (normSq_nonneg _ _ _)) (normSq_nonneg _ _ _))

theorem rot_le (hf : f ∈ space n) (k : ℕ) :
    normSq k n (rot x y f) ≤ normSq (k+1) n f ∧
    normSq k n (rot x z f) ≤ normSq (k+1) n f ∧
    normSq k n (rot y z f) ≤ normSq (k+1) n f := by
  rw [normSq_succ hf k]
  have h := normSq_nonneg k n f
  have h₁ := normSq_nonneg k n (rot x y f)
  have h₂ := normSq_nonneg k n (rot x z f)
  have h₃ := normSq_nonneg k n (rot y z f)
  constructor
  · linarith
  constructor <;> linarith

theorem normSq_add (hf : Smooth f) (hg : Smooth g) (k n : ℕ) :
    normSq k n (f + g) ≤ 2 * normSq k n f + 2 * normSq k n g := by
  unfold normSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coefficient, pairing_add (smooth_Yhat i) hf hg]
  simp only [coefficient]
  nlinarith [mul_nonneg (pow_nonneg (weight_pos i).le k)
    (sq_nonneg (pairing (Yhat i) f - pairing (Yhat i) g))]

end ProofAtlas.Nirenberg.Harmonic.Sobolev
