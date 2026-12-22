module

public import ProofAtlas.Nirenberg.Decay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Green's first identity in stereographic coordinates

The integral of each derivative over a square is controlled by the two
opposite sides. Only their sum is required to be integrable on the plane.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Surface

open MeasureTheory Filter Set Topology

def square (r : ℝ) := Icc (-r) r ×ˢ Icc (-r) r

theorem square_limit {f : Plane → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ p in square n, f p) atTop (𝓝 (∫ p, f p)) := by
  have hm : Monotone (fun n : ℕ => square n) := by
    intro i j hij
    have h : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact Set.prod_mono (Icc_subset_Icc (neg_le_neg h) h) (Icc_subset_Icc (neg_le_neg h) h)
  have he : (⋃ n : ℕ, square n) = univ := by
    rw [Set.eq_univ_iff_forall]
    intro p
    obtain ⟨n,hn⟩ := exists_nat_gt ‖p‖
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hn
    exact mem_iUnion.mpr ⟨n,abs_le.mp hn.1.le,abs_le.mp hn.2.le⟩
  simpa only [he, Measure.restrict_univ] using tendsto_setIntegral_of_monotone
    (s := fun n : ℕ => square n)
    (fun _ => measurableSet_Icc.prod measurableSet_Icc) hm
    (hf.integrableOn (s := ⋃ n : ℕ, square n))

theorem square_integrable {f : Plane → ℝ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (square r) :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

def axis (a : Bool) (p : Plane) : Plane := if a then p.swap else p

theorem axis_continuous (a : Bool) : Continuous (axis a) := by
  cases a
  · exact continuous_id
  · exact continuous_swap

theorem square_integral_swap (a : Bool) (f : Plane → ℝ) (r : ℝ) :
    (∫ p in square r, f p) = ∫ p in square r, f (axis a p) := by
  cases a
  · rfl
  · exact (setIntegral_prod_swap (μ := volume) (ν := volume) _ _ f).symm

theorem square_derivative {f : Plane → ℝ} (hf : Reg 1 f) (a : Bool)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ p in square r, D a f p) =
      ∫ x in Icc (-r) r, f (axis a (x,r)) - f (axis a (x,-r)) := by
  have hd := (hf.deriv (Nat.zero_lt_succ 0) a).cont
  have hc : Continuous (fun p => D a f (axis a p)) := hd.comp (axis_continuous a)
  rw [square_integral_swap a, square, Measure.volume_eq_prod,
    setIntegral_prod _ (square_integrable hc r)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hline (t : ℝ) :
      HasDerivAt (fun y => f (axis a (x,y))) (D a f (axis a (x,t))) t := by
    have he (s : ℝ) : step a (axis a (x,0)) s = axis a (x,s) := by
      cases a <;> simp [axis, step]
    have h := (hf.line_diff a (axis a (x,0)) t).hasDerivAt
    simp_rw [deriv_step f a (axis a (x,0)), he] at h
    exact h
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hline t)
    ((hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

theorem derivative_integral_bound {f : Plane → ℝ} (hf : Reg 1 f) (a : Bool)
    {C r : ℝ} (hC : 0 ≤ C) (hfC : ∀ p, |f p| ≤ C / den p) (hr : 0 < r) :
    |∫ p in square r, D a f p| ≤ 4 * C / r := by
  rw [square_derivative hf a hr.le, ← Real.norm_eq_abs]
  have h1 (x : ℝ) (y : ℝ) (hy : y^2 = r^2) : |f (axis a (x,y))| ≤ C / r^2 := by
    apply (hfC _).trans
    apply div_le_div_of_nonneg_left hC (by positivity)
    cases a <;> simp only [den, axis, Prod.swap, Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [sq_nonneg x]
  have h2 (x : ℝ) (_ : x ∈ Icc (-r) r) : ‖f (axis a (x,r)) - f (axis a (x,-r))‖ ≤
      C / r^2 + C / r^2 := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (h1 x r rfl) (h1 x (-r) (by ring)))
  apply (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top h2).trans
  rw [Real.volume_real_Icc_of_le (by linarith : -r ≤ r)]
  exact le_of_eq (by field_simp; ring)

theorem derivative_integral_limit {f : Plane → ℝ} (hf : Reg 1 f) (a : Bool)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ p, |f p| ≤ C / den p) :
    Tendsto (fun n : ℕ => ∫ p in square n, D a f p) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 4*C)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact derivative_integral_bound hf a hC hfC (Nat.cast_pos.mpr hn)

theorem divergence_zero {f g : Plane → ℝ} (hf : Reg 1 f) (hg : Reg 1 g)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ p, |f p| ≤ C / den p)
    (hgC : ∀ p, |g p| ≤ C / den p)
    (hi : Integrable (fun p => D true f p + D false g p)) :
    (∫ p, D true f p + D false g p) = 0 := by
  apply tendsto_nhds_unique (square_limit hi)
  have h := (derivative_integral_limit hf true hC hfC).add
    (derivative_integral_limit hg false hC hgC)
  rw [zero_add] at h
  refine h.congr (fun n => ?_)
  exact (integral_add
    (square_integrable (hf.deriv (Nat.zero_lt_succ 0) true).cont _)
    (square_integrable (hg.deriv (Nat.zero_lt_succ 0) false).cont _)).symm


/-- The spherical area factor in the stereographic coordinates. -/
def area (p : Plane) : ℝ := 4 / (den p)^2

theorem area_pos (p : Plane) : 0 < area p := by
  have := den_pos p
  unfold area
  positivity

theorem continuous_area : Continuous area := by
  exact continuous_const.div ((show Continuous den by unfold den; fun_prop).pow 2)
    (fun p => pow_ne_zero _ (den_pos p).ne')

theorem integrable_area : Integrable area := by
  have h := (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul 4
  refine h.mono' continuous_area.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (area_pos _), area, ← mul_inv, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  unfold den
  nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1^2), sq_nonneg (p.2^2),
    mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)]

def total : ℝ := ∫ p, area p

theorem total_pos : 0 < total :=
  integral_pos_of_integrable_nonneg_nonzero continuous_area integrable_area
    (fun p => (area_pos p).le) (area_pos 0).ne'

def average (f : Sphere → ℝ) : ℝ := (∫ p, f (chart true p) * area p) / total

def pairing (u v : Sphere → ℝ) : ℝ := average (fun s => u s * v s)

variable {u v F : Sphere → ℝ}

theorem bound_function (hu : Smooth u) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |u s| ≤ C := by
  obtain ⟨C,hC⟩ := hu.compact_range.isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC (u s) (mem_range_self s)).trans (le_max_left _ _)

theorem surface_integrable (hu : Smooth u) :
    Integrable (fun p => u (chart true p) * area p) := by
  obtain ⟨C,_,hC⟩ := bound_function hu
  have hc : Continuous (fun p => u (chart true p)) := (hu.reg true 0).cont
  refine (integrable_area.const_mul C).mono' (hc.mul continuous_area).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (area_pos _)]
  exact mul_le_mul_of_nonneg_right (hC _) (area_pos _).le

theorem integrable_grad (hu : Smooth u) (hv : Smooth v) (a : Bool) :
    Integrable (fun p => D a (u ∘ chart true) p * D a (v ∘ chart true) p) := by
  obtain ⟨C,hC,hC'⟩ := gradient_decay hu
  obtain ⟨E,hE,hE'⟩ := gradient_decay hv
  have hc : Continuous (D a (u ∘ chart true)) := (hu true [a]).1
  have hd : Continuous (D a (v ∘ chart true)) := (hv true [a]).1
  refine (integrable_area.const_mul (C*E/4)).mono' (hc.mul hd).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have := den_pos p
  apply le_trans (mul_le_mul (hC' a p) (hE' a p) (abs_nonneg _) (by positivity))
  unfold area
  exact le_of_eq (by field_simp)

theorem integrable_gradPair (hu : Smooth u) (hv : Smooth v) :
    Integrable (fun p => G u v true p * area p) := by
  refine ((integrable_grad hu hv true).add (integrable_grad hu hv false)).congr
    (Eventually.of_forall fun p => ?_)
  have := den_pos p
  simp only [G, gradPair, area, Pi.add_apply]
  field_simp

theorem flux_deriv (hu : Smooth u) (hv : Smooth v) (a : Bool) :
    D a (fun p => u (chart true p) * D a (v ∘ chart true) p) = fun p =>
      D a (u ∘ chart true) p * D a (v ∘ chart true) p +
      u (chart true p) * D a (D a (v ∘ chart true)) p :=
  (hu.reg true 0).D_mul ((hv.reg true 1).deriv (Nat.zero_lt_succ 0) a) a

theorem flux_reg (hu : Smooth u) (hv : Smooth v) (a : Bool) :
    Reg 1 (fun p => u (chart true p) * D a (v ∘ chart true) p) :=
  (hu.reg true 1).mul ((hv.reg true 2).deriv (Nat.lt_succ_self 1) a)

/-- Green's first identity for a smooth function whose Laplacian has the
specified smooth expression in the chart. -/
theorem green (hu : Smooth u) (hv : Smooth v) (hF : Smooth F)
    (h : ∀ p, L v true p = F (chart true p)) :
    pairing u F = -(∫ p, G u v true p * area p) / total := by
  let flux := fun a p => u (chart true p) * D a (v ∘ chart true) p
  have he : (fun p => D true (flux true) p + D false (flux false) p) =
      (fun p => G u v true p * area p + (u (chart true p) * F (chart true p)) * area p) := by
    funext p
    unfold flux
    rw [flux_deriv hu hv, flux_deriv hu hv, ← h p]
    have := den_pos p
    simp only [G, L, gradPair, lap, area]
    field_simp
    ring
  have hg := integrable_gradPair hu hv
  have hi := surface_integrable (hu.mul hF)
  have htot : Integrable (fun p => D true (flux true) p + D false (flux false) p) := by
    rw [he]
    exact hg.add hi
  obtain ⟨C,hC,hC'⟩ := bound_function hu
  obtain ⟨E,hE,hE'⟩ := gradient_decay hv
  have hb (a : Bool) (p : Plane) : |flux a p| ≤ C*E / den p := by
    unfold flux
    rw [abs_mul, mul_div_assoc]
    exact mul_le_mul (hC' _) (hE' _ _) (abs_nonneg _) hC
  have hz := divergence_zero (flux_reg hu hv true) (flux_reg hu hv false)
    (mul_nonneg hC hE) (hb true) (hb false) htot
  change (∫ p, (fun q => D true (flux true) q + D false (flux false) q) p) = 0 at hz
  rw [he] at hz
  rw [integral_add hg hi] at hz
  unfold pairing average
  exact congrArg (· / total) (by linarith)


theorem pairing_comm (u v : Sphere → ℝ) : pairing u v = pairing v u := by
  unfold pairing
  simp_rw [mul_comm (u _) (v _)]

theorem average_add (hu : Smooth u) (hv : Smooth v) :
    average (fun p => u p + v p) = average u + average v := by
  unfold average
  simp only [add_mul]
  rw [integral_add (surface_integrable hu) (surface_integrable hv), add_div]

theorem average_scale (r : ℝ) (u : Sphere → ℝ) : average (fun p => r * u p) = r * average u := by
  unfold average
  simp only [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

theorem average_one : average (fun _ => 1) = 1 := by
  simp only [average, one_mul]
  exact div_self total_pos.ne'

theorem pairing_scale (r : ℝ) (u v : Sphere → ℝ) :
    pairing u (fun p => r * v p) = r * pairing u v := by
  unfold pairing
  simp_rw [mul_left_comm (u _) r (v _)]
  exact average_scale _ _

theorem green_swap {H : Sphere → ℝ} (hu : Smooth u) (hv : Smooth v)
    (hF : Smooth F) (hH : Smooth H)
    (h : ∀ p, L v true p = F (chart true p))
    (g : ∀ p, L u true p = H (chart true p)) :
    pairing u F = pairing v H := by
  rw [green hu hv hF h, green hv hu hH g]
  simp_rw [G_comm u v]

theorem eigenfunction_orthogonality (hu : Smooth u) (hv : Smooth v)
    {a b : ℝ} (ha : ∀ p, L u true p = -a * u (chart true p))
    (hb : ∀ p, L v true p = -b * v (chart true p)) (hab : a ≠ b) :
    pairing u v = 0 := by
  have h := green_swap hu hv (hv.scale (-b)) (hu.scale (-a)) hb ha
  rw [pairing_scale, pairing_scale, pairing_comm v u] at h
  exact (mul_eq_zero.mp (show (a-b) * pairing u v = 0 by linarith)).resolve_left (sub_ne_zero.mpr hab)

end ProofAtlas.Nirenberg.Surface
