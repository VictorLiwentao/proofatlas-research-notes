module

public import ProofAtlas.Nirenberg.Extrema

/-!
# Parametrizing the reciprocal factors by squares

For every nonnegative t below β(K), choose v with t < min v. A smooth
square root is constructed only on this strict domain. The converse with a
strictly larger reward gives an exact characterization of strict floors.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg

variable {v w : Sphere → ℝ}

theorem Smooth.add (hv : Smooth v) (hw : Smooth w) : Smooth (fun s => v s + w s) := by
  rw [smooth_iff_reg] at *
  exact fun c n => (hv c n).add (hw c n)

theorem Smooth.mul (hv : Smooth v) (hw : Smooth w) : Smooth (fun s => v s * w s) := by
  rw [smooth_iff_reg] at *
  exact fun c n => (hv c n).mul (hw c n)

theorem Smooth.neg (hv : Smooth v) : Smooth (fun s => -v s) := by
  rw [smooth_iff_reg] at *
  exact fun c n => (hv c n).neg

theorem Smooth.exp (hv : Smooth v) : Smooth (fun s => Real.exp (v s)) := by
  rw [smooth_iff_reg] at *
  exact fun c n => (hv c n).exp

theorem Smooth.sqrt (hv : Smooth v) (hp : ∀ s, 0 < v s) :
    Smooth (fun s => Real.sqrt (v s)) := by
  have hs := ((smooth_const (1/2)).mul (hv.negLog hp).neg).exp
  have he : (fun s => Real.sqrt (v s)) =
      fun s => Real.exp (1/2 * - -Real.log (v s)) := by
    ext s
    rw [neg_neg]
    rw [← Real.sqrt_sq (Real.exp_pos (1/2 * Real.log (v s))).le, sq, ← Real.exp_add,
      show 1/2 * Real.log (v s) + 1/2 * Real.log (v s) = Real.log (v s) by ring,
      Real.exp_log (hp s)]
  rw [he]
  exact hs

def profile (a : ℝ) (w : Sphere → ℝ) (s : Sphere) : ℝ := a^2 + (w s)^2

theorem Smooth.profile (hw : Smooth w) (a : ℝ) : Smooth (Nirenberg.profile a w) := by
  unfold Nirenberg.profile
  simpa only [sq] using (smooth_const (a*a)).add (hw.mul hw)

theorem profile_ge (a : ℝ) (w : Sphere → ℝ) (s : Sphere) : a^2 ≤ profile a w s :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem profile_floor (a : ℝ) (hw : Smooth w) : a^2 ≤ minimum (profile a w) := by
  obtain ⟨s,hs⟩ := (hw.profile a).minimum_attained
  exact (profile_ge a w s).trans hs.le

theorem profile_of_floor {t : ℝ} (ht : 0 ≤ t) (hv : Smooth v) (hm : t < minimum v) :
    ∃ w, Smooth w ∧ (∀ s, 0 < w s) ∧ profile (Real.sqrt t) w = v := by
  have hs : Smooth (fun s => v s - t) := by simpa only [sub_eq_add_neg] using hv.add (smooth_const (-t))
  have hp (s) : 0 < v s - t := sub_pos.mpr (hm.trans_le (hv.minimum_le s))
  refine ⟨_, hs.sqrt hp, fun s => Real.sqrt_pos.mpr (hp s), ?_⟩
  ext s
  rw [profile, Real.sq_sqrt ht, Real.sq_sqrt (hp s).le]
  ring

def R (a : ℝ) (w : Sphere → ℝ) (c : Bool) (p : Plane) : ℝ :=
  Q (profile a w ∘ chart c) p

theorem profile_solves {K : Sphere → ℝ} {a : ℝ} (ha : 0 < a ^ 2)
    (hw : Smooth w) (he : ∀ c p, R a w c p = K (chart c p)) :
    Solves K (profile a w) :=
  ⟨hw.profile a, fun s => ha.trans_le (profile_ge a w s), he⟩

/-- The lower bound input in §4 is available at the exact requested floor. -/
theorem exact_profile {K : Sphere → ℝ} (hK : Smooth K) {t : ℝ} (ht : 0 ≤ t)
    (hb : t < beta K) :
    ∃ w, Smooth w ∧ (∀ s, 0 < w s) ∧ ∀ c p, R (Real.sqrt t) w c p = K (chart c p) := by
  obtain ⟨v,hv,hm⟩ := (lt_beta_iff hK ht).mp hb
  obtain ⟨w,hw,hp,he⟩ := profile_of_floor ht hv.1 hm
  exact ⟨w,hw,hp,fun c p => by rw [R, he]; exact hv.2.2 c p⟩

theorem lt_beta_iff_profile {K : Sphere → ℝ} (hK : Smooth K) {t : ℝ} (ht : 0 ≤ t) :
    t < beta K ↔ ∃ a w, t < a^2 ∧ Smooth w ∧ ∀ c p, R a w c p = K (chart c p) := by
  constructor
  · intro hb
    obtain ⟨b,htb,hb'⟩ := exists_between hb
    obtain ⟨w,hw,_,he⟩ := exact_profile hK (ht.trans htb.le) hb'
    exact ⟨Real.sqrt b, w, by rwa [Real.sq_sqrt (ht.trans htb.le)], hw, he⟩
  · rintro ⟨a,w,ha,hw,he⟩
    exact ha.trans_le ((profile_floor a hw).trans
      ((profile_solves (ht.trans_lt ha) hw he).minimum_le_beta hK))

end ProofAtlas.Nirenberg
