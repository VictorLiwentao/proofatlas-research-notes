module

public import ProofAtlas.Nirenberg.Polar
public import ProofAtlas.Nirenberg.Upper

/-! # Identification of both finite polarized tables on the sphere -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.Series

open Surface Harmonic Harmonic.Sobolev Product

variable {n : ℕ}

theorem coeff_polar {f g : Sphere → ℝ} (hf : Smooth f) (hg : Smooth g) (i : Mode) :
    coefficient (polar f g) i = coefficient (f*g) i + coefficient (f*lapSphere g) i +
      coefficient (lapSphere f*g) i - 1/2 * (-eigen i * coefficient (f*g) i) := by
  have ha : Smooth (f*g) := hf.mul hg
  have hb : Smooth (f*lapSphere g) := hf.mul (smooth_lapSphere hg)
  have hc : Smooth (lapSphere f*g) := (smooth_lapSphere hf).mul hg
  have hab : Smooth (f*g + f*lapSphere g) := ha.add hb
  have habc : Smooth (f*g + f*lapSphere g + lapSphere f*g) := hab.add hc
  have hd : Smooth ((1/2:ℝ) • lapSphere (f*g)) := (smooth_lapSphere ha).scale _
  rw [← coefficient_lap ha (smooth_lapSphere ha) (isLap ha) i]
  unfold coefficient polar
  rw [pairing_sub (smooth_Yhat _) habc hd, pairing_add (smooth_Yhat _) hab hc,
    pairing_add (smooth_Yhat _) ha hb, pairing_smul]

theorem polar_series (n : ℕ) (f g : Coeff) (i : Mode) :
    coefficient (polar (synth n f) (synth n g)) i =
      ∑ p ∈ modes n, ∑ q ∈ modes n,
        ((1 + eigen i / 2 - eigen p - eigen q) * gaunt i p q) * (f p * g q) := by
  rw [coeff_polar (smooth_synth n f) (smooth_synth n g),
    IsLap.unique (isLap (smooth_synth n f)) (lap_synth n f),
    IsLap.unique (isLap (smooth_synth n g)) (lap_synth n g),
    coefficient_mul, coefficient_mul, coefficient_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  unfold lapCoeffs
  ring

theorem symmetrize {I : Type*} [Fintype I] (A : I → I → ℝ)
    (hA : ∀ i j, A i j = A j i) (f g : I → ℝ) :
    (∑ i, ∑ j, A i j * ((f i * g j + f j * g i) / 2)) =
      ∑ i, ∑ j, A i j * (f i * g j) := by
  let M := fun i j => A i j * (f i * g j)
  calc
    _ = ∑ i, ∑ j, (M i j + M j i) / 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold M
      rw [hA j i]
      ring
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => M j i)]
      unfold M
      ring

theorem sum_pairs (n : ℕ) (A : Mode → Mode → ℝ) :
    (∑ i : Coherent.Mode n, ∑ j : Coherent.Mode n, A (incl i) (incl j)) =
      ∑ i ∈ modes n, ∑ j ∈ modes n, A i j := by
  rw [← sum_modes (n := n) (fun i => ∑ j ∈ modes n, A i j)]
  exact Finset.sum_congr rfl fun i _ => sum_modes (A (incl i))

def extend (x : Coherent.Mode n → ℝ) (i : Mode) :=
  if h : i.1 ≤ n then x ⟨⟨i.1, Nat.lt_succ_of_le h⟩,i.2⟩ else 0

theorem extend_incl (x : Coherent.Mode n → ℝ) (i : Coherent.Mode n) :
    extend x (incl i) = x i := by
  rw [extend,dite_eq_left (mem_modes.mp (incl_mem i))]
  rfl

theorem rPair_real (x y : Coherent.Mode (2*n) → ℝ) (i : Coherent.Mode (4*n)) :
    (table gaunt 0 n).rProduct.apply x y i =
    coefficient (polar (synth (2*n) (extend x)) (synth (2*n) (extend y))) (incl i) := by
  let A := fun p q => (1 + eigen (incl i) / 2 - eigen p - eigen q) * gaunt (incl i) p q
  have hA (p q : Mode) : A p q = A q p := by
    unfold A
    rw [gaunt_comm _ q p]
    ring
  rw [polar_series, ← sum_pairs (2*n) (fun p q => A p q * (extend x p * extend y q))]
  simp only [extend_incl]
  exact symmetrize (fun p q => A (incl p) (incl q)) (fun p q => hA _ _) x y


def decode (x : Option (Coherent.Mode n) → ℝ) := synth n (unpack n x)

theorem decode_mem (x : Option (Coherent.Mode n) → ℝ) : decode x ∈ space n :=
  synth_mem _ _

theorem vPair_real (x y : Option (Coherent.Mode n) → ℝ) (i : Coherent.Mode (2*n)) (hn : 0 < n) :
    ((table gaunt 0 n).vProduct n).apply x y i =
      coefficient ((fun _ => Data.a n x * Data.a n y) + decode x * decode y) (incl i) := by
  let A := gaunt (incl i)
  have h (z : Option (Coherent.Mode n) → ℝ) (j : Coherent.Mode n) :
      (table gaunt 0 n).c n z j = unpack n z (incl j) := by
    rw [← translation_c gaunt 0 (Data.a n z) (unpack n z) hn, unpack_translation _ hn]
  have h' : Smooth (decode x * decode y) := smooth_mem (mul_mem (decode_mem _) (decode_mem _))
  rw [coefficient, pairing_add (smooth_Yhat _) (smooth_const _) h']
  change (table gaunt 0 n).vPair n x y i =
    coefficient (fun _ => Data.a n x * Data.a n y) (incl i) +
      coefficient (synth n (unpack n x) * synth n (unpack n y)) (incl i)
  rw [Data.vPair, coefficient_const, coefficient_mul,
    ← sum_pairs n (fun p q => A p q * (unpack n x p * unpack n y q))]
  simp only [h,zeroMode_iff]
  congr 1
  exact symmetrize (fun p q => A (incl p) (incl q)) (fun _ _ => gaunt_comm _ _ _)
    (fun p => unpack n x (incl p)) (fun q => unpack n y (incl q))

theorem strong_in (x : Option (Coherent.Mode n) → ℝ) (hn : 0 < n) :
    size (Coherent.strongWeight n) x = Data.a n x ^ 2 + normSq 2 n (decode x) := by
  rw [normSq,decode,coefficient_synth,unpack_proj,← translation_strong _ _ hn, unpack_translation _ hn]

theorem weak_in (x : Option (Coherent.Mode n) → ℝ) (hn : 0 < n) :
    size (Coherent.weakWeight n) x = Data.a n x ^ 2 + normSq 1 n (decode x) := by
  rw [normSq,decode,coefficient_synth,unpack_proj]
  conv_lhs => rw [← unpack_translation x hn]
  unfold size
  rw [Fintype.sum_option, ← sum_modes (n := n) (fun i => weight i^1 * unpack n x i ^ 2)]
  congr 1
  · simp only [Coherent.weakWeight, translation]
    field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (weight (incl i))⁻¹ / (n:ℝ)^2 * (n * weight (incl i) * unpack n x (incl i))^2 = _
    have := weight_pos (incl i)
    field_simp

theorem mid_size (k : ℕ) (x : Coherent.Mode n → ℝ) :
    size (fun i => weight (incl i) ^ k) x = normSq k n (synth n (extend x)) := by
  unfold size normSq
  rw [coefficient_synth, ← sum_modes (n := n) (fun i => weight i ^ k * proj n (extend x) i ^ 2)]
  exact Finset.sum_congr rfl fun i _ => by rw [proj, ite_eq_left (incl_mem i), extend_incl]

theorem mid_coeff (k n : ℕ) (f : Sphere → ℝ) :
    size (fun i : Coherent.Mode n => weight (incl i) ^ k) (fun i => coefficient f (incl i)) =
      normSq k n f :=
  sum_modes (fun i => weight i ^ k * coefficient f i ^ 2)

theorem dual_coeff (n : ℕ) (f : Sphere → ℝ) :
    size (table gaunt 0 n).dual (fun i => coefficient f (incl i)) = negNorm (4*n) f := by
  unfold size negNorm
  rw [← sum_modes (n := 4*n) (fun i => coefficient f i ^ 2 / weight i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_inv_mul]
  rfl

end ProofAtlas.Nirenberg.Spectral.Series
