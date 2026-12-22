module

public import ProofAtlas.LiebOxford.Formula
public import Mathlib.Data.Rat.Lemmas

/-!
# Bit bounds for the maximum-score computation in §7.2

The bounds below concern exact integers, with a sign bit for the numerator.
They apply to the score of one array, including the two nested pair sums,
without computing powers of the scores.
-/

@[expose] public section
namespace ProofAtlas.LiebOxford

def Fits (q : ℚ) (b : ℕ) : Prop := q.num.natAbs ≤ 2^b ∧ q.den ≤ 2^b

namespace Fits
variable {x y : ℚ} {a b : ℕ}

theorem mono (h : Fits x a) (hab : a ≤ b) : Fits x b :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) hab),
   h.2.trans (Nat.pow_le_pow_right (by decide) hab)⟩

theorem zero (b : ℕ) : Fits 0 b := by
  simp only [Fits, Rat.num_zero,Rat.den_zero]
  exact ⟨Nat.zero_le _,by exact Nat.one_le_pow _ _ (by decide)⟩

theorem one (b : ℕ) : Fits 1 b := by
  have h : 1 ≤ (2:ℕ)^b := by exact Nat.one_le_pow _ _ (by decide)
  simpa [Fits] using h

theorem nat (m : ℕ) : Fits m m := by
  have h : 1 ≤ (2:ℕ)^m := by exact Nat.one_le_pow _ _ (by decide)
  simpa [Fits] using And.intro (Nat.lt_two_pow_self (n := m)).le h

theorem mul (hx : Fits x a) (hy : Fits y b) : Fits (x*y) (a+b) := by
  rw [Fits,Rat.num_mul,Rat.den_mul,pow_add]
  constructor
  · apply (Int.natAbs_ediv_le_natAbs ..).trans
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx.1 hy.1
  exact (Nat.div_le_self ..).trans (Nat.mul_le_mul hx.2 hy.2)

theorem inv (hx : Fits x a) : Fits x⁻¹ a := by
  rw [Fits,Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_natCast]
  constructor
  · have hs : x.num.sign.natAbs ≤ 1 := by
      rcases Int.sign_trichotomy x.num with h|h|h <;> simp [h]
    simpa using (Nat.mul_le_mul hs hx.2)
  split
  · exact Nat.one_le_pow _ _ (by decide)
  exact hx.1

theorem div (hx : Fits x a) (hy : Fits y b) : Fits (x/y) (a+b) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem neg (hx : Fits x a) : Fits (-x) a := by simpa [Fits] using hx

theorem add (hx : Fits x a) (hy : Fits y b) : Fits (x+y) (a+b+1) := by
  rw [Fits,Rat.num_add,Rat.den_add,pow_succ,pow_add,mul_two]
  constructor
  · apply (Int.natAbs_ediv_le_natAbs ..).trans
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,mul_comm y.num.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)
  exact (Nat.div_le_self ..).trans ((Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_add_right ..))

theorem sub (hx : Fits x a) (hy : Fits y b) : Fits (x-y) (a+b+1) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem max (hx : Fits x a) (hy : Fits y b) : Fits (Max.max x y) (a+b) := by
  rw [max_def]
  split
  · exact hy.mono (Nat.le_add_left ..)
  · exact hx.mono (Nat.le_add_right ..)

theorem sq (hx : Fits x a) : Fits (x^2) (a+a) := by rw [pow_two]; exact hx.mul hx

theorem partialSum {ι : Type*} (s : Finset ι) {f : ι → ℚ} (h : ∀ i, Fits (f i) a) :
    Fits (∑ i ∈ s, f i) (s.card * (a+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    exact ((h i).add ih).mono (by rw [Nat.add_mul]; omega)

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℚ} (h : ∀ i, Fits (f i) a) :
    Fits (∑ i, f i) (Fintype.card ι * (a+1)) :=
  partialSum Finset.univ h

end Fits

namespace Grid
variable (g : Grid) (w : g.Word) {H S : ℕ}

private theorem side_dist (a b : Fin g.side) : Nat.dist a b ≤ g.side := by
  unfold Nat.dist
  omega

def radiusBits (H : ℕ) : ℕ := H + (g.side^2 + g.side^2 + g.side^2)

def directBits (H S : ℕ) : ℕ :=
  (g.radiusBits H + (3+H) + 1) + (2+S) + 1

def pairBits (H S : ℕ) : ℕ :=
  (S+2) + (g.radiusBits H + (2+H) + 1)

theorem radius_fits (hh : Fits g.h H) (i j : g.Cell) :
    Fits (g.radius i j) (g.radiusBits H) := by
  refine hh.mul ((Fits.nat _).mono ((Nat.sqrt_le_self _).trans ?_))
  exact Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left (g.side_dist i.1 j.1) _)
    (Nat.pow_le_pow_left (g.side_dist i.2.1 j.2.1) _))
    (Nat.pow_le_pow_left (g.side_dist i.2.2 j.2.2) _)

theorem A_fits (hh : Fits g.h H) (hs : Fits g.s S) (i j : g.Cell) :
    Fits (g.A i j) (g.directBits H S) := by
  have h₃ : Fits 3 3 := by unfold Fits; decide
  have h₂ : Fits 2 2 := by unfold Fits; decide
  rw [A,one_div]
  exact ((((g.radius_fits hh i j).add (h₃.mul hh)).add (h₂.mul hs))).inv

theorem B_fits (hh : Fits g.h H) (hs : Fits g.s S) (i j : g.Cell) :
    Fits (g.B i j) (g.pairBits H S) := by
  have h₂ : Fits 2 2 := by unfold Fits; decide
  rw [B,one_div]
  exact ((hs.div h₂).max ((g.radius_fits hh i j).sub (h₂.mul hh))).inv

theorem count_bound (i : g.Cell) : g.count w i ≤ g.Q * g.K := by
  unfold count
  apply le_trans (b := ∑ _a : Fin g.Q, ∑ _u : Fin g.K, (1:ℕ))
  · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split <;> decide
  simp

def pairSumBits (H S : ℕ) :=
  g.Q * (g.K * (g.K * (g.pairBits H S + 1) + 1) + 1)

def directSumBits (H S : ℕ) :=
  let d := g.side * (g.side * g.side)
  d * (d * (g.Q*g.K + g.Q*g.K + g.directBits H S + 1) + 1)

theorem pairSum_fits (hh : Fits g.h H) (hs : Fits g.s S) :
    Fits (g.pairSum w) (g.pairSumBits H S) := by
  have hb (i j : Option g.Cell) : Fits (g.pair i j) (g.pairBits H S) := by
    cases i <;> cases j <;> first | exact Fits.zero _ | exact g.B_fits hh hs _ _
  have hv (a : Fin g.Q) (u v : Fin g.K) :
      Fits (if u < v then g.pair (w a u) (w a v) else 0) (g.pairBits H S) := by
    split
    · exact hb _ _
    · exact Fits.zero _
  simpa only [Fintype.card_fin,pairSum,pairSumBits] using
    (Fits.sum fun a => Fits.sum fun u => Fits.sum (hv a u))

theorem count_fits (i : g.Cell) : Fits (g.count w i) (g.Q * g.K) :=
  (Fits.nat _).mono (g.count_bound w i)

theorem directSum_fits (hh : Fits g.h H) (hs : Fits g.s S) :
    Fits (g.directSum w) (g.directSumBits H S) := by
  simpa only [directSum,directSumBits,Cell,Fintype.card_prod,Fintype.card_fin] using
    (Fits.sum fun i => Fits.sum fun j =>
      ((g.count_fits w i).mul (g.count_fits w j)).mul (g.A_fits hh hs i j))

def energyBits (H S : ℕ) :=
  (g.directSumBits H S + (2+(g.Q+g.Q))) + (g.pairSumBits H S + g.Q) + 1

def densityBits (H : ℕ) :=
  g.side * (g.side * g.side) * (g.Q*g.K + g.Q^2 * (g.Q*g.K) + 1) + (H+(g.Q+g.Q))

theorem G_fits (hh : Fits g.h H) (hs : Fits g.s S) :
    Fits (g.G w) (g.energyBits H S) :=
  ((g.directSum_fits w hh hs).div ((show Fits 2 2 by unfold Fits; decide).mul (Fits.nat g.Q).sq)).sub
    ((g.pairSum_fits w hh hs).div (Fits.nat g.Q))

theorem Hhat_fits (hh : Fits g.h H) : Fits (g.Hhat w) (g.densityBits H) := by
  have hc (i : g.Cell) :
      Fits (ceilCubeRoot (g.Q^2 * g.count w i)) (g.Q^2 * (g.Q*g.K)) := by
    refine (Fits.nat _).mono ((ceilCubeRoot_le_iff ..).mpr ?_)
    exact (Nat.mul_le_mul_left _ (g.count_bound w i)).trans (Nat.le_self_pow (by decide) _)
  simpa only [Hhat,densityBits,Cell,Fintype.card_prod,Fintype.card_fin] using
    (Fits.sum fun i => (g.count_fits w i).mul (hc i)).div (hh.mul (Fits.nat g.Q).sq)

theorem score_size (hh : Fits g.h H) (hs : Fits g.s S) :
    Fits (g.score w) (g.energyBits H S + g.densityBits H) := by
  have h := (g.G_fits w hh hs).max (Fits.zero 0)
  rw [Nat.add_zero] at h
  exact h.div (g.Hhat_fits w hh)

end Grid

/-- A polynomial in the inverse precision parameter t. The final sign and
leading binary digits each require at most one additional bit. -/
def scoreBits (t : ℕ) : ℕ :=
  let H := 32*t^11
  let S := t^2
  let s := 32*t^18
  let d := s*(s*s)
  let K := 3*t^3
  let Q := K*(s^3+1)*t^6
  let R := H + (s^2+s^2+s^2)
  let A := (R+(3+H)+1)+(2+S)+1
  let B := (S+2)+(R+(2+H)+1)
  let D := d*(d*(Q*K+Q*K+A+1)+1)
  let P := Q*(K*(K*(B+1)+1)+1)
  let G := (D+(2+(Q+Q)))+(P+Q)+1
  let J := d*(Q*K+Q^2*(Q*K)+1)+(H+(Q+Q))
  G + J

theorem score_fits (n : ℕ) (w : (level n).Word) :
    Fits ((level n).score w) (scoreBits (2^n)) := by
  have hh : Fits (level n).h (32*(2^n)^11) := by
    have h := (Fits.nat (32*(2^n)^11)).inv
    change Fits (1 / (32 * ((2^n:ℕ):ℚ)^11)) _
    rw [one_div, ← Nat.cast_pow, (show (32:ℚ) = ↑(32:ℕ) by norm_num), ← Nat.cast_mul]
    exact h
  have hs : Fits (level n).s ((2^n)^2) := by
    change Fits (1 / ((2^n:ℕ):ℚ)^2) _
    rw [one_div, ← Nat.cast_pow]
    exact (Fits.nat ((2^n)^2)).inv
  exact (level n).score_size w hh hs

end ProofAtlas.LiebOxford
