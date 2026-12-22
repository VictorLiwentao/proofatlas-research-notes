module

public import ProofAtlas.LiebOxford.Moments
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

/-!
# Lieb–Oxford finite expression, §2

A cell is a triple of indices. An array is a function from rows and slots to
optional cells, so the sums include arbitrary multiplicities, empty slots and
diagonal direct terms. All operations in the definition of `b` are computable.
-/

@[expose] public section

namespace ProofAtlas.LiebOxford

open Finset

/-- Upward rounding, including at zero. -/
def ceilCubeRoot (m : ℕ) : ℕ :=
  Nat.find (show ∃ j : ℕ, m ≤ j ^ 3 from ⟨m, Nat.le_self_pow (by decide) _⟩)

theorem ceilCubeRoot_le_iff (m j : ℕ) : ceilCubeRoot m ≤ j ↔ m ≤ j ^ 3 := by
  rw [ceilCubeRoot, Nat.find_le_iff]
  exact ⟨fun ⟨k, hkj, hk⟩ => hk.trans (Nat.pow_le_pow_left hkj _), fun h => ⟨j, le_rfl, h⟩⟩

@[simp] theorem ceilCubeRoot_cube (m : ℕ) : ceilCubeRoot (m ^ 3) = m := by
  apply eq_of_forall_ge_iff
  intro j
  rw [ceilCubeRoot_le_iff, Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)]

/-- Parameters for the grid and the moment estimate. -/
structure Grid where
  t : ℕ
  side : ℕ
  K : ℕ
  Q : ℕ
  h : ℚ
  s : ℚ
  ht : 0 < t
  hside : 0 < side
  hK : 0 < K
  hQ : 1 < Q
  hh : 0 < h
  hs : 0 < s

/-- The paper uses n ≥ 1. The arithmetic also makes sense at n = 0. -/
def level (n : ℕ) : Grid :=
  let t := 2 ^ n
  let side := 32 * t ^ 18
  let K := 3 * t ^ 3
  { t, side, K
    Q := K * (side ^ 3 + 1) * t ^ 6
    h := 1 / (32 * (t : ℚ) ^ 11)
    s := 1 / (t : ℚ) ^ 2
    ht := by unfold t; positivity
    hside := by unfold side t; positivity
    hK := by unfold K t; positivity
    hQ := by
      have ht : 0 < t := by unfold t; positivity
      have hk : 1 < K := by
        have : 0 < t ^ 3 := by positivity
        unfold K
        omega
      exact hk.trans_le <| (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    hh := by unfold t; positivity
    hs := by unfold t; positivity }

namespace Grid

variable (g : Grid)

abbrev Cell := Fin g.side × Fin g.side × Fin g.side

abbrev Word := Fin g.Q → Fin g.K → Option g.Cell

def bits := Nat.clog 2 (g.side ^ 3 + 1) * g.K * g.Q

def exponent := (16 * g.t) * g.bits

def radius (i j : g.Cell) : ℚ :=
  g.h * Nat.sqrt (Nat.dist i.1 j.1 ^ 2 + Nat.dist i.2.1 j.2.1 ^ 2 + Nat.dist i.2.2 j.2.2 ^ 2)

def A (i j : g.Cell) : ℚ := 1 / (g.radius i j + 3 * g.h + 2 * g.s)

def B (i j : g.Cell) : ℚ := 1 / max (g.s / 2) (g.radius i j - 2 * g.h)

def count (w : g.Word) (i : g.Cell) : ℕ :=
  ∑ a, ∑ u, if w a u = some i then 1 else 0

def pair : Option g.Cell → Option g.Cell → ℚ
  | some i, some j => g.B i j
  | _, _ => 0

def pairSum (w : g.Word) : ℚ :=
  ∑ a, ∑ u, ∑ v, if u < v then g.pair (w a u) (w a v) else 0

def directSum (w : g.Word) : ℚ :=
  ∑ i, ∑ j, (g.count w i : ℚ) * g.count w j * g.A i j

def G (w : g.Word) : ℚ :=
  g.directSum w / (2 * (g.Q : ℚ)^2) - g.pairSum w / g.Q

def Hhat (w : g.Word) : ℚ :=
  (∑ i, (g.count w i : ℚ) * ceilCubeRoot (g.Q^2 * g.count w i)) / (g.h * (g.Q : ℚ)^2)

/-- Division by zero is zero in Lean, giving the specified empty score. -/
def score (w : g.Word) : ℚ := max (g.G w) 0 / g.Hhat w

def quotient : ℚ := moment g.score g.exponent

theorem card_word : Fintype.card g.Word = (g.side ^ 3 + 1) ^ (g.K * g.Q) := by
  simp only [Word, Cell, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, pow_mul]
  ring_nf

theorem card_word_le : Fintype.card g.Word ≤ 2 ^ g.bits := by
  rw [card_word, bits, pow_mul, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _) _

theorem bits_pos : 0 < g.bits := by
  have hs := g.hside
  have hK := g.hK
  have hQ := g.hQ
  have hl : 0 < Nat.clog 2 (g.side ^ 3 + 1) :=
    Nat.clog_pos (by decide) (Nat.lt_add_of_pos_left (by positivity))
  unfold bits
  positivity

theorem Hhat_nonneg (w : g.Word) : 0 ≤ g.Hhat w := by
  have hh := g.hh
  unfold Hhat
  positivity

theorem score_nonneg (w : g.Word) : 0 ≤ g.score w :=
  div_nonneg (le_max_right _ _) (g.Hhat_nonneg w)

@[simp] theorem radius_self (i : g.Cell) : g.radius i i = 0 := by simp [radius]

theorem A_pos (i j : g.Cell) : 0 < g.A i j := by
  have hh := g.hh
  have hs := g.hs
  unfold A radius
  positivity

end Grid

/-- Rational term of the proposed series, with all parameters fixed. -/
def b (n : ℕ) : ℚ := (level n).quotient

end ProofAtlas.LiebOxford
