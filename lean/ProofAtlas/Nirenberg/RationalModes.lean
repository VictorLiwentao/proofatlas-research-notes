module

public import ProofAtlas.Nirenberg.Monomials
public import ProofAtlas.Nirenberg.Gaunt
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Computing the fixed Gaunt coefficients

Represent a polynomial by a list of rational multiples of coordinate words.
No reduction modulo the sphere equation or collection of like terms is needed.
After integration only the normalizing square roots remain.
-/

@[expose] public section
namespace ProofAtlas.Nirenberg.Harmonic.Exact

open Surface

abbrev Poly := List (ℚ × Word)

def scale (r : ℚ) (p : Poly) : Poly := p.map fun a => (r*a.1, a.2)

def timesTerm (a : ℚ × Word) (q : Poly) : Poly :=
  q.map fun b => (a.1*b.1, a.2 ++ b.2)

def times : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => timesTerm a q ++ times p q

def varPoly (i : Fin 3) : Poly := [(1,[i])]

def avg (p : Poly) : ℚ := (p.map fun a => a.1 * moment a.2).sum

noncomputable def eval (p : Poly) (s : Sphere) : ℝ :=
  (p.map fun a => (a.1:ℝ) * mono a.2 s).sum

theorem eval_nil : eval [] = fun _ => 0 := rfl

theorem eval_cons (a : ℚ × Word) (p : Poly) :
    eval (a::p) = fun s => (a.1:ℝ) * mono a.2 s + eval p s := rfl

theorem smooth_eval (p : Poly) : Smooth (eval p) := by
  induction p with
  | nil => exact smooth_const _
  | cons a p ih => exact ((smooth_mono a.2).scale (a.1:ℝ)).add ih

theorem average_eval (p : Poly) : average (eval p) = (avg p : ℝ) := by
  induction p with
  | nil => simp [eval_nil, avg, average]
  | cons a p ih =>
    rw [eval_cons, average_add ((smooth_mono _).scale _) (smooth_eval _),
      average_scale, average_mono, ih]
    simp [avg]

theorem eval_append (p q : Poly) (s : Sphere) :
    eval (p ++ q) s = eval p s + eval q s := by simp [eval]

theorem eval_var (i : Fin 3) (s : Sphere) : eval (varPoly i) s = coord3 i s := by
  simp [varPoly, eval_cons, mono_cons, eval_nil]

theorem eval_scale (r : ℚ) (p : Poly) (s : Sphere) :
    eval (scale r p) s = (r:ℝ) * eval p s := by
  induction p with
  | nil => simp [scale, eval_nil]
  | cons a p ih =>
    change eval ((r*a.1,a.2)::scale r p) s = _
    simp only [eval_cons, ih]
    push_cast
    ring

theorem eval_timesTerm (a : ℚ × Word) (q : Poly) (s : Sphere) :
    eval (timesTerm a q) s = (a.1:ℝ) * mono a.2 s * eval q s := by
  induction q with
  | nil => simp [timesTerm, eval_nil]
  | cons b q ih =>
    change eval ((a.1*b.1,a.2 ++ b.2)::timesTerm a q) s = _
    simp only [eval_cons, ih]
    simp only [mono, List.map_append, List.prod_append, Rat.cast_mul]
    ring

theorem eval_times (p q : Poly) (s : Sphere) :
    eval (times p q) s = eval p s * eval q s := by
  induction p with
  | nil => simp [times, eval_nil]
  | cons a p ih =>
    rw [times, eval_append, eval_timesTerm, ih, eval_cons]
    ring

def sectorRat : ℕ → Poly × Poly
  | 0 => ([(1,[])],[])
  | m+1 =>
    let t := sectorRat m
    (times (varPoly 0) t.1 ++ scale (-1) (times (varPoly 1) t.2),
     times (varPoly 1) t.1 ++ times (varPoly 0) t.2)

theorem eval_sector (m : ℕ) (s : Sphere) :
    eval (sectorRat m).1 s = (sector m).1 s ∧ eval (sectorRat m).2 s = (sector m).2 s := by
  induction m with
  | zero => simp [sectorRat, sector, eval_nil, eval_cons]
  | succ m ih =>
    simp [sectorRat, sector, eval_append, eval_scale, eval_times, eval_var, coord3,
      ih.1, ih.2, sub_eq_add_neg]

structure RatLevel where
  F : Poly
  W : Poly
  d : ℚ

def towerRat (m : ℕ) (b : Bool) : ℕ → RatLevel
  | 0 => ⟨if b then (sectorRat m).1 else (sectorRat m).2, [], 0⟩
  | j+1 =>
    let t := towerRat m b j
    let k := (m:ℚ) + j
    let d := 1 + (2*k-1) * t.d / (2*k+1)
    ⟨times (varPoly 2) t.F ++ scale (-(2*k+1)⁻¹) t.W, scale d t.F, d⟩

theorem eval_tower (m : ℕ) (b : Bool) (j : ℕ) (s : Sphere) :
    eval (towerRat m b j).F s = (tower m b j).F s ∧
    eval (towerRat m b j).W s = (tower m b j).W s ∧
    ((towerRat m b j).d : ℝ) = (tower m b j).d := by
  induction j with
  | zero =>
    cases b <;> simp [towerRat, tower, eval_nil, (eval_sector m s).1, (eval_sector m s).2]
  | succ j ih =>
    simp [towerRat, tower, Level.up, nextD, eval_append, eval_scale, eval_times,
      eval_var, coord3, ih.1, ih.2.1, ih.2.2, sub_eq_add_neg]

def mode (i : Mode) : Poly :=
  let l := i.1
  let a := i.2.val
  if a ≤ l then (towerRat a true (l-a)).F
  else (towerRat (a-l) false (l-(a-l))).F

theorem eval_mode (i : Mode) (s : Sphere) : eval (mode i) s = Y i s := by
  unfold mode Y
  dsimp only
  split <;> exact (eval_tower _ _ _ s).1

def square (i : Mode) := avg (times (mode i) (mode i))
def triple (i p q : Mode) := avg (times (mode i) (times (mode p) (mode q)))

theorem square_eq (i : Mode) : (square i : ℝ) = pairing (Y i) (Y i) := by
  unfold square pairing
  rw [← average_eval]
  apply congrArg average
  funext s
  rw [eval_times, eval_mode]

theorem triple_eq (i p q : Mode) :
    (triple i p q : ℝ) = average (fun s => Y i s * (Y p s * Y q s)) := by
  unfold triple
  rw [← average_eval]
  apply congrArg average
  funext s
  rw [eval_times, eval_times, eval_mode, eval_mode, eval_mode]

theorem gaunt_eq (i p q : Mode) :
    gaunt i p q = (triple i p q:ℝ) /
      (Real.sqrt (square i) * Real.sqrt (square p) * Real.sqrt (square q)) := by
  rw [triple_eq, square_eq, square_eq, square_eq, div_eq_mul_inv, mul_comm, ← average_scale]
  unfold gaunt coefficient Yhat Ynorm pairing
  apply congrArg average
  funext s
  simp only [Pi.mul_apply, mul_inv_rev]
  ring

theorem algebraic_rat (r : ℚ) : IsAlgebraic ℚ (r:ℝ) := by
  exact isAlgebraic_algebraMap r

theorem algebraic_norm (i : Mode) : IsAlgebraic ℚ (Real.sqrt (square i)) := by
  apply IsAlgebraic.of_pow (by decide : 0 < (2:ℕ))
  rw [Real.sq_sqrt (by rw [square_eq]; exact (pairing_Y_pos i).le)]
  exact algebraic_rat _

theorem gaunt_algebraic (i p q : Mode) : IsAlgebraic ℚ (gaunt i p q) := by
  rw [gaunt_eq, ← mem_algebraicClosure_iff]
  apply div_mem
  · exact mem_algebraicClosure_iff.mpr (algebraic_rat _)
  · exact mem_algebraicClosure_iff.mpr (((algebraic_norm i).mul
      (algebraic_norm p)).mul (algebraic_norm q))

end ProofAtlas.Nirenberg.Harmonic.Exact
