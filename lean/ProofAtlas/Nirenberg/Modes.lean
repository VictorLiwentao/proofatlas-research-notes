module

public import ProofAtlas.Nirenberg.Geometry
public import ProofAtlas.Nirenberg.Compactness

/-! # Real spherical modes from polynomial recurrences -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic

def x (s : Sphere) : ℝ := s.val.1
def y (s : Sphere) : ℝ := s.val.2.1
def z (s : Sphere) : ℝ := s.val.2.2

/-- Real and imaginary parts of the m-th power of x + iy. -/
def sector : ℕ → (Sphere → ℝ) × (Sphere → ℝ)
  | 0 => (fun _ => 1, fun _ => 0)
  | m+1 =>
    let q := sector m
    (fun s => x s * q.1 s - y s * q.2 s, fun s => y s * q.1 s + x s * q.2 s)

def nextD (k d : ℝ) := 1 + (2*k-1) * d / (2*k+1)

structure Level where
  F : Sphere → ℝ
  W : Sphere → ℝ
  d : ℝ

def Level.up (u : Level) (k : ℝ) : Level where
  F := fun s => z s * u.F s - (2*k+1)⁻¹ * u.W s
  W := fun s => nextD k u.d * u.F s
  d := nextD k u.d

def tower (m : ℕ) (b : Bool) : ℕ → Level
  | 0 => ⟨if b then (sector m).1 else (sector m).2, fun _ => 0, 0⟩
  | j+1 => (tower m b j).up ((m:ℝ) + j)

/-- Real modes of order 0 through ℓ followed by imaginary modes of order
1 through ℓ. The polynomial representatives here are unnormalized. -/
def Y (i : Mode) : Sphere → ℝ :=
  let l := i.1
  let a := i.2.val
  if a ≤ l then (tower a true (l-a)).F
  else (tower (a-l) false (l-(a-l))).F

end ProofAtlas.Nirenberg.Harmonic
