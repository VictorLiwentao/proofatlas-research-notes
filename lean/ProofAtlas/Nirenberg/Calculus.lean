module

public import ProofAtlas.Nirenberg.Profile

/-! # Product and gradient identities on the fixed sphere -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg

def gradPair (f g : Plane → ℝ) (p : Plane) : ℝ :=
  den p ^ 2 / 4 * (D true f p * D true g p + D false f p * D false g p)

def L (f : Sphere → ℝ) (c : Bool) (p : Plane) : ℝ := lap (f ∘ chart c) p

def G (f g : Sphere → ℝ) (c : Bool) (p : Plane) : ℝ :=
  gradPair (f ∘ chart c) (g ∘ chart c) p

namespace Reg
variable {f g : Plane → ℝ} {n : ℕ}

theorem D_add (hf : Reg n f) (hg : Reg n g) (a : Bool) :
    D a (fun p => f p + g p) = fun p => D a f p + D a g p :=
  funext fun p => ((hf.diff a p).fun_add (hg.diff a p)).deriv

theorem D_mul (hf : Reg n f) (hg : Reg n g) (a : Bool) :
    D a (fun p => f p * g p) = fun p => D a f p * g p + f p * D a g p := by
  ext p
  rw [D, ((hf.diff a p).fun_mul (hg.diff a p)).deriv, step_zero]

theorem D2_mul (hf : Reg 1 f) (hg : Reg 1 g) (a : Bool) :
    D a (D a (fun p => f p * g p)) =
      fun p => D a (D a f) p * g p + 2 * D a f p * D a g p + f p * D a (D a g) p := by
  have hf' := hf.deriv (Nat.zero_lt_succ 0) a
  have hg' := hg.deriv (Nat.zero_lt_succ 0) a
  have hf0 := hf.lower (Nat.zero_le _)
  have hg0 := hg.lower (Nat.zero_le _)
  rw [hf.D_mul hg, (hf'.mul hg0).D_add (hf0.mul hg'), hf'.D_mul hg0, hf0.D_mul hg']
  ext
  ring

theorem const (n : ℕ) (b : ℝ) : Reg n (fun _ => b) :=
  (smooth_iff_reg _).mp (smooth_const b) true n

end Reg

variable {f g : Sphere → ℝ}

theorem Smooth.reg (hf : Smooth f) (c : Bool) (n : ℕ) : Reg n (f ∘ chart c) :=
  (smooth_iff_reg _).mp hf c n

theorem Smooth.sub (hf : Smooth f) (hg : Smooth g) : Smooth (fun s => f s - g s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Smooth.scale (hf : Smooth f) (r : ℝ) : Smooth (fun s => r * f s) :=
  (smooth_const r).mul hf

theorem L_add (hf : Smooth f) (hg : Smooth g) (c : Bool) (p : Plane) :
    L (fun s => f s + g s) c p = L f c p + L g c p := by
  have h (a : Bool) : D a (D a ((fun s => f s + g s) ∘ chart c)) =
      fun p => D a (D a (f ∘ chart c)) p + D a (D a (g ∘ chart c)) p := by
    change D a (D a (fun q => (f ∘ chart c) q + (g ∘ chart c) q)) = _
    rw [(hf.reg c 1).D_add (hg.reg c 1)]
    exact ((hf.reg c 1).deriv (Nat.zero_lt_succ 0) a).D_add
      ((hg.reg c 1).deriv (Nat.zero_lt_succ 0) a) a
  unfold L lap
  rw [h, h]
  ring

theorem L_mul (hf : Smooth f) (hg : Smooth g) (c : Bool) (p : Plane) :
    L (fun s => f s * g s) c p =
      L f c p * g (chart c p) + 2 * G f g c p + f (chart c p) * L g c p := by
  unfold L lap G gradPair
  change den p ^ 2 / 4 * (D true (D true (fun q => (f ∘ chart c) q * (g ∘ chart c) q)) p +
    D false (D false (fun q => (f ∘ chart c) q * (g ∘ chart c) q)) p) = _
  rw [(hf.reg c 1).D2_mul (hg.reg c 1), (hf.reg c 1).D2_mul (hg.reg c 1)]
  simp only [Function.comp_apply]
  ring

theorem G_comm (f g : Sphere → ℝ) (c : Bool) (p : Plane) :
    G f g c p = G g f c p := by unfold G gradPair; ring

@[simp] theorem G_const (f : Sphere → ℝ) (b : ℝ) (c : Bool) (p : Plane) :
    G f (fun _ => b) c p = 0 := by
  change gradPair (f ∘ chart c) (fun _ => b) p = 0
  simp [gradPair]

@[simp] theorem G_const_left (f : Sphere → ℝ) (b : ℝ) (c : Bool) (p : Plane) :
    G (fun _ => b) f c p = 0 := by rw [G_comm, G_const]

@[simp] theorem L_const (b : ℝ) (c : Bool) (p : Plane) :
    L (fun _ => b) c p = 0 := by
  change lap (fun _ => b) p = 0
  simp [lap]

theorem G_add (h : Sphere → ℝ) (hf : Smooth f) (hg : Smooth g) (c : Bool) (p : Plane) :
    G h (fun s => f s + g s) c p = G h f c p + G h g c p := by
  change gradPair (h ∘ chart c) (fun q => (f ∘ chart c) q + (g ∘ chart c) q) p = _
  unfold G gradPair
  rw [(hf.reg c 0).D_add (hg.reg c 0), (hf.reg c 0).D_add (hg.reg c 0)]
  ring

theorem G_mul (h : Sphere → ℝ) (hf : Smooth f) (hg : Smooth g) (c : Bool) (p : Plane) :
    G h (fun s => f s * g s) c p =
      G h f c p * g (chart c p) + f (chart c p) * G h g c p := by
  change gradPair (h ∘ chart c) (fun q => (f ∘ chart c) q * (g ∘ chart c) q) p = _
  unfold G gradPair
  rw [(hf.reg c 0).D_mul (hg.reg c 0), (hf.reg c 0).D_mul (hg.reg c 0)]
  simp only [Function.comp_apply]
  ring

theorem L_scale (r : ℝ) (hf : Smooth f) (c : Bool) (p : Plane) :
    L (fun s => r * f s) c p = r * L f c p := by
  rw [L_mul (smooth_const r) hf]
  simp

theorem G_scale (h : Sphere → ℝ) (r : ℝ) (hf : Smooth f) (c : Bool) (p : Plane) :
    G h (fun s => r * f s) c p = r * G h f c p := by
  rw [G_mul h (smooth_const r) hf]
  simp

theorem L_sub (hf : Smooth f) (hg : Smooth g) (c : Bool) (p : Plane) :
    L (fun s => f s - g s) c p = L f c p - L g c p := by
  simpa [sub_eq_add_neg] using (L_add hf (hg.scale (-1)) c p).trans
    (congrArg (L f c p + ·) (L_scale (-1) hg c p))

theorem G_sub (h : Sphere → ℝ) (hf : Smooth f) (hg : Smooth g) (c : Bool) (p : Plane) :
    G h (fun s => f s - g s) c p = G h f c p - G h g c p := by
  simpa [sub_eq_add_neg] using (G_add h hf (hg.scale (-1)) c p).trans
    (congrArg (G h f c p + ·) (G_scale h (-1) hg c p))

/-- First identity in (3.3). -/
theorem Q_divergence (hf : Smooth f) (c : Bool) (p : Plane) :
    Q (f ∘ chart c) p = f (chart c p)^2 + L (fun s => f s * f s) c p / 2 -
      2 * G f f c p := by
  rw [L_mul hf hf]
  simp only [Q, L, G, gradPair, gradSq, Function.comp_apply]
  ring

end ProofAtlas.Nirenberg
