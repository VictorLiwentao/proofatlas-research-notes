module

public import ProofAtlas.Nirenberg.TableInvariance
public import ProofAtlas.Nirenberg.Monomials
public import ProofAtlas.Nirenberg.Continuous

/-! # Orthogonal transformations of the actual round sphere -/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Harmonic.Spatial

open Surface Spectral Exact

abbrev Orthogonal := Matrix.unitaryGroup (Fin 3) ℝ

variable (U : Orthogonal)

def row (i : Fin 3) : Sphere → ℝ :=
  fun s => Rebase.changeBasis U (fun j => coord3 j s) i

theorem row_eq (i : Fin 3) :
    row U i = fun s => U.val i 0 * x s + U.val i 1 * y s + U.val i 2 * z s := by
  funext s
  simp [row, Rebase.changeBasis, Fin.sum_univ_three, coord3]

theorem row_mem (i : Fin 3) : row U i ∈ space 1 := by
  rw [row_eq]
  exact (space 1).add_mem ((space 1).add_mem ((space 1).smul_mem _ x_mem)
    ((space 1).smul_mem _ y_mem)) ((space 1).smul_mem _ z_mem)

def rotate (s : Sphere) : Sphere :=
  ⟨(row U 0 s,row U 1 s,row U 2 s), by
    have h := Rebase.basis_dot U (fun i => coord3 i s) (fun i => coord3 i s)
    simp only [Fin.sum_univ_three,← sq] at h
    exact h.trans s.property⟩

theorem continuous_rotate : Continuous (rotate U) :=
  (((smooth_mem (row_mem U 0)).continuous).prodMk (((smooth_mem (row_mem U 1)).continuous).prodMk
    (smooth_mem (row_mem U 2)).continuous)).subtype_mk _

theorem pull_coord (i : Fin 3) : coord3 i ∘ rotate U = row U i := by fin_cases i <;> rfl

private theorem grad_coord (i j : Fin 3) (c : Bool) (p : Plane) :
    G (coord3 i) (coord3 j) c p =
      (if i = j then 1 else 0) - coord3 i (chart c p) * coord3 j (chart c p) := by
  have hx := G_comm x z c p
  have hy := G_comm y z c p
  fin_cases i <;> fin_cases j <;> norm_num [coord3,hx,hy] <;> ring

private theorem row_grad (i : Fin 3) (f : Sphere → ℝ) (c : Bool) (p : Plane) :
    G f (row U i) c p =
      U.val i 0 * G f x c p + U.val i 1 * G f y c p + U.val i 2 * G f z c p := by
  rw [row_eq, G_add _ ((smooth_x.scale _).add (smooth_y.scale _)) (smooth_z.scale _),
    G_add _ (smooth_x.scale _) (smooth_y.scale _), G_scale _ _ smooth_x,
    G_scale _ _ smooth_y, G_scale _ _ smooth_z]

theorem grad_rows (i j : Fin 3) (c : Bool) (p : Plane) :
    G (row U i) (row U j) c p =
      (if i = j then 1 else 0) - row U i (chart c p) * row U j (chart c p) := by
  rw [row_grad,G_comm _ x,G_comm _ y,G_comm _ z,row_grad,row_grad,row_grad,
    ← Ladder.orthogonal_row U,Fin.sum_univ_three,row_eq,row_eq]
  simp only [G_comm x z c p,G_comm y z c p,G_xx,G_yy,G_zz,G_xy,G_yx,G_zx,G_zy]
  ring

theorem lap_rows (i : Fin 3) (c : Bool) (p : Plane) :
    L (row U i) c p = -2 * row U i (chart c p) := by
  rw [row_eq, L_add ((smooth_x.scale _).add (smooth_y.scale _)) (smooth_z.scale _),
    L_add (smooth_x.scale _) (smooth_y.scale _), L_scale _ smooth_x,
    L_scale _ smooth_y, L_scale _ smooth_z,L_x,L_y,L_z]
  ring

/-- A degree bound witnessed by a polynomial expression in the Cartesian coordinates. -/
inductive Expr : ℕ → (Sphere → ℝ) → Prop
  | coord (i : Fin 3) : Expr 1 (coord3 i)
  | const (r : ℝ) : Expr 0 (fun _ => r)
  | add {n f g} : Expr n f → Expr n g → Expr n (f+g)
  | mul {n m f g} : Expr n f → Expr m g → Expr (n+m) (f*g)
  | up {n m f} : Expr n f → n ≤ m → Expr m f

variable {n m : ℕ} {f g : Sphere → ℝ}

theorem Expr.scale (h : Expr n f) (r : ℝ) : Expr n (r • f) := by
  rw [show r • f = (fun _ => r) * f by ext; rfl]
  simpa only [zero_add] using (Expr.const r).mul h

theorem Expr.sub (h : Expr n f) (h' : Expr n g) : Expr n (f-g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (h'.scale (-1))

theorem Expr.smooth (h : Expr n f) : Smooth f := by
  induction h with
  | coord i => exact smooth_coord3 i
  | const r => exact smooth_const r
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | up _ _ hf => exact hf

theorem Expr.pull (h : Expr n f) : f ∘ rotate U ∈ space n := by
  induction h with
  | coord i => rw [pull_coord]; exact row_mem U i
  | const r =>
    have he : (fun _ : Sphere => r) = r • (1 : Sphere → ℝ) := by ext; simp
    exact he.symm ▸ (space 0).smul_mem r (one_mem 0)
  | add _ _ hf hg => exact (space _).add_mem hf hg
  | mul _ _ hf hg => exact mul_mem hf hg
  | up _ he hf => exact space_mono he hf

theorem expr_sector (m : ℕ) : Expr m (sectorPart m true) ∧ Expr m (sectorPart m false) := by
  induction m with
  | zero => exact ⟨.const 1, .const 0⟩
  | succ m ih =>
    rw [re_next,im_next]
    have hx : Expr 1 x := .coord 0
    have hy : Expr 1 y := .coord 1
    exact ⟨((hx.mul ih.1).sub (hy.mul ih.2)).up (by omega),
      ((hy.mul ih.1).add (hx.mul ih.2)).up (by omega)⟩

theorem expr_tower (m : ℕ) (b : Bool) (j : ℕ) :
    Expr (m+j) (tower m b j).F ∧ Expr (m+j) (tower m b j).W := by
  induction j with
  | zero =>
    refine ⟨?_, (Expr.const 0).up (Nat.zero_le _)⟩
    cases b
    · exact (expr_sector m).2
    · exact (expr_sector m).1
  | succ j ih =>
    rw [towerF,towerW]
    have hz : Expr 1 z := .coord 2
    exact ⟨((hz.mul ih.1).up (by omega)).sub ((ih.2.scale _).up (by omega)),
      (ih.1.scale _).up (by omega)⟩

theorem expr_of_mem (hf : f ∈ space n) : Expr n f := by
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem f hmem =>
    obtain ⟨i,rfl⟩ := hmem
    obtain ⟨m,b,j,he,hy⟩ := Y_tower i
    dsimp only
    rw [hy]
    exact (expr_tower m b j).1.up (he.le.trans (mem_modes.mp i.property))
  | zero => exact (Expr.const 0).up (Nat.zero_le _)
  | add f g _ _ hf hg => exact hf.add hg
  | smul r f _ hf => exact hf.scale r

theorem pull_mem (hf : f ∈ space n) : f ∘ rotate U ∈ space n :=
  (expr_of_mem hf).pull U


section Geometry

variable {c b : Bool} {p q : Plane} (he : chart b q = rotate U (chart c p))

include he

private theorem grad_extend (hg : Expr m g)
    (h : ∀ i, G (f ∘ rotate U) (coord3 i ∘ rotate U) c p = G f (coord3 i) b q) :
    G (f ∘ rotate U) (g ∘ rotate U) c p = G f g b q := by
  induction hg with
  | coord i => exact h i
  | const r => exact (G_const _ _ _ _).trans (G_const _ _ _ _).symm
  | add hi hj h₁ h₂ =>
    exact (G_add _ (smooth_mem (hi.pull U)) (smooth_mem (hj.pull U)) _ _).trans
      ((congrArg₂ (·+·) h₁ h₂).trans (G_add _ hi.smooth hj.smooth _ _).symm)
  | mul hi hj h₁ h₂ =>
    refine (G_mul _ (smooth_mem (hi.pull U)) (smooth_mem (hj.pull U)) _ _).trans
      (Eq.trans ?_ (G_mul _ hi.smooth hj.smooth _ _).symm)
    rw [h₁,h₂,he]
    rfl
  | up _ _ hx => exact hx

theorem grad_pull (hf : Expr n f) (hg : Expr m g) :
    G (f ∘ rotate U) (g ∘ rotate U) c p = G f g b q := by
  apply grad_extend U he hg
  intro i
  rw [G_comm, G_comm f]
  apply grad_extend U he hf
  intro j
  rw [pull_coord,pull_coord,grad_rows,grad_coord,he]
  rw [← Function.comp_apply (f := coord3 i), ← Function.comp_apply (f := coord3 j),
    pull_coord,pull_coord]

theorem lap_pull (hf : Expr n f) :
    L (f ∘ rotate U) c p = L f b q := by
  induction hf with
  | coord i =>
    rw [pull_coord,lap_rows, ← pull_coord,Function.comp_apply, ← he]
    fin_cases i <;> simp [coord3]
  | const r => exact (L_const _ _ _).trans (L_const _ _ _).symm
  | add hi hj h₁ h₂ =>
    exact (L_add (smooth_mem (hi.pull U)) (smooth_mem (hj.pull U)) _ _).trans
      ((congrArg₂ (·+·) h₁ h₂).trans (L_add hi.smooth hj.smooth _ _).symm)
  | mul hi hj h₁ h₂ =>
    refine (L_mul (smooth_mem (hi.pull U)) (smooth_mem (hj.pull U)) _ _).trans
      (Eq.trans ?_ (L_mul hi.smooth hj.smooth _ _).symm)
    rw [h₁,h₂,grad_pull U he hi hj,he]
    rfl
  | up _ _ hx => exact hx

end Geometry

theorem lap_pull_Yhat (i : Mode) (c : Bool) (p : Plane) :
    L (Yhat i ∘ rotate U) c p = -eigen i * (Yhat i ∘ rotate U) (chart c p) := by
  obtain ⟨b,q,he⟩ := chart_covers (rotate U (chart c p))
  rw [lap_pull U he (expr_of_mem (Yhat_mem i le_rfl)), lap_Yhat, he]
  rfl

theorem smooth_pull_Yhat (i : Mode) : Smooth (Yhat i ∘ rotate U) :=
  smooth_mem (pull_mem U (Yhat_mem i le_rfl))

end ProofAtlas.Nirenberg.Harmonic.Spatial
