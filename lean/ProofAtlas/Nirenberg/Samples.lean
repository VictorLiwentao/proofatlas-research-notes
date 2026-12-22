module

public import ProofAtlas.Nirenberg.JetEstimates
public import Mathlib.Tactic.FunProp

/-!
# Finite consistency of samples

Each test uses at most five scalar variables. A common positive floor and
integer majorants for the jets are fixed across all finite systems. The
curvature equation is imposed by a quadratic polynomial at each requested
point. The remaining constraints are linear inequalities and equalities.
-/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Samples
open Set

abbrev Address := Bool × List Bool × Plane
abbrev Table := Address → ℝ

inductive Test where
  | overlap (c d : Bool) (p q : Plane) (h : chart c p = chart d q)
  | line (c : Bool) (w : List Bool) (a : Bool) (p : Plane) (t : ℝ) (r : ℕ)
      (h : ‖p‖ + |t| ≤ r)
  | taylor (c : Bool) (w : List Bool) (a : Bool) (p : Plane) (t : ℝ) (r : ℕ)
      (h : ‖p‖ + |t| ≤ r)
  | floor (c : Bool) (p : Plane)
  | curvature (c : Bool) (p : Plane)

def Test.holds (K : Sphere → ℝ) (b : ℝ) (M : Bounds) (x : Table) : Test → Prop
  | overlap c d p q _ => x (c, [], p) = x (d, [], q)
  | line c w a p t r _ =>
      |x (c,w,step a p t) - x (c,w,p)| ≤ |t| * (M c (a::w) r : ℝ)
  | taylor c w a p t r _ =>
      |x (c,w,step a p t) - x (c,w,p) - t * x (c,a::w,p)| ≤
        |t| * (|t| * (M c (a::a::w) r : ℝ))
  | floor c p => b ≤ x (c,[],p)
  | curvature c p =>
      x (c,[],p)^2 + x (c,[],p) * (den p ^ 2 / 4 *
        (x (c,[true,true],p) + x (c,[false,false],p))) -
        den p ^ 2 / 4 * (x (c,[true],p)^2 + x (c,[false],p)^2) = K (chart c p)

def Test.support : Test → Finset Address
  | overlap c d p q _ => {(c,[],p), (d,[],q)}
  | line c w a p t _ _ => {(c,w,step a p t), (c,w,p)}
  | taylor c w a p t _ _ => {(c,w,step a p t), (c,w,p), (c,a::w,p)}
  | floor c p => {(c,[],p)}
  | curvature c p =>
      {(c,[],p), (c,[true,true],p), (c,[false,false],p), (c,[true],p), (c,[false],p)}

theorem Test.locality (K : Sphere → ℝ) (b : ℝ) (M : Bounds) (t : Test)
    (x y : Table) (h : ∀ i ∈ t.support, x i = y i) :
    t.holds K b M x ↔ t.holds K b M y := by
  cases t <;> simp only [Test.support, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
  all_goals simp only [Test.holds, h]

theorem Test.closed (K : Sphere → ℝ) (b : ℝ) (M : Bounds) (t : Test) :
    IsClosed {x | t.holds K b M x} := by
  cases t <;> simp only [Test.holds]
  · exact isClosed_eq (continuous_apply _) (continuous_apply _)
  · apply isClosed_le <;> fun_prop
  · apply isClosed_le <;> fun_prop
  · exact isClosed_le continuous_const (continuous_apply _)
  · apply isClosed_eq <;> fun_prop

def cap (M : Bounds) (i : Address) : ℝ :=
  M i.1 i.2.1 ⌈‖i.2.2‖⌉₊

def extend (s : Finset Address) (x : s → ℝ) : Table :=
  fun i => if hi : i ∈ s then x ⟨i,hi⟩ else 0

/-- A finite system of real scalar inequalities. Each variable is indexed
by an address in the finite union of the participating tests' supports. -/
def Feasible (K : Sphere → ℝ) (b : ℝ) (M : Bounds) (T : Finset Test) : Prop :=
  ∃ x : (T.biUnion Test.support) → ℝ, (∀ i, |x i| ≤ cap M i) ∧
    ∀ t ∈ T, t.holds K b M (extend _ x)

def Box (M : Bounds) : Set Table :=
  univ.pi (fun i => Icc (-cap M i) (cap M i))

theorem feasible_of_table {K : Sphere → ℝ} {b : ℝ} {M : Bounds} {x : Table}
    (hbox : x ∈ Box M) (h : ∀ t : Test, t.holds K b M x) (T : Finset Test) :
    Feasible K b M T := by
  refine ⟨fun i => x i, fun i => abs_le.mpr (mem_univ_pi.mp hbox i), fun t ht => ?_⟩
  refine (t.locality K b M x _ ?_).mp (h t)
  intro i hi
  have hm : i ∈ T.biUnion Test.support := Finset.mem_biUnion.mpr ⟨t, ht, hi⟩
  simp [extend, hm]

theorem table_of_feasible {K : Sphere → ℝ} {b : ℝ} {M : Bounds}
    (h : ∀ T : Finset Test, Feasible K b M T) :
    ∃ x ∈ Box M, ∀ t : Test, t.holds K b M x := by
  have hc : IsCompact (Box M) := isCompact_univ_pi (fun _ => isCompact_Icc)
  let S (t : Test) := { x | t.holds K b M x }
  have hfin (T : Finset Test) : (Box M ∩ ⋂ t ∈ T, S t).Nonempty := by
    obtain ⟨x,hx,ht⟩ := h T
    refine ⟨extend _ x, mem_univ_pi.mpr ?_, mem_iInter₂.mpr ht⟩
    intro i
    apply abs_le.mp
    unfold extend
    split
    · exact hx _
    · rw [abs_zero]
      exact Nat.cast_nonneg _
  obtain ⟨x,hx,ht⟩ := hc.inter_iInter_nonempty S (Test.closed K b M) hfin
  exact ⟨x,hx,fun t => show x ∈ S t from mem_iInter.mp ht t⟩

def samples (v : Sphere → ℝ) (i : Address) : ℝ :=
  jet (v ∘ chart i.1) i.2.1 i.2.2

theorem samples_hold {K v : Sphere → ℝ} {b : ℝ} {M : Bounds} (hv : Solves K v)
    (hf : ∀ s, b ≤ v s) (hM : Controls M v) (t : Test) :
    t.holds K b M (samples v) := by
  cases t with
  | overlap c d p q h => exact congrArg v h
  | line c w a p t r h => exact line_bound hv.1 hM c w a p t r h
  | taylor c w a p t r h => exact taylor_bound hv.1 hM c w a p t r h
  | floor c p => exact hf (chart c p)
  | curvature c p => exact hv.2.2 c p

theorem exists_feasible {K v : Sphere → ℝ} {b : ℝ} (hv : Solves K v)
    (hf : ∀ s, b ≤ v s) : ∃ M, ∀ T, Feasible K b M T := by
  obtain ⟨M,hM⟩ := controls_exist hv.1
  refine ⟨M, feasible_of_table ?_ (samples_hold hv hf hM)⟩
  exact mem_univ_pi.mpr fun i => abs_le.mp (hM _ _ _ _ (Nat.le_ceil _))

theorem solution_of_table {K : Sphere → ℝ} {b : ℝ} {M : Bounds} {x : Table}
    (hb : 0 < b) (h : ∀ t : Test, t.holds K b M x) :
    ∃ v, Solves K v ∧ ∀ s, b ≤ v s := by
  choose C P hP using chart_covers
  let v : Sphere → ℝ := fun s => x (C s, [], P s)
  have hv (c : Bool) (p : Plane) : v (chart c p) = x (c, [], p) :=
    h (.overlap _ _ _ _ (hP (chart c p)))
  have hd (c : Bool) (w : List Bool) (a : Bool) (p : Plane) :
      HasDerivAt (fun t => x (c,w,step a p t)) (x (c,a::w,p)) 0 :=
    deriv_of_taylor (f := fun q => x (c,w,q)) (a := a) (p := p)
      (M := M c (a::a::w)) (fun t r hr => h (.taylor c w a p t r hr))
  have hj (c : Bool) (w : List Bool) : jet (v ∘ chart c) w = fun p => x (c,w,p) := by
    induction w with
    | nil => exact funext (hv c)
    | cons a w ih =>
      rw [jet, ih]
      exact funext fun p => (hd c w a p).deriv
  have hs : Smooth v := by
    intro c w
    rw [hj]
    refine ⟨continuous_of_lines (M := fun a => M c (a::w)) ?_,
      fun a p => (hd c w a p).differentiableAt⟩
    exact fun a p t r hr => h (.line c w a p t r hr)
  have hf (s : Sphere) : b ≤ v s := h (.floor (C s) (P s))
  have he : samples v = x := by
    ext i
    exact congrFun (hj _ _) _
  refine ⟨v, ⟨hs,fun s => hb.trans_le (hf s), fun c p => ?_⟩,hf⟩
  have hh := h (.curvature c p)
  rw [← he] at hh
  exact hh

/-- At a fixed positive floor, one countable family of integer majorants must
work for every finite selection of samples in the two charts. -/
theorem floor_iff_feasible (K : Sphere → ℝ) {b : ℝ} (hb : 0 < b) :
    (∃ v, Solves K v ∧ ∀ s, b ≤ v s) ↔ ∃ M, ∀ T, Feasible K b M T := by
  constructor
  · rintro ⟨v,hv,hf⟩
    exact exists_feasible hv hf
  · rintro ⟨M,hM⟩
    obtain ⟨x,_,hx⟩ := table_of_feasible hM
    exact solution_of_table hb hx

/-- An auxiliary criterion using the input K at finitely many points per
system. The witness k and the integer bounds M are common to every system. -/
theorem prescribable_iff_feasible (K : Sphere → ℝ) :
    Prescribable K ↔ ∃ (k : ℕ) (M : Bounds), ∀ T, Feasible K (1 / (k + (1:ℝ))) M T := by
  rw [prescribable_iff_solves]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hv.minimum_pos
    exact ⟨k, exists_feasible hv (fun s => hk.le.trans (hv.1.minimum_le s))⟩
  · rintro ⟨k,M,hM⟩
    obtain ⟨v,hv,_⟩ := (floor_iff_feasible K (show 0 < 1 / (k + (1:ℝ)) by positivity)).mpr ⟨M,hM⟩
    exact ⟨v,hv⟩

end ProofAtlas.Nirenberg.Samples
