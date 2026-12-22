module

public import ProofAtlas.Nirenberg.Eigenfunctions

/-! # Multiplication of spherical polynomials respects the degree cutoff -/

@[expose] public noncomputable section
namespace ProofAtlas.Nirenberg.Harmonic

def space (n : ℕ) : Submodule ℝ (Sphere → ℝ) :=
  Submodule.span ℝ (Set.range (fun i : modes n => Y i))

theorem mem_space_iff (n : ℕ) (f : Sphere → ℝ) :
    f ∈ space n ↔ ∃ c : (modes n) → ℝ, ∑ i : modes n, c i • Y i = f :=
  Submodule.mem_span_range_iff_exists_fun _

theorem space_mono {m n : ℕ} (h : m ≤ n) : space m ≤ space n := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, mem_modes.mpr ((mem_modes.mp i.property).trans h)⟩, rfl⟩

theorem Y_mem {n : ℕ} (i : Mode) (h : i.1 ≤ n) : Y i ∈ space n :=
  Submodule.subset_span ⟨⟨i,mem_modes.mpr h⟩, rfl⟩

theorem towerF (m : ℕ) (b : Bool) (j : ℕ) :
    (tower m b (j+1)).F = z * (tower m b j).F -
      (2*((m:ℝ)+j)+1)⁻¹ • (tower m b j).W := rfl

theorem towerW (m : ℕ) (b : Bool) (j : ℕ) :
    (tower m b (j+1)).W = nextD (m+j) (tower m b j).d • (tower m b j).F := rfl

theorem zero_tower (j : ℕ) : (tower 0 false j).F = 0 ∧ (tower 0 false j).W = 0 := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih => rw [towerF, towerW, ih.1, ih.2]; simp

theorem tower_mem (m : ℕ) (b : Bool) (j : ℕ) :
    (tower m b j).F ∈ space (m+j) := by
  cases b
  · by_cases h : m = 0
    · subst m
      rw [(zero_tower j).1]
      exact Submodule.zero_mem _
    let i : Mode := ⟨m+j, ⟨m+j+m, by omega⟩⟩
    have he : Y i = (tower m false j).F := by
      simp only [Y, i, ite_eq_right (by omega : ¬ m + j + m ≤ m + j)]
      rw [show m+j+m-(m+j) = m by omega, show m+j-m = j by omega]
    rw [← he]
    exact Y_mem i le_rfl
  · let i : Mode := ⟨m+j, ⟨m, by omega⟩⟩
    have he : Y i = (tower m true j).F := by
      simp only [Y, i, ite_eq_left (by omega : m ≤ m+j)]
      rw [show m+j-m = j by omega]
    rw [← he]
    exact Y_mem i le_rfl

theorem Y_tower (i : Mode) :
    ∃ m b j, m+j = i.1 ∧ Y i = (tower m b j).F := by
  unfold Y
  dsimp only
  split
  · exact ⟨i.2.val,true,i.1-i.2.val,by omega,rfl⟩
  · exact ⟨i.2.val-i.1,false,i.1-(i.2.val-i.1),by omega,rfl⟩

theorem towerW_mem (m : ℕ) (b : Bool) (j : ℕ) : (tower m b j).W ∈ space (m+j) := by
  cases j with
  | zero => exact Submodule.zero_mem _
  | succ j =>
    rw [towerW]
    exact (space_mono (by omega : m+j ≤ m+(j+1))) ((space _).smul_mem _ (tower_mem m b j))

theorem mul_z {n : ℕ} {f : Sphere → ℝ} (hf : f ∈ space n) :
    z * f ∈ space (n+1) := by
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    obtain ⟨m,b,j,he,hy⟩ := Y_tower i
    have hi := mem_modes.mp i.property
    dsimp only
    rw [hy, ← sub_add_cancel (z * _) ((2*((m:ℝ)+j)+1)⁻¹ • (tower m b j).W), ← towerF]
    exact (space _).add_mem (space_mono (by omega) (tower_mem m b (j+1)))
      ((space _).smul_mem _ (space_mono (by omega) (towerW_mem m b j)))
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact (space _).add_mem hf hg
  | smul r f _ hf => rw [mul_smul_comm]; exact (space _).smul_mem _ hf

theorem tower_mul {m : ℕ} {b : Bool} {g : Sphere → ℝ} {n : ℕ}
    (h : (tower m b 0).F * g ∈ space (m+n)) (j : ℕ) :
    (tower m b j).F * g ∈ space (m+j+n) ∧ (tower m b j).W * g ∈ space (m+j+n) := by
  induction j with
  | zero =>
    refine ⟨h,?_⟩
    change (0 : Sphere → ℝ) * g ∈ _
    simp
  | succ j ih =>
    rw [towerF, towerW, sub_mul, mul_assoc, smul_mul_assoc, smul_mul_assoc]
    exact ⟨(space _).sub_mem (space_mono (by omega) (mul_z ih.1))
      ((space _).smul_mem _ (space_mono (by omega) ih.2)),
      (space _).smul_mem _ (space_mono (by omega) ih.1)⟩

def sectorPart (m : ℕ) (b : Bool) : Sphere → ℝ := (tower m b 0).F

theorem sectorPart_mem (m : ℕ) (b : Bool) : sectorPart m b ∈ space m := tower_mem m b 0

theorem re_next (m : ℕ) :
    sectorPart (m+1) true = x * sectorPart m true - y * sectorPart m false := rfl

theorem im_next (m : ℕ) :
    sectorPart (m+1) false = y * sectorPart m true + x * sectorPart m false := rfl

theorem sectorPart_combine (m n : ℕ) :
    sectorPart m true * sectorPart n true - sectorPart m false * sectorPart n false = sectorPart (m+n) true ∧
    sectorPart m false * sectorPart n true + sectorPart m true * sectorPart n false = sectorPart (m+n) false := by
  induction n with
  | zero =>
    change sectorPart m true * 1 - sectorPart m false * 0 = _ ∧ sectorPart m false * 1 + sectorPart m true * 0 = _
    simp
  | succ n ih =>
    rw [← Nat.add_assoc m n 1, re_next n, im_next n, re_next (m+n), im_next (m+n), ← ih.1, ← ih.2]
    constructor <;> ring

theorem circle_eq : x ^ 2 + y ^ 2 = 1 - z ^ 2 := by
  ext s
  simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, x, y, z]
  exact eq_sub_of_add_eq s.property

theorem sectorPart_reduce (m n : ℕ) :
    sectorPart m true * sectorPart n true + sectorPart m false * sectorPart n false ∈ space (m+n) ∧
    sectorPart m false * sectorPart n true - sectorPart m true * sectorPart n false ∈ space (m+n) := by
  have hmul {k : ℕ} {f : Sphere → ℝ} (h : f ∈ space k) :
      (x^2+y^2) * f ∈ space (k+2) := by
    rw [circle_eq, sub_mul, one_mul, sq, mul_assoc]
    exact (space _).sub_mem (space_mono (by omega) h) (mul_z (mul_z h))
  induction n generalizing m with
  | zero =>
    change sectorPart m true * 1 + sectorPart m false * 0 ∈ _ ∧ sectorPart m false * 1 - sectorPart m true * 0 ∈ _
    simpa using And.intro (sectorPart_mem m true) (sectorPart_mem m false)
  | succ n ih =>
    cases m with
    | zero =>
      change 1 * sectorPart (n+1) true + 0 * sectorPart (n+1) false ∈ _ ∧
        0 * sectorPart (n+1) true - 1 * sectorPart (n+1) false ∈ _
      simpa using And.intro (sectorPart_mem (n+1) true) ((space _).neg_mem (sectorPart_mem (n+1) false))
    | succ m =>
      have e : m+1+(n+1) = m+n+2 := by omega
      rw [re_next m, im_next m, re_next n, im_next n, e]
      constructor
      · convert hmul (ih m).1 using 1
        ring
      · convert hmul (ih m).2 using 1
        ring

theorem sectorPart_mul (m n : ℕ) (b d : Bool) : sectorPart m b * sectorPart n d ∈ space (m+n) := by
  have half {a b : Sphere → ℝ} (ha : a+b ∈ space (m+n)) (hb : a-b ∈ space (m+n)) :
      a ∈ space (m+n) ∧ b ∈ space (m+n) := by
    have ea : a = (1/2:ℝ) • ((a+b)+(a-b)) := by
      ext
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
      ring
    have eb : b = (1/2:ℝ) • ((a+b)-(a-b)) := by
      ext
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
      ring
    exact ⟨ea.symm ▸ (space _).smul_mem (1/2:ℝ) ((space _).add_mem ha hb),
      eb.symm ▸ (space _).smul_mem (1/2:ℝ) ((space _).sub_mem ha hb)⟩
  have hre := sectorPart_mem (m+n) true
  have him := sectorPart_mem (m+n) false
  rw [← (sectorPart_combine m n).1] at hre
  rw [← (sectorPart_combine m n).2] at him
  have h1 := half (sectorPart_reduce m n).1 hre
  have h2 := half him (sectorPart_reduce m n).2
  cases b <;> cases d
  · exact h1.2
  · exact h2.1
  · exact h2.2
  · exact h1.1

theorem Y_mul (i j : Mode) : Y i * Y j ∈ space (i.1 + j.1) := by
  obtain ⟨m,b,r,hmi,hi⟩ := Y_tower i
  obtain ⟨n,d,s,hnj,hj⟩ := Y_tower j
  have ha : (tower n d 0).F * (tower m b 0).F ∈ space (n+m) := sectorPart_mul n m d b
  have h := (tower_mul ha s).1
  rw [mul_comm, Nat.add_comm (n+s) m] at h
  rw [hi,hj,← hmi,← hnj]
  exact (tower_mul h r).1

/-- No product frequencies are lost at the sum of the two cutoff degrees. -/
theorem mul_mem {m n : ℕ} {f g : Sphere → ℝ} (hf : f ∈ space m) (hg : g ∈ space n) :
    f * g ∈ space (m+n) := by
  obtain ⟨a,rfl⟩ := (mem_space_iff m _).mp hf
  obtain ⟨b,rfl⟩ := (mem_space_iff n _).mp hg
  rw [Finset.sum_mul]
  refine (space _).sum_mem fun i _ => ?_
  rw [Finset.mul_sum]
  refine (space _).sum_mem fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  exact (space _).smul_mem _ ((space _).smul_mem _
    (space_mono (Nat.add_le_add (mem_modes.mp i.property) (mem_modes.mp j.property))
      (Y_mul i j)))

theorem one_mem (n : ℕ) : 1 ∈ space n := Y_mem ⟨0,0⟩ (Nat.zero_le _)

theorem profile_mem {n : ℕ} (a : ℝ) {w : Sphere → ℝ} (hw : w ∈ space n) :
    profile a w ∈ space (2*n) := by
  rw [two_mul]
  have he : profile a w = (a^2) • (1 : Sphere → ℝ) + w*w := by
    ext
    simp [profile, sq]
  rw [he]
  exact (space _).add_mem ((space _).smul_mem _ (one_mem _)) (mul_mem hw hw)

end ProofAtlas.Nirenberg.Harmonic
