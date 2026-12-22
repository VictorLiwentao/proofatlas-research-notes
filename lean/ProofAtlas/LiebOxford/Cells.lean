module

public import ProofAtlas.LiebOxford.Kernels

/-!
# Half-open cells in a translated grid
-/

@[expose] public section

noncomputable section

namespace ProofAtlas.LiebOxford.Grid

open MeasureTheory Set
open scoped ENNReal

variable (g : Grid) (z : Point)

def index (i : g.Cell) : Fin 3 → ℕ := ![i.1.val, i.2.1.val, i.2.2.val]

theorem mem_cube (x : Point) (i : g.Cell) : x ∈ g.cube z i ↔
    ∀ k, x k ∈ Ico (z k + g.h * (g.index i k : ℝ))
      (z k + g.h * ((g.index i k : ℝ) + 1)) := by
  unfold cube
  simp only [mem_ofPred_eq]
  apply forall_congr'
  intro k
  unfold center index
  dsimp only
  ring_nf

theorem cube_eq (i : g.Cell) :
    g.cube z i = WithLp.ofLp ⁻¹' univ.pi (fun k =>
      Ico (z k + g.h * (g.index i k : ℝ)) (z k + g.h * ((g.index i k : ℝ) + 1))) := by
  ext x
  simp [mem_cube, Set.mem_pi]

theorem measurableSet_cube (i : g.Cell) : MeasurableSet (g.cube z i) := by
  rw [cube_eq]
  exact (MeasurableSet.pi (countable_univ) fun _ _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable

theorem volume_cube (i : g.Cell) : volume (g.cube z i) = ENNReal.ofReal (g.h : ℝ) ^ 3 := by
  rw [cube_eq, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  have h (k) : z k + g.h * ((g.index i k : ℝ) + 1) - (z k + g.h * (g.index i k : ℝ)) =
      (g.h : ℝ) := by ring
  simp [h]

theorem cubes_disjoint : Pairwise (Function.onFun Disjoint (g.cube z)) := by
  have lower (x : Point) (i j : g.Cell) (hi : x ∈ g.cube z i) (hj : x ∈ g.cube z j)
      (k : Fin 3) : g.index i k ≤ g.index j k := by
    have hl := ((g.mem_cube z x i).mp hi k).1
    have hr := ((g.mem_cube z x j).mp hj k).2
    by_contra! h
    have he : (g.index j k : ℝ) + 1 ≤ g.index i k := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left he g.h_pos.le]
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have he (k) := le_antisymm (lower x i j hi hj k) (lower x j i hj hi k)
  apply hij
  exact Prod.ext (Fin.ext (he 0)) (Prod.ext (Fin.ext (he 1)) (Fin.ext (he 2)))

end ProofAtlas.LiebOxford.Grid
