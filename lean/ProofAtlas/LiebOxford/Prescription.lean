module

public import ProofAtlas.LiebOxford.Series
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Max

/-!
# Explicit finite selection and truncation

The witness word is selected by a computable finite minimum. Empty
slots come before all triples. The remaining construction uses actual
probability measures in three dimensions.
-/

@[expose] public section

namespace ProofAtlas.LiebOxford

namespace Grid

variable (g : Grid)

/-- Lexicographic key of one slot. The empty list precedes every triple. -/
def slotKey : Option g.Cell → List ℕ
  | none => []
  | some i => [i.1.val, i.2.1.val, i.2.2.val]

theorem slotKey_injective : Function.Injective g.slotKey := by
  intro a b
  cases a <;> cases b <;> simp [slotKey, Prod.ext_iff, Fin.ext_iff]

/-- Lexicographic order by row, then slot, then coordinates. -/
def wordKey (w : g.Word) : List (List (List ℕ)) :=
  List.ofFn fun a => List.ofFn fun i => g.slotKey (w a i)

theorem wordKey_injective : Function.Injective g.wordKey := by
  intro v w h
  have he := List.ofFn_injective h
  funext a i
  exact g.slotKey_injective (congrFun (List.ofFn_injective (congrFun he a)) i)

def above := Finset.univ.filter fun w => g.quotient < g.score w

theorem above_nonempty : g.above.Nonempty := by
  obtain ⟨w, hw⟩ := g.strict_witness
  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩

/-- First word with score strictly above the moment quotient. -/
def firstWord : g.Word :=
  let _ : LinearOrder g.Word := LinearOrder.lift' g.wordKey g.wordKey_injective
  g.above.min' g.above_nonempty

theorem firstWord_strict : g.quotient < g.score g.firstWord := by
  let _ : LinearOrder g.Word := LinearOrder.lift' g.wordKey g.wordKey_injective
  exact (Finset.mem_filter.mp (g.above.min'_mem g.above_nonempty)).2

theorem firstWord_le (w : g.Word) (hw : g.quotient < g.score w) :
    g.wordKey g.firstWord ≤ g.wordKey w := by
  let _ : LinearOrder g.Word := LinearOrder.lift' g.wordKey g.wordKey_injective
  exact g.above.min'_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)

/-- Product law at the prescribed word and prescribed finite padding radius. -/
noncomputable def witnessLaw : Law g.K :=
  g.realize g.firstWord (g.paddingRadius g.firstWord) (by unfold paddingRadius; positivity)

theorem witnessLaw_strict :
    g.witnessLaw.indirectEnergy < -(g.quotient : ℝ) * (densityMoment g.witnessLaw.ρ).toReal := by
  have h := (Rat.cast_lt (K := ℝ)).mpr (g.padding_margin g.firstWord g.firstWord_strict)
  push_cast at h
  have hb : 0 < (g.quotient : ℝ) := by exact_mod_cast g.quotient_pos
  have hT : (0 : ℝ) < g.paddingRadius g.firstWord := by unfold paddingRadius; positivity
  obtain ⟨h₁, h₂⟩ := g.realize_bounds g.firstWord hT
  have h₃ := mul_le_mul_of_nonneg_left h₂ hb.le
  rw [add_mul, add_div, mul_div_assoc (g.quotient : ℝ)] at h
  unfold witnessLaw
  linarith

end Grid

/-- The prescribed truncation has error strictly less than one unit in the
last requested binary place. -/
theorem EffectiveFormula.truncation (h : EffectiveFormula) (p : ℕ) :
    0 < sharp - (b (p+4) : ℝ) ∧ sharp - (b (p+4) : ℝ) < 1 / (2:ℝ)^p := by
  have hu := effective_iff_upper.mp h (p+4) (by omega)
  have hl := sharp_isLeast hu
  refine ⟨sub_pos.mpr (ValidConstant.above_b hl.1 _), ?_⟩
  have ht : (12 : ℝ) / 2^(p+4) < 1 / 2^p := by
    rw [pow_add]
    field_simp
    norm_num
  linarith [hl.2 hu]

end ProofAtlas.LiebOxford
