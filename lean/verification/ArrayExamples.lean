import ProofAtlas.LiebOxford.Enumerate

/-!
# Exhaustive arithmetic check of the auxiliary 6,561-array grid for problem 378

This uses the small grid and exponent nine from check.py. The actual
series uses much larger grids and the level-dependent exponent.
-/

namespace LiebOxfordExamples.Toy
open ProofAtlas.LiebOxford

def toy : Grid :=
  ⟨1,2,2,2,1/7,1/2,by decide,by decide,by decide,by decide,by norm_num,by norm_num⟩

def target : ℚ := 17918128382929/372327312035250

structure Stats where
  positive : ℕ := 0
  top : ℚ := 0
  hi : ℚ := 0
  lo : ℚ := 0

def stats : Stats := (List.finRange toy.wordCount).foldl (fun acc i =>
    let s := toy.score (toy.decode i)
    { positive := acc.positive + if 0 < s then 1 else 0
      top := max acc.top s
      hi := acc.hi + s^10
      lo := acc.lo + s^9 }) {}

/-- The scan decoder reads low digits first. Reversing both indices
recovers the manuscript's lexicographic order for the first witness. -/
def firstRadius : Option ℕ := (List.finRange toy.wordCount).findSome? fun i =>
  let w : toy.Word := fun a u => toy.decode i a.rev u.rev
  let s := toy.score w
  if target < s then some (1 + ⌈(2+target) * (toy.K : ℚ)^2 /
    ((s-target) * toy.Hhat w)⌉₊)
  else none

def validate (r : Stats) : Bool :=
  r.positive == 288 && r.top == 1/20 && r.hi / r.lo == target

#guard toy.wordCount == 6561
#guard validate stats
#guard firstRadius == some 626

end LiebOxfordExamples.Toy
