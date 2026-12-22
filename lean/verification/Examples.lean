import ProofAtlas.FPP.MassTable
import ProofAtlas.FPP.InfiniteSupport
import ProofAtlas.LiebOxford.Formula
import ProofAtlas.Nirenberg.RationalModes
import ProofAtlas.FPP.Computed

/-!
# Finite checks for problem 326

These commands run the executable generators. The universal correctness
proofs are in ProofAtlas.FPP.Generator and ProofAtlas.FPP.Computed.
Level 1 is the only complete level generated in this check.
-/

open ProofAtlas.FPP ProofAtlas.FPP.Lattice
open ProofAtlas.FPP.Lattice.Rounding

-- On the radius-one graph the cheapest unit-cost route to a corner uses
-- two steps. An expensive horizontal edge can be bypassed in three steps.
#guard pathMinimum 1 (1, 1) (fun _ => 1) == 2
#guard pathMinimum 1 (1, 0) (fun e => if e = s((0,0), (1,0)) then 10 else 1) == 3
#guard (graphList 2).card == 0
#guard (graphList 3).card == 8

-- A unit crossing exactly at the threshold counts as bad. Changing the
-- slack from 1 to 1/2 excludes every such crossing with unit weights.
#guard LowerSearch.bad (0, 0) 1 1 1 (fun _ => 1)
#guard !(LowerSearch.bad (0, 0) 2 1 1 (fun _ => 1))
#guard LowerSearch.bad (0, 0) 2 1 1 (fun _ => 0)

-- At n = 1 the two probability vectors generate the same set of 81
-- sparse rational forms. The square and diamond values reproduce check.log.
#guard (enumerate 1).card == 2
#guard Fintype.card (Grid 1) == 8
#guard (family 1).card == 1
#guard (family 1).sum Finset.card == 81
#guard testRat 0 (fun _ => 1) == 1/1458
#guard testRat 0 (fun p => (|p.1.1.val| : ℤ) + (|p.1.2.val| : ℤ)) == 1/729
#guard errorRat 0 == 4374
#guard firstLevel 5000 (by decide) == 0

/- Exact spherical integrals for #259. The zonal polynomial of degree
two is z²−1/3. The mixed fourth moment uses two different axes. -/
section
open ProofAtlas.Nirenberg.Harmonic.Exact
#guard moment [] == 1
#guard moment [0,1,1] == 0
#guard moment [0,0,1,1] == 1/15
#guard square ⟨1,1⟩ == 1/3
#guard square ⟨2,0⟩ == 4/45
#guard triple ⟨2,0⟩ ⟨1,0⟩ ⟨1,0⟩ == 4/45
#guard triple ⟨2,0⟩ ⟨1,1⟩ ⟨1,1⟩ == -2/45
end

/- The full grids of #378 have prohibitively many arrays. The last
checks evaluate the very same score and moment quotient on a one-cell
grid with two rows, where the four arrays can also be counted by hand. -/
namespace LiebOxfordExamples
open ProofAtlas.LiebOxford

#guard (level 1).K == 24
#guard (level 1).side == 8388608
#guard (level 1).s == 1/4
#guard (level 1).h == 1/65536
#guard ceilCubeRoot 0 == 0
#guard ceilCubeRoot 27 == 3
#guard ceilCubeRoot 28 == 4

def tiny : ProofAtlas.LiebOxford.Grid :=
  ⟨1,1,1,2,1,1,by decide,by decide,by decide,by decide,by decide,by decide⟩
def occupied : tiny.Cell := (⟨0,tiny.hside⟩,⟨0,tiny.hside⟩,⟨0,tiny.hside⟩)

#guard tiny.score (fun _ _ => none) == 0
#guard tiny.score (fun i _ => if i.val = 0 then some occupied else none) == 1/20
#guard tiny.score (fun _ _ => some occupied) == 1/10
#guard tiny.exponent == 32
#guard tiny.quotient == (2^33+2)/(20*(2^32+2))

end LiebOxfordExamples

/- At coarse tolerance 5 the constructive law search stops at stage zero.
The empty interval list represents unit time with probability one. -/
section
open ProofAtlas.FPP.Exclusion
#guard approximateLaw 5 (by decide) == []
#guard decide (valid (approximateLaw 5 (by decide)) 1)
#guard cut (approximateLaw 5 (by decide)) 1 == 1
end

/- The table must combine disjoint intervals with the same edge value. -/
section
open ProofAtlas.FPP.Exclusion
#guard massTable [(3/4,2),(1/2,3/2),(1/4,2)] == {(1,1/4),(3/2,1/4),(2,1/2)}
#guard approximateMasses 5 (by decide) == {(1,1)}
end
