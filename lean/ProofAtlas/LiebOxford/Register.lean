module

public import ProofAtlas.LiebOxford.ScoreBits
public import ProofAtlas.LiebOxford.Enumerate

/-! # Bounds on the state of the one-array-at-a-time enumeration -/

@[expose] public section
namespace ProofAtlas.LiebOxford

theorem running_size (n : ℕ) (hn : 1 ≤ n) {m : ℕ} {best : ℚ}
    (hr : (level n).Running m best) :
    m.size ≤ 70 * 9 * 2^16 * n * (level n).t^66 + 1 ∧
    best.num.natAbs ≤ 2^scoreBits (2^n) ∧ best.den ≤ 2^scoreBits (2^n) :=
  level_running_bound n hn (P := fun q => Fits q (scoreBits (2^n)))
    (Fits.zero _) (score_fits n) hr

end ProofAtlas.LiebOxford
