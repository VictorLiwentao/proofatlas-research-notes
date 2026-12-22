module

public import ProofAtlas.Nirenberg.Spectral

/-! # The polynomials in the exact level-one check of §7

Write the unperturbed harmonic field as b + y, with y a degree-one
harmonic of squared amplitude s. The curvature at y = t is spot(a,b,s,t).
The polynomial penalty(a,b,s) is its squared negative Sobolev norm.
-/

@[expose] public noncomputable section

namespace ProofAtlas.Nirenberg.Spectral.First

def spot (a b s t : ℝ) : ℝ :=
  a^4 + 2*a^2*b^2 + 2*a^2*s - 4*a^2*t^2 + b^4 - 2*b^2*s - 4*b^2*t^2 -
  4*b*s*t - 4*b*t^3 - 2*s*t^2 - t^4

def penalty (a b s : ℝ) : ℝ :=
  a^8 + 4*a^6*b^2 + 4*a^6*s/3 + 6*a^4*b^4 - 4*a^4*b^2*s - 38*a^4*s^2/35 +
  4*a^2*b^6 - 12*a^2*b^4*s - 788*a^2*b^2*s^2/105 - 212*a^2*s^3/245 +
  b^8 - 20*b^6*s/3 + 1006*b^4*s^2/105 + 305204*b^2*s^3/28665 + 39593*s^4/46305

def firstScore (z : Fin 5 → ℝ) : ℝ :=
  z 0 ^ 2 - penalty (z 0) (z 1) ((z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2)/3)

def diagonalEntry (i : Fin 5 → Fin 10) : ℝ :=
  -(if i 0 = 1 then 280717266 else if i 1 = 1 then 209029776
    else if i 2 = 1 ∨ i 3 = 1 ∨ i 4 = 1 then 60413776 else 51543048)/154791

end ProofAtlas.Nirenberg.Spectral.First
