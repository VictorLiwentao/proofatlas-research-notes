# 372 · The Ghioca–Tucker conjecture

**Arithmetic dynamics** · Counterexample over the rationals · December 13, 2026

**January 2, 2027 revision** · [Paper, 12 pages](https://github.com/VictorLiwentao/math/blob/0c1a1de10e8c9659736a3138ce06f3a87691eaf7/docs/research-notes/ghioca-tucker/dmm.pdf) · [Proof audit](https://github.com/VictorLiwentao/math/blob/0c1a1de10e8c9659736a3138ce06f3a87691eaf7/docs/research-notes/ghioca-tucker/verification.md) · [Partial Lean formalization](https://github.com/VictorLiwentao/math/tree/0c1a1de10e8c9659736a3138ce06f3a87691eaf7/docs/research-notes/ghioca-tucker/lean)

This folder preserves the December 5 edition’s rank 372. The [January 1 status history](https://www.proofatlas.ai/data/open-problems/top500-v36-status-14.json) records **former rank 342**, removed from the active list on December 24 with credit to [Zhang and Yang](https://hexagonmath.org/2612.02288v2). The revised paper also compares [Zhu’s examples](https://hexagonmath.org/2612.06240v2). Theorems 1.1 and 7.1 are written proofs. The Lean project checks selected steps, including the mixed-form calculation for the varying family.

[December 13 draft, 9 pages](dmm.pdf) · [Proof audit and prior work](verification.md) · [LaTeX](dmm.tex) · [Equations](equations.txt) · [Exact checks](check.py) · [Run log](checks.log)

If a curve contains a dense set of points with finite forward orbits, must some compatible dynamical system give the **curve itself** a finite orbit?

**No.** Theorem 1.1 gives a quintic endomorphism of projective three-space and a smooth curve of degree 40 and genus 181, both defined over $\mathbb Q$. Infinitely many points of the curve over $\overline{\mathbb Q}$ have finite orbits. For every polarized map commuting with any positive iterate of the quintic, the images of the curve are pairwise distinct. The argument also excludes witnesses defined only on a smaller periodic variety.

## What the rational example adds

[Adam Henriksson’s December 8 preprint](https://doi.org/10.5281/zenodo.24961306) already gives a proposed complex counterexample to the [Ghioca–Tucker conjecture](https://doi.org/10.1017/S0004972720000477). It chooses 80 algebraically independent coefficients. This is why the catalogue classifies the original question under prior results.

This draft uses the same invariant quadric and a different obstruction to commuting maps. Smoothness of one divisor on an abelian surface suffices. The condition holds on a nonempty Zariski open set, and equation (6.2) specifies an example using integers.

The field matters for [DeMarco and Mavraki’s small-points prediction](https://arxiv.org/pdf/2407.10894v2#page=4). Here the points on the nonspecial curve are algebraic and have canonical height exactly zero. Theorem 7.1 also gives a family varying in moduli with dense preperiodic points, dynamical rank **1** and relative special dimension **2**.

## Where the proof turns

1. **Force the ambient space** · The curve starts outside a quadric and lands on its diagonal after one step. Every infinite subsequence of later images has dense union in the quadric. A periodic variety containing the curve must be all of projective three-space.
2. **Extract a scale** · A commuting witness would give two maps from the same abelian surface to the product of two elliptic curves. Infinitely many common tangent directions force their differentials to differ by a scalar of modulus strictly less than one.
3. **Exclude every witness** · Equation (5.4) forces coincidences among pullbacks of a smooth curve of genus 257, up to a fixed divisor and its iterated pullbacks. The branch values of its Gauss map force any coincidence to occur at equal iterates. Riemann–Hurwitz then forces equal degrees, contradicting the scale. The fixed divisor has too few components to absorb the discrepancy.

The existence argument in Sections 2–5 is independent of computation. Section 6 verifies the explicit coefficients. Section 7 gives the arithmetic and family consequences. Section 8 records a separate observation about tangent lines under a specified convention at critical points.

## Reproduce the example

Use Python 3.12, a recent TeX Live installation with AMS, Latin Modern, microtype and TikZ, and a shell with `sha256sum`. Check the distributed files before rebuilding.

```sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python check.py > rerun.log
diff -u checks.log rerun.log
./build.sh
```

The checker verifies polynomial identities, intersections with the branch locus and three matrix ranks over the field with 101 elements. It requires memory for a dense matrix of 11,211 by 4,495 entries. The exclusion of all commuting witnesses is a written mathematical proof. See the linked revision for the exact scope of the Lean lemmas.

[Back to the catalogue](../../README.md)
