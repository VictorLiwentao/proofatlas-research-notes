# Verification notes for the rational Ghioca–Tucker counterexample

[Manuscript](dmm.pdf) · [Source](dmm.tex) · [Exact computation](check.py) · [Output](checks.log)

## Target and prior work

The source is [Ghioca and Tucker, Definition 1.1 and Conjecture 1.2, p. 155](https://doi.org/10.1017/S0004972720000477). The [authors’ manuscript](https://personal.math.ubc.ca/~dghioca/papers/DMM-intersection-1209.pdf#page=2) has the same question. The [December 5 ProofAtlas dataset](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) labels this as 372, ID `problem.omission-w057061.dynamical-manin-mumford-special-subvarieties`. The SHA-256 of the dataset consulted is `2b30f24c422bd6f697fad36ba12b12ea49f6a5630e4f74d7802ff410674bed98`.

The question concerns a smooth projective variety $X$ in characteristic zero, a polarized endomorphism $f$ of $X$, and a subvariety $Z$ containing a Zariski-dense set of geometric preperiodic points. It asks for $Z\subseteq Y\subseteq X$, a polarized endomorphism $g$ of $X$, and integers $n\geq 1$ and $0\leq a<b$ with

$$
f^n(Y)=Y=g(Y),\qquad f^n g|_Y=g f^n|_Y,\qquad g^a(Z)=g^b(Z).
$$

The original paper takes both exponents positive. Applying $g$ once converts an equality with $a=0$ to one with positive exponents. The proof uses equality in the invariance condition, as in the Atlas entry. For irreducible $Y$, containment would already imply equality since $f$ is finite. The [DeMarco–Mavraki definition, p. 2](https://arxiv.org/pdf/2407.10894v2#page=2) allows the second map to be defined just on $Y$. Lemma 2.2 forces $Y=X$ before the proof uses a global map.

### Which result came first?

- [Ghioca, Tucker and Zhang](https://doi.org/10.1093/imrn/rnq283) used two different complex multiplications on an elliptic curve to disprove the older preperiodicity assertion. Simultaneous doubling fixes the diagonal and commutes with the two multiplications. The revised specialness question allows that witness.
- [Adam Henriksson, December 8, 2026](https://doi.org/10.5281/zenodo.24961306) gave an earlier proposed disproof of the revised statement over the complex numbers. The Zenodo metadata title is *dmm*. The [PDF](https://zenodo.org/api/records/24961306/files/Dynamical_Manin_Mumford_v1.pdf/content) is titled *A counterexample to the special-subvariety form of dynamical Manin–Mumford*. Its SHA-256 is `5b18bf8d8760307e6b50a875eeeb67a724a342ff34505dfe0e99333396f725f2`. The same PDF appears in [a second deposit](https://doi.org/10.5281/zenodo.24961775). The preprint identifies itself as a preliminary AI-generated draft.
- Section 3 of that preprint chooses 80 coefficients algebraically independent over the algebraic numbers. Lemma 3 uses transcendence of normal multipliers. One cannot infer a number-field example by avoiding countably many proper loci on a countable field.
- The present paper shares the elliptic maps, invariant quadric and idea of taking a curve one step before the diagonal. It uses a rational form of the quadric and replaces the multiplier argument by a comparison of divisors. The proof requires finitely many open conditions. It uses no conclusion of the preprint.
- The literature check included the two versions of the Ghioca–Tucker paper, the above deposits, the papers in the bibliography, and searches of arXiv, Crossref, OpenAlex and DataCite for the special-subvariety formulation, counterexamples and the relative conjectures. No earlier instance of this number-field construction was identified in those sources. This is a dated search record, with no claim of priority for the original disproof. Short metadata titles such as *dmm* are a reason for caution.

## Tests of the proof

| Possible gap | Where it is addressed |
|---|---|
| The two elliptic maps involve $i$ | Complex conjugation interchanges the rulings of $XW=Y^2+Z_0^2$. The four lifted forms in (6.2) have integer coefficients. |
| The special curve might be a component of the quadric | Lemma 2.2 excludes even containment. Upstairs this would put the irreducible genus-257 curve inside a finite union of elliptic translates. |
| Dense preperiodic points might require transcendental coordinates | Torsion points are algebraic. The diagonal maps into the invariant quadric, and the finite surjection from $Z$ to the diagonal lifts infinitely many distinct points over $\overline{\mathbb Q}$. No density of $\mathbb Q$-rational points is asserted. |
| A witness could commute only on a periodic component or with a high iterate | Lemma 2.2 applies to every positive iterate. A periodic component containing $Z$ contains the quadric and points outside it. It must fill the ambient space. |
| The witness might move or ramify along the quadric | Section 5 allows the common image $H$ to be singular or different from $Q$. The orders $e_a,e_b$ are arbitrary positive integers. |
| The correspondence could be reducible | Lemma 3.1 transports the paired curves forward and selects a periodic surface component still containing infinitely many pairs. The finite projections have two-dimensional image. |
| Coincidences could occur at different iterates | Lemma 4.1 compares branch **values**, which are unchanged by precomposition with a surjective étale cover. At least three values force the two iterate indices to agree. |
| A fixed correction could account for all discrepancies | In (5.4) fix one component of $U_j$ outside the support of $D$ and let $N$ vary through multiples of the return time. Its images would have to be among finitely many curves, but their projections are all different by Lemma 4.2. |

### A second check of the translate step

The paper uses Raynaud’s theorem. The following direct argument gives the same geometric input in Lemma 3.1 without requiring a torsion theorem.

Normalize the periodic surface $V$ and lift its return map $\Phi$ to the normalization. The lift is finite because its composite with the finite projection $u$ is $A^m u$, which is finite. The pullback $L$ by $u$ of the product polarization on $T$ is ample and satisfies $\Phi^*L\equiv 5^m L$. On the dense open set where both projections are étale, let $M=dv(du)^{-1}$ in invariant coordinates. Its entries are rational functions. Differentiating the two return relations gives

$$
M\circ\Phi = (dA)^m M(dA)^{-m}.
$$

The matrix $dA$ is diagonal. Each nonzero entry $b$ of $M$ therefore satisfies $b\circ\Phi=c b$ for a nonzero constant $c$. Its effective pole divisor $P$ satisfies $\Phi^*P=P$, with pullback of Weil divisors defined by orders in codimension one. Since $\deg\Phi=5^{2m}$, pushing forward gives $\Phi_*P=5^{2m}P$. Intersecting with $L$ and applying the projection formula gives $5^{2m}(P\cdot L)=5^m(P\cdot L)$. Thus $P=0$ by ampleness. On a projective normal variety every such $b$ is constant.

Consequently the tangent plane of the smooth locus of $V$ is constant in invariant coordinates. In a local logarithm chart a smooth patch of $V$ is open in an affine translate of that plane. Every sufficiently small translation along the plane makes the patch overlap itself in an analytic open subset. Irreducibility gives equality of the translated surface and $V$. The closed translation stabilizer therefore has dimension at least two, and at most two because one of its orbits lies in $V$. The orbit of its identity component is the whole surface. This gives the translate and the étale projections used in the sequel. Torsion of the translating point is unnecessary for the divisor comparison.


## Arithmetic and family consequences

The references below use the [January 2026 version of DeMarco and Mavraki](https://arxiv.org/abs/2407.10894v2), published in [L’Enseignement Mathématique](https://doi.org/10.4171/LEM/1102).

- **Point base.** In Conjecture 1.3 the allowed codimension is zero. A special irreducible subvariety containing the curve with equal dimension would be the curve itself. Theorem 1.1 rules this out. Every preperiodic point has height zero, so infinitely many distinct algebraic preperiodic points give a generic small sequence on the curve. This contradicts the prediction in Remark 1.4 for 1.3. It also contradicts the prediction for 1.1 since the required power of the Green current has exponent at least two on a curve.
- **One-dimensional base.** The fixed point used in Theorem 7.1 has a normal eigenvalue varying affinely with the parameter. This excludes a family of conjugate maps. The geometric generic curve cannot be special. Its containing surface $V(B_\tau)$ is preperiodic for the family map itself and is geometrically integral, giving relative special dimension exactly two.
- **Rank.** The projection to projective space of every positive iterate on the total family of curves factors through the fixed diagonal. The approximating forms have zero square on this total space. Local uniform convergence of the potentials passes the identity to the Green current. The degree on each fiber is positive, giving rank one, also by their Proposition 2.2. This contradicts the implication from density to maximal rank in 1.1 and its restatement 2.3. Their proved converse, Theorem 1.5, is unaffected.
- **Scope.** Over the one-dimensional base the containing surface has relative codimension one for the curve. That meets the weaker bound of 1.3. The point-base example is the disproof of that statement. The construction leaves open formulations allowing a forward image of the original curve to be special. The tangent calculation in Section 8 uses the partial action defined when the specified line survives each derivative. It does not apply to an everywhere unramified orbit.

## Reproducing the finite checks

The [script](check.py) uses `Z` for the projective coordinate $Z_0$. It derives the two rational functions by elliptic addition, tests coprimality, constructs the four integral forms, substitutes the Segre coordinates, checks $q(F)=qB$, and compares all five expansions to [equations.txt](equations.txt). It tests the eight branch lines and their sixteen crossings with $i\mapsto 10$ modulo 101. This is a homomorphism because $10^2+1=101$.

The rows of each matrix are all degree-matched monomial multiples of the generators. A maximal minor nonzero modulo 101 is a nonzero integer. Full column rank therefore puts **every** monomial of the indicated degree in the ideal over the rationals. A common projective zero over any characteristic-zero extension would annihilate even all pure powers of the coordinates, which is impossible.

| Excluded locus | Degree | Rows | Columns | Exact rank modulo 101 |
|---|---:|---:|---:|---:|
| Common zero of the quintics | 17 | 1,820 | 1,140 | 1,140 |
| Singular point of the normal section on the quadric | 21 | 5,460 | 2,024 | 2,024 |
| Singular point of the residual curve | 28 | 11,211 | 4,495 | 4,495 |

The branch-line tests are essential. Smoothness on the quadric alone need not survive the ramified double covers. Avoidance of crossings and transversality to every branch line ensure smoothness upstairs.

The [recorded output](checks.log) was reproduced in a clean directory using CPython 3.12.14, SymPy 1.14.0, mpmath 1.3.0 and python-flint 0.9.0. The paper was built with pdfTeX 1.40.26. See the [reproduction instructions](README.md#reproduce-the-example). The finite checks certify the example used in Section 6. The geometric and dynamical arguments are written proofs, with no claim of external review or formal machine verification.
