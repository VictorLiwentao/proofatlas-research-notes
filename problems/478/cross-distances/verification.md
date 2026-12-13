# Verification and scope

[Mathematical argument](README.md) · [Finite checks](check.js) · [Recorded output](checks.log) · [Problem entry](../README.md)

## What is settled by which input?

The [catalogue question](../README.md) is the existence of an everywhere dense subset of the plane all of whose mutual distances are rational. It is also [Erdős Problem 212](https://www.erdosproblems.com/212). The latter numbering is independent of the ProofAtlas numbering. Throughout the paper a generalized circle includes the point at infinity exactly when it is a line.

| Statement | Dependence |
|---|---|
| Section 2, negative answer to the original question | Directly from Theorem A in the linked OpenAI preprint for degree-one points on a product of two lines over one fixed number field |
| Lemma 4 and Theorem 5, geometry of the eight-landmark cover | Algebraic geometry in characteristic zero, independent of the height preprint |
| Corollary 8, classification on a fixed proper algebraic locus | Theorem 5 and Faltings for curves |
| Theorems 1 and 2, uniform two-set and eight-landmark bounds | Weak Bombieri–Lang over number fields, Abramovich’s fibered power theorem and the argument in the draft |
| Section 8, sharp examples | The elliptic curve group law and Nagell–Lutz |
| Section 9, a procedure for finding a uniform bound | Effective arithmetic input in Theorem A, including its prescribed-constant clause |

In particular no uniform version of Bombieri–Lang with numerical bounds is needed as a black box. The effective argument gives a termination proof, with no practical threshold computed.

## Priority and recent reports

1. [Tao](https://terrytao.wordpress.com/2014/12/20/the-erdos-ulam-problem-varieties-of-general-type-and-the-bombieri-lang-conjecture/) and [Shaffaf](https://arxiv.org/abs/1501.00159) gave earlier conditional resolutions. The [Ascher–Braune–Turchet theorem](https://arxiv.org/abs/1901.02616) already covers large **one-set** configurations under Lang. The [statement record](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/library/distance_problems/ascher_2019_erdos_ulam_problem_lang_s_conjecture/theorem_1_1.md) records its exact general-position convention. We do not claim the four and three counts themselves as new.
2. A December 2026 [higher-dimensional manuscript](https://hexagonmath.org/pdf/2612.00825v3) is cited by both the [four-center notes](https://github.com/Dugongue/MathProofs/tree/aea3df26edb9c8a17f415912b9a7c287ae31f4c4/RationalDistancePointsFromFourCentresAreUniformlyFewOrFillACurveFamily) and the Lean file below. The claim is recorded here from those sources. We did not rely on that manuscript or on a uniform numerical height statement from its references.
3. On December 13 a [separate Lean argument](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6c70c617dc621abaf939342d38371d37f251e68a/lean/Conjectures/Cuts/Refute1faaf91a10bd9fd45b60a2e3.lean#L851-L854) was [merged upstream](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10480). Its endpoint explicitly negates the dense-set existential on the complex plane. Its source describes a sixty-mark height argument. We read the statement and method and did not replay its dependency tree. It is separate from the four-mark argument in Section 2.
4. For the arithmetic input we read [Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L267) and [Theorem C](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L437-L454) in the December 11 source. Apply C(i) with empty boundary and the same number field for both fields. Finiteness off a proper exceptional set gives non-density in positive dimension. Alternatively Section 9 uses A. The [release notes](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) describe a research collection with varying verification status. We have not independently certified those proofs.

This is why the catalogue places the original question under prior results. The proposed contribution here is the classification of low-genus projections and the uniform cross-distance argument for arbitrary real sets. The sources above and GitHub searches left novelty of these stronger statements undetermined. A complete literature search would need to check other terminology for bipartite distance problems and the latest manuscripts directly.

## Points to check in the argument

- **Four landmarks.** At a good prime meeting a horizontal and a vertical mark, the single truncated charge is paid for by at least two units of total intersection, even if the two labels differ. At an isolated simple vertical or horizontal contact, the corresponding square has odd valuation. The same check for a lone simple pole uses all four products. The excess in the height inequality is $3-5/2-1/4=1/4$.
- **Projection versus cover.** The genus in (1) on the left is that of the normalization of the curve upstairs. The degrees $d,e$ are taken on the normalization of its image. Computing both on the same curve would lose the estimate. The local square-class group of a complex Laurent series field has order two, so dependent radicands do not raise the local index beyond two.
- **Degree two.** Genus alone leaves the profile with one double match and eight single matches. Each singleton spends a separate mismatch. There are at most four to spend.
- **Paired marks.** The ninth mark, infinity, is essential. When a reflected off-circle landmark is another landmark, their labels are different even though their locations are shared. This keeps two branch locations in that orbit.
- **Uniformity and coefficients.** The arithmetic input is applied to a fixed family of equations with rational coefficients. In particular no number field containing arbitrary real landmarks has to be chosen. If the quadratic evaluation matrix has rank less than six, the auxiliary rational polynomials may differ from the original distance polynomials. Bézout forces agreement on every component carrying enough of the chosen evaluation points.
- **Projecting rational points.** The generic projection in Corollary 7 only needs to separate a chosen finite subset. One projection is never required to separate all complex points.
- **Quantifiers.** The proof may take any finite subset of an infinite completion set. The possible circles in Theorem 2 are fixed by the eight landmarks. Section 7 uses a new eight-element subset to exclude a proposed circle whenever three off-circle orbits occur. This does not require any within-set rational distances.
- **Collinear sets.** When the two supporting lines are perpendicular, a linear difference of squared distances can be constant. The squared-distance parameter in the last case of Section 7 is at most two-to-one. That case needs five distinct translates, and the size assumption supplies them.

## Reproduction

Run `node check.js` with a current Node.js version and compare with [checks.log](checks.log). The code has no external dependencies. It was run using a V8 JavaScript runtime with exact integer and rational arithmetic.

The checker enumerates all $3^9$ profiles in the degree-two step. It verifies positivity of the quadratic obstruction and its increasing forward difference at the first relevant degree. It also computes eight elliptic multiples, checks all 66 pairwise distances in the twelve-point sample and repeats those checks after inversion. The inverted circle has center $(0,49/10)$ and radius $1/10$.

These checks catch finite algebra and transcription errors. They do not certify the infinitude argument, the uniformity theorem, the arithmetic input or the entire paper in Lean.
