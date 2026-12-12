# Statement, proof audit and checks

## The target

The [ProofAtlas Top 500](https://www.proofatlas.ai/open-problems/) entry at rank **259** in the December 5, 2026 edition has identifier `problem.nirenberg-problem-on-the-two-sphere`. The [downloadable record](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) gives this exact target.

> Characterize exactly the smooth functions K:S^2->R for which there is a smooth real function u on S^2 such that the metric e^(2u)g_round has Gaussian curvature K, where g_round is the standard unit round metric.

The downloaded JSON had SHA-256 `2b30f24c422bd6f697fad36ba12b12ea49f6a5630e4f74d7802ff410674bed98`. The live page linked to that edition when checked on December 12. The record describes the problem as open with solved subclasses. Its status does not assess the present draft.

[Struwe, §4](https://doi.org/10.1007/s00032-022-00370-1) gives the geometric question and equation (4.1) before focusing on positive functions. [Anderson, §1](https://arxiv.org/pdf/1707.02938#page=1) states the general range problem. [Platt, §1](https://arxiv.org/pdf/2603.29544#page=1) includes a sign-changing example with multiple solutions. These sources use pointwise conformal prescription. No change of coordinates on the sphere is allowed in the theorem here.

## Why the characterization has both directions

* The test in equations (1.3)–(1.6) uses only harmonic coefficients through degree 4n, rational operations, real algebraic constants and a finite symmetric eigenvalue. Neither a solution nor the solution of a truncated nonlinear PDE is an input. The matrices are compressed only after all shifts have acted. The limit applies to every smooth real K.
* The shift by the squared negative Sobolev norm in (1.3) completes a square. Lemma 3.1 shows that any positive limiting score forces approximate metrics with a common positive lower bound on the reciprocal length factor. Gauss–Bonnet and Lemma 2.1 prevent a large reward from overwhelming a large residual.
* Proposition 2.2 uses strong convergence of the curvatures in the dual of the round H¹ space. A uniform upper bound on the length factor gives H¹ control of its square. The mean equation then gives a region of positive measure where the length cannot collapse. Testing against the logarithm bounds its full H¹ norm. The limit solves the equation, and smooth data give a smooth solution by elliptic regularity. No sign of K is assumed.
* Conversely fix any number t strictly below the minimum reciprocal length factor of a realizing metric. Then the square root of the difference is smooth. Proposition 4.3 translates a finite-dimensional Gaussian to this profile. The translation size is O(n), while the squared Hermite density has a polynomial factor of degree n³. Lemma 4.2 quantifies the truncation error independently of dimension. The noise stays bounded in H² and converges to zero in H¹ fast enough to absorb the penalty factor n. This step is needed because a fixed-dimensional moment theorem alone does not imply a diagonal limit.
* At the boundary the proof approaches the optimum from below and uses compactness for attainment. It never differentiates the square root at a zero. The construction covers degenerate, nonsymmetric and sign-changing data.
* Theorem 5.1 makes each failed fixed bound detectable by a strict finite matrix inequality, given a bound for the L² norm of K. The proof computes constants without bounds on derivatives of K. Excluding all metrics requires excluding every floor 1/j. One failed floor does not exclude all metrics.

## A separate sharpness theorem

For a fixed upper bound on the length factor, a forbidden smooth target has a positive H⁻¹ distance from the admissible curvature functions. Matching degrees through L therefore costs at least a constant times L in L². The upper bound in §6 uses two disjoint pairs of polar points and two separated frequencies. Their amplitudes have squared sum equal to the desired correction up to a small adjustable low polynomial. Each rapidly oscillating term has a spectral gap when paired with the low tests along the appropriate meridians. The fixed smooth cutoffs allow repeated integration by parts without polar boundary terms. A continuous map of a small finite-dimensional ball into itself then cancels the remaining low discrepancy exactly. This proves the interpolation claim without any spectral computation on the large Hermite matrices.

## What the script verifies

The script uses exact arithmetic. It was run with Python 3.12.14 and SymPy 1.14.0.

1. Construct a rational orthogonal harmonic basis through degree four. On the first level, the reciprocal profile has the form v = a² + (b + Y)², where Y is a linear harmonic. Direct sphere differentiation agrees with the triple-integral formula in all 25 output coefficients as polynomial identities.
2. Compute all first-level linear blocks, the squares before compression and the scalar reward by two methods. One uses Gaussian raw moments. The other follows raising and lowering paths, using the Gram matrix of the columns before compression to compute each square. All entries agree. The first level gives zero after taking the positive part for the round sphere, the affine Kazdan–Warner example and the negative constant.
3. Verify that the reciprocal profile in §7 gives mean coefficient −1, vanishing degree-one coefficients and a pointwise floor above one. Its curvature matches the first two degrees of a forbidden target.
4. Check rational upper bounds for the three moments on page 10. Together with the translated polynomial density they certify the lower bound s₆₄(1) > 0.7 without forming the full matrix.

The script does not test the universal limit, PDE compactness or the interpolation proof by finite enumeration. The paper supplies those arguments.

## Literature and limitations

[Chen and Li (1995)](https://doi.org/10.1002/cpa.3160480606) has a title suggesting a general necessary and sufficient condition. The publisher's abstract specifies rotational symmetry and nondegeneracy for the stated equivalence on the sphere. [Lasserre, §4](https://arxiv.org/pdf/1009.0125) gives the established moment and generalized eigenvalue method underlying the polynomial-density step. [Cortés et al.](https://arxiv.org/abs/2602.12368) and [Platt](https://arxiv.org/abs/2603.29544) discuss the geometric problem and numerical approaches.

Searches included arXiv and OpenAlex for Nirenberg, Gaussian curvature prescription, spectral and harmonic characterizations, weak limits, and moment methods. I did not locate the same spectral limit and sharp interpolation dichotomy. I could not inspect the full text of [Min Ji's 2009 paper on analytic characterizations](https://doi.org/10.1016/j.jde.2008.04.012). The literature check is incomplete. No priority claim follows.

The proposed answer is an infinite analytic criterion. Its mathematical scope should be distinguished from a simple geometric classification, a fast algorithm or a generally terminating decision procedure. The main independent checks to seek are the projection and shift conventions, the exponents in the joint growing-dimensional limit, and the uniform oscillatory remainder in Lemma 6.1.
