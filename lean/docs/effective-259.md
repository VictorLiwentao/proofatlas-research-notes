# #259 · Finite obstructions at a prescribed floor

[Manuscript §5](../../problems/259/paper.tex) · [Main theorem](259.md) · [Matrix and rate](spectral.md)

For a smooth real target K and b > 0, the test takes B ≥ max(1, ‖K‖₂), where the sphere area has total mass one. For each rational t with 0 < t < b, evaluate

\[
D=B/b^2,\quad E=B\,4^{\lceil2D\rceil},\quad
S=1+B+b+E+D+(b-t)^{-1},\quad C=200S^6.
\]

At each integer n ≥ 64C² set r = t − 10²¹ C⁸ h(n)/n, with h(n) = 1 + ∑ₖ₌₁ⁿ 1/k. Theorem 5.1 states that **β(K) ≥ b exactly when every test has sₙ(K) ≥ r**. One strict failure suffices to rule out this floor. The theorem gives no upper bound on the first such failure.

## Lean theorem map

All paths below lie in the namespace `ProofAtlas.Nirenberg`.

| Manuscript step | Source and declaration | Verified conclusion |
|---|---|---|
| §5, oscillation | [Oscillation](../ProofAtlas/Nirenberg/Oscillation.lean) · `Harmonic.inverse_eigen_sq`, `centered_sq_le`, `centered_h2` | Subtracting the mean gives pointwise and H² bounds from the L² norm of the Laplacian. The positive-frequency sum telescopes. |
| §5, uniform bounds | [Oscillation](../ProofAtlas/Nirenberg/Oscillation.lean) · `Harmonic.lap_bound_of_floor`, `minimum_le_size`, `reciprocal_bound` | A realizing u with exp(−u) ≥ b satisfies ‖Δu‖₂ ≤ D and exp(−u) ≤ E. |
| §5, fourth moment | [GradientBound](../ProofAtlas/Nirenberg/GradientBound.lean) · `Harmonic.gradient_fourth` | ∫\|∇u\|⁴ ≤ 350000 D⁴. The quantitative argument below uses this sufficient bound. |
| §5, chain rule | [ProfileChain](../ProofAtlas/Nirenberg/ProfileChain.lean) · `Harmonic.profile_chain`, `profile_norm_bound` | For w = √(exp(−u)−t) the formula for w−Δw controls the squared H² norm of the profile. |
| §5, constants | [FloorSize](../ProofAtlas/Nirenberg/FloorSize.lean) · `testD`, `testE`, `testS`, `testC`, `profile_size` | The resulting bound is ‖w‖²_{H²} ≤ C²−t with the specified C. |
| Proposition 4.3 | [ProfileRate](../ProofAtlas/Nirenberg/ProfileRate.lean) · `Spectral.Series.profile_rate` | The exact lower bound applies at n ≥ 64C² from the squared-size bound. |
| Theorem 5.1 | [Obstructions](../ProofAtlas/Nirenberg/Obstructions.lean) · `test_threshold`, `finite_obstructions`, `eventual_failed_tests` | The criterion holds in both directions. If β(K) < b, some rational t in the stated range gives strict failures for all sufficiently large n. |
| Uniform exclusion | [Obstructions](../ProofAtlas/Nirenberg/Obstructions.lean) · `spectralScore_congr`, `obstruction_of_failure` | A failure excludes all smooth targets matching the coefficients through 4n under the same norm bound. |
| Matrix form after Theorem 5.1 | [Determinants](../ProofAtlas/Nirenberg/Determinants.lean) · `failed_iff_posDef`, `failed_iff_minors` | A failure means r > 0 and positivity of every principal minor of the shifted matrix. This includes the empty minor, equal to one. |

## Proof audit

The formal argument uses the attained optimum when β(K) ≥ b. This includes equality at b. The strictly smaller t ensures that the positive square root w exists smoothly. The centered function f = u − ∫u satisfies 2|∇u|² = Δ(f²) − 2fΔu. The spectral product estimate applied to f² gives the fourth-moment estimate in the table. This route avoids needing the sharper intermediate bound ‖∇u‖₄ ≤ 6D from the manuscript.

Writing A = ES/2, the chain rule and the three-term square inequality bound the squared profile norm by

\[
3\big(E+A^2D^2 + [A(A+1)]^2\,350000D^4\big).
\]

Since E+D ≤ S, we have ED ≤ S²/4. Thus AD ≤ S³/8 and A(A+1)D² ≤ S⁶/8. This leaves room for t under the original cap (200 S⁶)². The matrix estimate uses the combined square t + ‖w‖²_{H²}. Consequently neither the test threshold nor the permitted levels change.

For the reverse implication choose a rational number strictly between β(K) and b. Then r tends to t and sₙ(K) tends to β(K). Both the level restriction and strict failure hold eventually. No uniform convergence over targets or rational floors is used.

For a real symmetric matrix M the Rayleigh maximum gives λₘₐₓ(M) < d exactly when dI−M is positive definite. Sufficiency of the principal minor tests follows from the coefficients of det(XI+A), where A = dI−M. Each coefficient is a positive sum of principal minors. A nonpositive eigenvalue of A would give a nonnegative root of this polynomial. The shifted test uses d = r + n ∑ Kᵢ²/(1+λᵢ) over modes through 4n. These statements concern exact comparisons of real numbers. They make no assertion about the running time of a decision procedure.

## Computing the entries

[Monomials](../ProofAtlas/Nirenberg/Monomials.lean) and
[RationalModes](../ProofAtlas/Nirenberg/RationalModes.lean) use lists of
coordinate indices to represent monomials. If w has length d and contains
m occurrences of i, the normalized integral of the product of i with w
is m/(d+2) times the integral with one copy of i removed from w.
The result is zero when i is absent. The identity follows from Green's
formula with the coordinate eigenfunction and the tangential gradient
pairing of two coordinates. In `Harmonic.Exact`, `average_mono` proves
this recursive algorithm correct, including the constant integral one.

The real and imaginary sectors and their associated harmonic recurrences
use rational lists of terms. The theorem `eval_mode` identifies their
evaluation with the polynomials defining the orthonormal system. The
rational functions `square` and `triple` compute the unnormalized integrals.
Theorem `gaunt_eq` divides the latter by three positive normalizing roots.
Theorem `gaunt_algebraic` proves algebraicity over ℚ for every triple.

[Arithmetic](../ProofAtlas/Nirenberg/Arithmetic.lean) proves
`Arithmetic.matrix_affine` for every pair of row indices. The matrix is
affine in the finitely many observed coefficients. The constant term and
the weights are algebraic by `fixed_algebraic` and `linear_algebraic`.
Theorem `prescribable_iff_minors` combines the sign tests into a second
criterion for existence. At least one floor 1/(j+1) must pass every
rational test at every sufficiently large level specified by that test.
[Examples](../verification/Examples.lean) evaluates several exact moments.
