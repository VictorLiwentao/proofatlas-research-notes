# Verifying the proposed formula for the sharp Lieb–Oxford constant

Wentao Li and ChatGPT (OpenAI) · December 11, 2026 · Research draft

[Paper](lieb-oxford.pdf) · [LaTeX](lieb-oxford.tex) · [Arithmetic](formula.py) · [Tests](check.py) · [Recorded output](check.log)

## What would constitute an answer?

The [December 5 ProofAtlas data](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) give rank 378 to the following problem. The record identifier is **problem.top500-omission-w045049-optimal-lieb-oxford-constant**.

> Determine the exact least universal C_LO for which E_ind(P) ≥ -C_LO ∫_(R³) ρ_P(x)^(4/3) dx for every N≥1 and symmetric probability distribution P on (R³)^N with finite terms, where E_ind is expected pairwise Coulomb energy minus one half of the Coulomb self-energy of the one-particle density ρ_P. Completion requires a matching universal lower bound on energy and an optimality construction, not just a better numerical estimate.

For the mathematical definitions see [Lewin, Lieb and Seiringer, equations (2) and (7)](https://arxiv.org/pdf/2203.12473#page=2). In the paper the expected counting measure has mass N. The sign convention is F = −E_ind, so an upper bound on F gives the required lower bound on energy.

The proposed answer is an absolutely convergent series of rational terms with an explicit error bound. Its finite sums are specified by integers, Euclidean distances rounded by integer square roots, integer cube roots, and rational arithmetic. They require no continuum optimization, unknown constants, or input from an optimal law. For each n the two claims are

1. Every law in the question satisfies F ≤ (bₙ + 12 · 2⁻ⁿ) I.
2. A specified symmetric law on 3 · 2^(3n) particles satisfies F > bₙ I.

The first claim passes to the limit. The second excludes every constant strictly smaller than that limit. This is the sense in which the paper proposes an exact solution. A practical decimal calculation, a formula in familiar constants, and a proof of the proposed equality with a body-centred cubic lattice energy would be different achievements. None is claimed here.

## Where to check the proof

| Location | Check | Reason |
| --- | --- | --- |
| pp. 3–4, Lemma 3.1 | Average the fraction of intersection of two balls of radius ru/2 using weight 12u³(1−u²). | A single radius need not yield a positive-definite remainder. The mixture equals the potential of the difference of two independent uniform points in the ball of radius r/2. |
| pp. 4–5, Proposition 3.2 | Compare the density budget before and after splitting. | The local self term is 6m/(5r). A factor of two is lost if the diagonal in the quadratic form is miscounted. The budget decline is at least 5(m−πM/12)/(3r), which exceeds the self term at every active node. |
| pp. 5–6, Lemma 4.1 | Transfer one particle between independently sampled configurations. | The cap on actual particle count is needed. A bound on the mean alone cannot control the total number of pairs. The argument follows Di Marino, Lewin and Nenna. |
| p. 6, Lemmas 4.2 and 5.1 | Add a distant dilute cloud, and smooth each occupied slot independently. | Padding gives the required fixed particle number. The denominator is bounded above, the direct term below, and the expected pair cost above. A mixture over rows alone would generally have random count. |
| p. 7, Proposition 5.2 | Two distinct positive scores imply that some array strictly exceeds the moment ratio. | The positive margin pays for padding at a finite explicit radius, so the witness is an actual probability law, even at fixed n. |
| pp. 7–8, Lemma 6.1 | Work with I = 1. Integrate the direct kernel error over all pairs and count only within-cube pairs for the pair cost. | Replacing a Coulomb singularity by a pointwise uniform error would be invalid. The difference kernel has squared L² norm 4πa. |
| p. 8, §6.3 | Optimize the row mixture at fixed means, reduce to d + 1 rows, then round down. | Each lost row may carry K points. The rounded mass loss is at most K(d + 1)/Q. The direct loss is proportional to the mass of that cube, so its sum is bounded even when the original support is arbitrarily large. |
| pp. 8–9, conclusion | The upper certificate must hold for all N with the same bₙ. | The levels first bound every bounded-count law of mean ≤ M after replacement, then apply the uniform particle reduction. The density rounding and moment estimates use only the elementary bound C_LO ≤ 8. |
| p. 9, Corollary 7.1 | Limit the occupied slots per row when N is small. | Restricting the original law to a ball may change its count. The retained count remains ≤ N. The use of the next level ensures its mean is within the allowed mass cutoff. |

For a short algebraic check of the crucial budget inequality, on 1 ≤ y ≤ 2 use

    27/16 − y³(2 − y) = (y − 3/2)² (y² + y + 3/4).

At y = 3r(ρ/M)^(1/3) this leaves a deficit of at most M/(16r³) per unit of volume. A piece need only lie in a ball of radius r. It need not itself be a ball.

## A separate derivation of a weaker particle bound

The following averaging argument also gives the exponent in Theorem 1.2, with 10 in place of 5. It checks the treatment of arbitrarily concentrated or diffuse densities independently of the budget calculation, using the same one-step lemma.

Start with a bounded support and choose a point X with density ρ/m. At a node A of radius r and mass m_A > M, draw u with the paper's mixing density and a center z uniformly in B(X,ru/2). The next piece is A′ = A ∩ B(z,ru/2). Conditional on the history of balls, X has density ρ 1_A / m_A because the likelihood of each ball at a point is proportional to its membership indicator. Thus the law of a child is weighted by m_A′ / m_A against the integrated restriction measure of Lemma 3.1. Dividing the one-step inequality by m_A and iterating now costs at most

    (6m/5) E Σ_active 1/r.

At each active node, the part where ρ ≤ M/(2ωr³) has mass at most M/2, with ω = 4π/3. Conditional on the node, X belongs to the complementary part with probability at least 1/2. In expectation one may therefore bound the sum by twice the sum restricted to inverse radii below (2ωρ(X)/M)^(1/3). They at least double, so the restricted sum is at most twice this threshold. Integrating against ρ/m gives total loss at most (24/5)(2ω)^(1/3) M^(−1/3) I < 10 M^(−1/3) I. The finite depth estimate in Proposition 3.2 justifies iteration. The paper's deterministic budget gives the stronger coefficient 5.

## Scope of the computational checks

Run these commands in the unzipped directory with Python 3.10 or newer, without optimization flags.

~~~sh
python3 -B check.py
python3 -B formula.py
~~~

The first command checks the overlap and potential formulas at rational distances, the polynomial factorization, numerical constants using π < 22/7, the true scale parameters and selected sparse arrays for levels 1 through 24, and 216 checks on the two kernels. Two implementations score all 6,561 arrays in an auxiliary eight-cell example and compare the exact moment ratio and the maximum. A separate test checks the padding margin for one witness. The example has two rows with two slots each and moment exponent nine. It is deliberately distinct from every actual level. The second command prints sizes only.

No full level was computed. The checks provide no numerical improvement on the best bounds and do not prove the continuum inequalities. The [main theorem in Lean](https://github.com/VictorLiwentao/lieb-oxford-constant/blob/main/ProofAtlas/LiebOxford/Sharp.lean#L21) proves the universal inequality and optimality. See the [paper-to-Lean guide](https://github.com/VictorLiwentao/lieb-oxford-constant/blob/main/docs/378.md) for the formalization of the estimates and witnesses.

To rebuild with pdfLaTeX, run the following three times, or use the supplied script.

~~~sh
pdflatex -halt-on-error lieb-oxford.tex
~~~

## Sources and priority

- The constant and normalization come from [Lieb and Oxford (1981)](https://doi.org/10.1002/qua.560190306) and [Lewin, Lieb and Seiringer (2022)](https://arxiv.org/abs/2203.12473).
- The positive-definite localization principle is classical. Compare [Graf and Schenker (1995)](https://doi.org/10.1007/BF02099471) and [Lewin, Lieb and Seiringer, Lemma 4.3](https://arxiv.org/abs/1705.10676). The latter averages fixed-scale tetrahedra. The draft uses a radial mixture and a mass-dependent recursive stopping test.
- [Di Marino, Lewin and Nenna (2025), Theorems 3.9 and 3.15](https://arxiv.org/pdf/2201.06859v4#page=24) supply the grand-canonical support theory. Their sharper Coulomb estimate is unnecessary. The transfer argument in the paper is credited to them.
- [Di Marino and Lelotte (July 2026)](https://arxiv.org/abs/2607.11440) treat compact support at finite particle number. [Rosenzweig (August 2026), §7.2](https://arxiv.org/pdf/2608.17155#page=20) treats attainment and strict increase, and discusses the lack of quantitative control in the extension argument. The estimate here controls the remaining distance to the supremum. It does not give a lower bound on each successive increment.
- [Pálsson (December 8, 2026)](https://arxiv.org/abs/2612.12980) reports strict improvement below the ion-sphere bound. This paper is relevant to numerical sharpness. The draft relies on none of its estimates.

The arXiv and Crossref searches covered Lieb–Oxford variants, the indirect Coulomb energy, optimal constants, grand-canonical transport and localization. I did not locate a previous formula with this uniform absolute error or the adaptive particle reduction in the sources checked. This is a limited priority search. The main points for further comparison are the rate for all particle numbers and the effective upper certificate for the continuum problem.
