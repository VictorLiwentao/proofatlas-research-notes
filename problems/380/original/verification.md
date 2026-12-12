# Inverse thresholds for Witsenhausen’s counterexample

[Paper](witsenhausen.pdf) · [Source](witsenhausen.tex) · [Checks](check.py) · [Output](check.log)

Research draft of December 11, 2026. This is a proposed general construction. The proof and its novelty have not been independently established. There is no Lean formalization.

## Which question is being addressed?

[The December 5 ranking file](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) gives rank 380 to the following target.

> Determine the optimal control strategies and exact minimum expected cost for the two-stage Witsenhausen problem x1 = x0 + u1, x2 = x1 + u2, where x0 ~ N(0, sigma^2), decision maker 1 observes x0 and incurs k u1^2, and decision maker 2 observes z2 = x1 + v with v ~ N(0,1) and incurs x2^2.

[The linked Harvard statement](https://people.seas.harvard.edu/~ho/DEDS/OO/Lecture4/Slide01.html) uses the coefficient k directly and requires k > 0. The [original paper](https://doi.org/10.1137/0306011) dates to 1968. The draft uses λ for the coefficient in the loss. For sources writing k², substitute λ = k². In particular k = 0.2 in the squared convention means λ = 0.04. The observation noise is independent. Under the plus sign for the second action, that action is the negative conditional mean.

## What the draft gives

- **Page 4, Lemma 3.** The optimal inverse threshold on a radius-R action window has at most O(R²) analytic and constant pieces, with a single common analytic formula on the contact pieces. The constant stretches are the skipped actions. The diagram uses a toy quartic to explain the geometry.
- **Pages 5–8, Proposition 4 and Lemma 5.** Each true optimum is approximated by at least one short description. This is the crucial direction for the lower bound on the value. A successful local search alone only gives an upper bound.
- **Page 8, equations (20)–(23).** A sum of rational differences specifies the exact value with a computable tail. For each depth, take the last word of the first surviving path. Its limit determines a particular optimal pair. Every optimum occurs as a path limit.
- **Pages 9–10, Theorem 7.** For rational positive parameters in a fixed compact box the proposed time to achieve cost error 2⁻ᵖ is 2^O(p log(p+1)) times a polynomial in the parameter encoding lengths. The algorithm returns finite descriptions for both policies. Constants depend on the box. There is no assertion of polynomial dependence on 1/λ or σ if these leave the box.

**Interpretation.** The proposed answer is by convergent limits. There is an effective cost bound at each depth. With distinct tied minimizers there is no depth bound in the argument certifying that the chosen prefix will never change again. A limit formula in this sense need not provide an effective procedure for computing one particular exact optimizer with a prescribed policy error. No closed formula for the nonlinear strategy, uniqueness throughout the nonlinear regime, or practical computation of the global minimum is claimed. Whether the representation meets the intended standard of an exact solution to the historical problem remains a substantive question.

## Proof checks to reproduce or challenge

1. For a fixed decoder the action minimizes H(t) − st. The conditional mean has linear growth by the entropy bound. This supplies uniform complex growth bounds on H. Every noncontact interval contains negative curvature, and two such intervals cannot share a component of negative curvature. Jensen’s count is centered at a point where the second derivative has a quantitative lower bound. Counting zeros at the origin without such a bound would be unsafe.
2. A strictly increasing optimal forward law can jump. Its analytic left inverse on attained values and the derivative of the convex minorant on the full action line play different roles. Only the latter is used in the layer integrals. Rounding a partition can erase very short pieces. Continuity at contacts, the common slope tilt, and offsets at successive pieces preserve order despite this rounding.
3. Both controllers use the same Gaussian observation model. The expression m²/p needs a relative denominator bound. On the truncated observation domain the denominator exceeds 2^(-T²). Local expansion uses the log derivative bound, while the removed cost is at most the squared action radius times a Gaussian tail probability.
4. For a fixed prefix, continuation changes the threshold by a summable amount. The earliest finite path may die out far beyond the current depth. A fixed prefix eventually stabilizes because only finitely many such prefixes are possible and the set of those extendible to depth m shrinks. The proof does not assume the finite winners themselves form a path.
5. The faster algorithm uses one parameter block of dimension O(p) and one universally quantified scalar for the interval tests. The same polynomial is reused on every contact piece. Introducing separate coefficients for every piece would spoil this bound. Denominators in the integrated score are strictly positive on feasible inputs. Width, derivative and jump margins allow box bisection followed by rational rounding.

## Comparison sources

- [Wu and Verdú (2011)](https://doi.org/10.1109/CDC.2011.6160829) give the transport formulation and analytic left inverse. The publisher abstract was checked via bibliographic indexing. Full-text access was unavailable.
- [Gnecco and Sanguineti (2012)](https://doi.org/10.1007/s11590-011-0339-6) already discuss errors for suboptimal strategies. The publisher abstract was checked.
- [Saldi, Yüksel and Linder](https://arxiv.org/abs/1511.04657) already establish approximation by finite models. [Zhu, v2](https://arxiv.org/abs/2609.18992v2) studies quantizers whose optimal costs converge and whose weak limit points solve the original problem. Existence and qualitative approximation are not the proposed novelty.
- [Lu and Li, v2 of December 10, 2026](https://arxiv.org/abs/2610.25853v2) report the exact parameter region of linear optimality. Their classification does not supply the optimal nonlinear controllers in the complementary region. The draft does not use that classification.
- [Basu, Theorem 2.27](https://arxiv.org/pdf/1409.1534#page=16) gives the dependence of real quantifier elimination on successive block sizes and integer bit lengths.

The search included arXiv titles and abstracts and Crossref bibliographic queries. The quadratic bound on threshold pieces, the precision dependence of the cost algorithm, and the policy selection rule are the particular points to compare against further prior work. The ranking alone cannot establish priority.

## Reproduce the example checks

Run from this directory with Python 3.12 and mpmath 1.3.0. Use a TeX installation including Latin Modern, microtype and TikZ to rebuild the PDF.

~~~sh
python check.py
pdflatex -halt-on-error witsenhausen.tex
pdflatex -halt-on-error witsenhausen.tex
~~~

The script runs 19 comparisons for three types of policies with independent moment, posterior, or cost calculations. A twentieth comparison uses exact rational integration of a reduced Taylor and geometric approximation on a small interval, then compares the result to direct high-precision quadrature. The last test exhibits a lexicographically earlier branch that dies after 24 levels. See [check.log](check.log).

These tests check identities and illustrate the prefix issue. They do not implement the full enumeration or the real quantifier elimination algorithm. No global optimum was obtained numerically. Even with B = 2 at the first level the conservative degree cap is 354,418,688, which illustrates the gap between a bit-complexity theorem and a practical solver.
