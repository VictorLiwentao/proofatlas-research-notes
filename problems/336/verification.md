# Verification notes for the square-lattice site threshold

Wentao Li and ChatGPT (OpenAI) · December 13, 2026

[Paper](percolation.pdf) · [Exact terms](coefficients.txt) · [Nested bounds](brackets.txt) · [Test log](checks.log)

## Target

The [December 5, 2026 edition](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) lists `problem.exact-value-of-the-site-percolation-threshold-on-the-square-lattice` at release rank 336. Its `exactTarget` reads

> Determine the exact critical probability p_c for Bernoulli site percolation on the nearest-neighbor square lattice Z^2. The corresponding bond-percolation threshold is p_c = 1/2, whereas the site threshold is known only numerically, p_c approximately 0.592746, and no exact value is known.

The source identified there is [Jacobsen, Section 1(ii), equation (2)](https://arxiv.org/pdf/1507.03027#page=3). His value $0.59274605079210(2)$ is an extrapolation. The definitions in the manuscript concern independent **sites** in the full infinite lattice. Diagonals occur only in the auxiliary matching problem. Existence of an infinite cluster with positive probability is equivalent here to a positive probability at the origin, by countability and translation invariance.

**What counts as an exact value?** Equation (1.3) gives a rational series with an unconditional analytic tail bound. Its coefficients use only counts on finite grids, integer arithmetic and factorials. It contains no unknown percolation probabilities. Theorem 5.1 also supplies finite rational enclosures with a stopping test for any prescribed rational tolerance. For an interval $[a,b]$, returning its midpoint incurs error at most $(b-a)/2$.

There is an important distinction between this identity and the usual ambition of exact solvability in statistical mechanics. A computable approximation can already be turned into a telescoping series. The specific proposed contribution is a single algebraic transformation of the two counting series, absolute convergence even before cancellation, and a sharp product inequality with a unique equality case. Whether this qualifies as the intended evaluation of the constant is an interpretive question. The argument leaves open a closed form, an efficiently computable formula and any classification as algebraic or transcendental.

## Dependencies and proof checks

### 1. What has to be counted

* A cluster is the entire connected component of the origin. The external vertex boundary contains each outside neighbor once, including neighbors in holes. No site beyond this boundary is prescribed. Distinct translates containing the origin are distinct outcomes.
* A vacant black root contributes $y$ to $A$. An absent white root contributes $x$ to $B$. The second table reverses the exponents because a white site's density is $1-p$. Omitting the empty outcome or using the same variable order in both tables breaks the phase identity.
* Products in the formal series count ordered lists of separate outcomes. Sites from two different factors may have the same coordinates. Imposing disjointness would change the polynomial. Interpreting such a product does not require independence between black and white in the original configuration.

### 2. The delicate conditioning in Lemma 2.1

First explore the root cluster $D$ inside a fixed finite set $S$. Conditioning on a nonempty $D$ forces only its sites and its neighbors inside $S$. In an infinite simple path, the vertex after its **last** departure from $D$ lies outside $S$ and the remaining path avoids $D$. Removing $D$ and forcing its internal neighbors vacant can only decrease the probability of continuation. Each candidate for departure therefore contributes at most the unconditional probability $\theta(p)$, including the occupation of the candidate itself.

The second exploration runs from the exterior of a finite box. Its untested vertices have the original product law given the revealed history. Failure is determined by that history. If the root is untested, every outside neighbor of the untested set is a revealed vacant site adjoining the exterior component. Opening any such site next to the internal root cluster creates the connection. The factor $1-p$ in the differentiation formula counts **vacant** pivotals.

The strict inequality is needed for uniqueness in Theorem 2.2. Conditional on an occupied root, the set of neighbors outside the *fixed* $S$ reached from the internal component increases with density. Thus $h_p(S)/p$ is nondecreasing even though a cluster's own boundary size need not be. For boxes containing the two-step neighborhood of the origin, all neighbors being vacant guarantees the root remains untested. This gives surplus at least $(p/p_0-1)(1-p)^d$ in the differential inequality, uniformly as the boxes grow.

### 3. Matching, the singularity and absolute convergence

[Russo (1981)](https://doi.org/10.1007/BF00535742) proves the two critical probabilities sum to one in Theorem 1. Proposition 1 supplies continuity for the equality case of Theorem 2.2. The sign integral itself ignores the value at the single transition point.

For $p$ outside that point, put $w=1-FG$. The bound from Lemma 2.1 gives $w\ge t$ where $t$ is the distance to the transition divided by the length of the current side of the interval. The absolute slopes of the two inverse branches sum to one. Consequently $t$ has uniform distribution under integration over $p$. The absolute contribution before cancellation, including the outside factor $1/2$, is $w^{-1/2}-1/2$. Its integral is at most $3/2$. This is the justification for changing the summation order and collecting by the total number of tested sites.

The product inequality uses **two independent density arguments**. For a single lattice the sum with the boundary exponent lowered by one is $(1-\theta(u))/(1-u)-1$. Strictness above criticality and continuity at criticality force its unique maximum at its threshold. The two maximum values are reciprocal. For the finite grid bounds no maximizer of an unknown infinite series needs to be found.

### 4. Rates and finite certificates

* Russo's Lemma 1, equations (2.3) and (2.3a) on p. 231, applies to both choices of the black graph. The aspect ratio is three. Four strip crossings give a barrier. Transverse intersections of two diagonals of the same color connect by an additional edge. Transverse paths of opposite colors cannot cross since one path takes only grid edges.
* At the successive scales $5^j$ the four-strip events for different annuli involve disjoint sites. Within an annulus positive association suffices. In the high-crossing regime, each of two disjoint strips uses seven long rectangles and six square overlaps. The error is squared only after separating these strips. No independence is required between the infinitely many connecting barriers.
* Damping both variables by $z$ multiplies each ordered list by $z^n$ where $n$ is its total degree. The identity $M(F,G)=w^{-1/2}-1/2$ holds on the probability line. For damped tables one must use the unsimplified two-variable expression in (3.2). The difference then controls the omitted **absolute** mass because all coefficients of the majorant are nonnegative.
* Theorem 5.1 has a separate convergence argument using dyadic densities below each threshold. Theorem 5.2 uses the overlap integral and the bound on $w$. Neither convergence argument needs the rectangle estimates. In (5.2) the individual series are cut off first. All degrees of their finite products must be retained.

## Arithmetic checks

The [recorded run](checks.log) uses integer and rational arithmetic. The following comparisons can be repeated with `python3 check.py`.

| Check | Extent |
|---|---|
| Site exploration against independent growth of occupied sets | All table entries through degree 20, totaling 10,205 four-neighbor and 362 eight-neighbor outcomes including empty roots |
| Formal square roots against signed binomial lists | Every coefficient in both orientations through degree 20 |
| Beta integral by factorials against reciprocal binomial weights | Every degree through 20 |
| Swap the two tables | Complementary partial sums through 20 and complementary rectangular sums for $L=8,K=4$ |
| Direct rational grid evaluation against scaled integer maxima | $L=1,5,9,16,20$ |
| Asymmetric binary-tree example | 99 rational densities with known threshold $1-1/\sqrt{2}$ |
| Four-neighbor horizontal crossing versus complementary eight-neighbor vertical crossing | Every coloring of the $3\times3$, $4\times3$ and $3\times4$ rectangles, 8,704 in total |

[series.py](series.py) and [brackets.py](brackets.py) generate the additional tables through degree 26. The degree is volume plus external boundary size. The corrections can have either sign, so the endpoints in [brackets.txt](brackets.txt) come from Theorem 5.1, never from assuming adjacent partial sums bracket $p_c$. The finite checks do not establish the infinite-volume arguments. No Lean proof is included.

## Literature and priority

The source review covered the following work. It cannot establish that no equivalent identity has appeared elsewhere.

* [Sykes and Essam (1964)](https://doi.org/10.1063/1.1704215) introduced the matching framework. [Russo (1981)](https://link.springer.com/content/pdf/10.1007/BF00535742.pdf) is the source used for the square lattice. [Duminil-Copin and Tassion](https://arxiv.org/abs/1502.03050) give the finite-set differential approach to sharpness. Section 2 derives the site inequality used here with the root included.
* [Guttmann and Gaunt (1978)](https://doi.org/10.1088/0305-4470/11/5/024) study lattice animals. [Neher, Mecke and Wagner](https://arxiv.org/abs/0708.3250) estimate thresholds from topology and cluster scaling. These techniques and the basic finite-cluster expansion predate this manuscript.
* [Jacobsen](https://arxiv.org/abs/1507.03027) studies eigenvalue identities and finite-size extrapolation. [Mertens](https://arxiv.org/abs/2109.12102) and [Akhunzhanov, Eserkepov and Tarasevich](https://arxiv.org/abs/2204.01517) give exact finite percolation polynomials. The latter two titles refer to crossing or wrapping probabilities on finite geometries.
* Recent preprints by [Niedbala Giraudin](https://hexagonmath.org/2611.00065v1), [Seung](https://hexagonmath.org/2612.00400v2) and [Xu](https://hexagonmath.org/2611.01212v3) give numerical enclosures. Xu's December 12 revision reports $0.59001\le p_c\le0.5949$. These results are external context. Their computational certificates were not replayed here, and the paper uses none of their numerical bounds.

The sources checked above did not yield the specific square-root coefficient formula. This is a limited search. The draft does not assert that the formula is the first exact representation or that the problem list has changed its status.
