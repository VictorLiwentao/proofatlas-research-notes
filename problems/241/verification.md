# Verification notes for the moment series

Wentao Li and ChatGPT (OpenAI) · December 12, 2026

[Paper](grothendieck.pdf) · [Coefficient rules](formula.py) · [Exact tests](verify.py) · [Test output](checks.log)

## Target and interpretation

The [December 5 list](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) gives this target for `problem.exact-real-grothendieck-constant`, ranked 241.

> Determine the smallest real constant K_G such that, for every finite real m-by-n matrix (a_ij) and all unit vectors u_1,...,u_m,v_1,...,v_n in a real Hilbert space, abs(sum_ij a_ij <u_i,v_j>) <= K_G max_{epsilon_i,delta_j in {-1,1}} abs(sum_ij a_ij epsilon_i delta_j). The constant is uniform over both matrix sizes and Hilbert-space dimension.

The [primary source cited by the list](https://arxiv.org/pdf/1103.6161#page=2) identifies this as Problem 3 of Grothendieck’s Résumé. Absolute values follow by changing signs on one side. The reduction to the span of all the vectors preserves every inner product. Neither the statement nor the source specifies an accepted form of evaluation.

The answer proposed in Theorem 4.1 is an absolutely convergent rational series. The terms involve signed permutations, polynomials, a monomial contraction and an integer root. There is no maximization over candidate matrices, no feasibility test for membership in a convex body and no unknown optimal law in the coefficients. The tail estimate is uniform over all input sizes. This interpretation does **not** imply that an exact series settles the classical question to the satisfaction of specialists. In particular, computability already implies that some rational series exists. The substantive issue is the structure of this formula and the matching sequence it exhibits.

## Proof audit

| Risk | Check in the manuscript |
|---|---|
| An orbit estimate might control only square matrices indexed by the group. | At the start of Section 2 a sign representation pulls back along arbitrary row and column maps, including repetitions. Lemma 2.1 applies it to an arbitrary rectangular matrix. |
| Nonlinear Gaussian terms might have either sign in the objective. | The Hermite weights are nonnegative. Each tensor-power objective has absolute value at most the same vector optimum. This gives the factor 2β−1. Simply dropping higher orders would be invalid. |
| The rational profile might use correlated coordinates instead of independent samples. | The profile integrates the binomial order-statistic law. Each of the n samples uses its own independent sphere point and its own Gaussian length. Only after this coupling are both lists sorted. |
| The transfer could use finiteness of the very constant being calculated. | Applying the transfer to one sign gives K_G ≤ 1/(4/π−1) < 4 directly for every finite matrix. |
| The matrix of a sign pair might not be invariant. | Simultaneously averaging both indices over left translations produces b indexed by the right difference. The target is fixed and any b lifts to a convex combination of actual sign matrices. |
| Zero or divergent integrals might invalidate the construction. | The covariance of b is identity divided by d. Equation (3.2) bounds P above and below on each sphere. The affine hyperplane misses zero, and r > d controls the tails and boundary terms. |
| The upper and lower witnesses could have mismatched normalizations. | The lower density is proportional to 1/P². The sign representation comes from differentiating 1/P. In the tangential integration by parts the dimension is d−1, giving r−d+1. The group average in the matrix divides by d once. |
| The series might still require evaluating a continuous extremum. | In (4.2), the geometric tail on the unit sphere is ≤ exp(−n). Equation (4.1) contracts every remaining polynomial exactly. The common Jacobian factor cancels from the ratio and the barycenter. |
| A near-optimal ratio alone would leave sharpness uncertain. | For each K below the series value, take a dyadic level where q_n > K. The specified rational matrix and its prescribed unit vectors violate that K. Taking the upper inequality to the limit separately covers every input. |

### Arithmetic checked

The [test script](verify.py) performs the following exact calculations.

* For two coordinates it checks the orbit product table and Gram matrix, enumerates all 65,536 sign pairs and verifies the covariance. The averaged two-by-two sign functional and an explicit probability mixture give the same comparison norm, 43279/30641. This is the orbit value.
* At dimensions 3, 4, 5, 8 and 16 it checks that the rational profile is strictly ordered and that its sum is n times the one-point mean.
* A separate two-element group test uses c = (1,0) and c = (1,3/5), r = 4 and 32 terms in the geometric sum. It checks the barycenter normalization, moment inequalities, contraction and integer root rounding. The group in this test is smaller than the signed permutation group in dimension two.
* For c = (1,0), the affine polynomial is (1+6y²+y⁴)/2. Independently, the integral over the real line of 1/(y⁴+a y²+1) is π/√(2+a) for a > −2. To see this, on the positive half-line average the integrand with its transform under y ↦ 1/y, then put u = y−1/y. Scaling the constant term to b and differentiating in b gives J/I = 9/8. Differentiating in a checks the normal component in (3.3). The finite contractions meet the predicted truncation bounds.

The script does not compute q₁₆. Already at that level there are 1,371,195,958,099,968,000 group elements. No sampled comparison or finite calculation establishes the limiting argument. The manuscript is the proof offered for that argument.

## Comparison with earlier work

* [Raghavendra and Steurer, Theorem 1.3 and Section 3.6 (2009)](https://www.dsteurer.org/paper/grothendieck.pdf) establish computability to arbitrary additive accuracy. A convergent sequence with a known stopping rule, taken by itself, has precedent here.
* [Braverman, Makarychev, Makarychev and Naor (2013)](https://arxiv.org/abs/1103.6161) refute the proposed Krivine value. Their introduction distinguishes the numerical problem from understanding configurations that make the inequality difficult.
* [Naor and Regev (2014)](https://arxiv.org/abs/1205.6415) give asymptotically optimal Krivine schemes. Their O(1/k) dependence on projection dimension is stronger than the O(log n/n) loss here. Our map is restricted to ordering absolute projections and restoring signs, with a fixed rational list of magnitudes.
* [Designolle, Vértesi and Pokutta, Section III.A](https://arxiv.org/abs/2409.03739) use symmetrized correlation polytopes. [Bene and Vértesi, Section III](https://arxiv.org/abs/2609.35399) construct finite examples with symmetric vector sets. The part to compare for priority is the particular universal profile and its reciprocal-moment formula.
* [Heilman, Jones and Malavolta](https://arxiv.org/abs/2610.10477) and [Peng](https://arxiv.org/abs/2610.24417) give sharper numerical information than one can practically extract here. A [December 5 Zenodo record](https://doi.org/10.5281/zenodo.24852152) also reports numerical bounds. Only the record description was accessible for that item, and the numerical claims are not used.

Searches on December 12, 2026 included arXiv and OpenAlex combinations of the constant with order statistics, signed permutations, transitive orbits, moment polynomials and Gaussian rounding. I found no matching derivation among the works inspected. These searches do not certify novelty. No external assessment or formal proof is claimed.
