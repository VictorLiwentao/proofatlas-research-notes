# Verification notes for the radial criterion

Wentao Li and ChatGPT (OpenAI) · December 11, 2026

[Paper](fpp-shapes.pdf) · [TeX](fpp-shapes.tex) · [Coefficient generator](radial.py) · [Checks](check.py) · [Run log](check.log)

## What the draft attempts

[ProofAtlas, December 5 edition, rank 326](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) lists *Realizable Limit Shapes in Two-Dimensional First-Passage Percolation* as open. Its exact target reads

> In nearest-neighbour first-passage percolation on Z^2, let edge weights be i.i.d. with Borel probability law nu on [0,infinity), nu({0}) < p_c(2), and E[min(t_1,t_2,t_3,t_4)^2] < infinity for four independent weights of law nu. Characterize exactly the compact convex sets B_nu that occur as deterministic limit shapes as nu varies over this class.

The mathematical source is [Auffinger, Damron and Hanson, question (2.12), p. 21](https://arxiv.org/pdf/1511.03262v2#page=21). Their survey discusses general dimension. The draft takes the planar target above. Question 5 on the same page asks specifically about the cube. This draft leaves the square question undecided.

The proposed answer is an exact characterization by countably many finite geometric tests. Each test uses the proposed body's radial measurements and a universal, effectively generated table of rational coefficients. The tables use finite product probabilities and finite graph distances. Their generation never invokes an infinite-volume time constant, an oracle for realizability, or a classification of any other proposed shape.

Theorem 1.1 asserts both implications for the entire class above. A reader looking for a short list of geometric features such as strict convexity or a decision procedure for explicit polygons will find neither here. Whether an infinite criterion meets the intended geometric ambition of the open problem is a separate issue from the correctness of the equivalence.

## Proof audit

| Check | Where to inspect | Reason it matters |
| --- | --- | --- |
| Moment assumption | pp. 2–3, (2.3)–(2.4) | The mean of a single edge time can be infinite. Four edge-disjoint detours give a uniform second moment for a short trip. The fourth power tail bound gives tightness of the laws. |
| Finite coverage | p. 3, Lemma 2.1 and (2.7) | Rounding down and rounding the CDF up preserve stochastic order. The upper error pays for the exceptional edges using the moment of the original trip. The same row works in every direction. |
| Long paths with returns | pp. 4–5, Lemma 3.1 and Figure 1 | Last visits select disjoint pieces of the original walk. Omitted excursions cost at least zero and contribute bounded displacement at the joins. Independence is used only for distinct cells within one color. The counting bound is simultaneous over all relevant paths. |
| Availability of lower certificates | p. 5, Lemma 3.2 | Hold the aspect ratio fixed before increasing the cell size. The origin shape theorem controls every start and finish in the required region. A closed bad event and strict probability comparison permit atoms. |
| Varying laws | p. 6, Theorem 4.1 | Each subsequence has a convergent further subsequence. A fixed box supplies the upper bound in the limit. A fixed interior support certificate supplies the lower bound. At critical and supercritical zero mass, the zero lower vector suffices. |
| Quantitative consequences | pp. 6–7, (4.3)–(4.5) | The gap is computed from finite data. It controls approximation of the normalized polar family, a common window for expected passage times, and sensitivity to perturbing the law. Only the first of these uses polar duality. |
| Two entries per form | pp. 7–8, (5.1)–(5.2) | The dual linear program has two constraints beyond nonnegativity. A vertex cannot have more than two positive coordinates. All rows and all directions still have to be considered in the specified min–max order. |
| Realization and attainment | p. 8, (5.3)–(5.4) | Bounded test values bound the scales. The error tends to zero on a dense sequence of grids. A common weak limit realizes the whole gauge. Strict positivity of the target excludes degenerate critical limits, and lower semicontinuity suffices for attainment. |

The infinite-occurrence choice in Section 5.1 specifies one realizing law. It has no claimed computable stopping rule. For a fixed rational moment budget and a rational polygon, (4.3) gives a terminating approximation of the distance from the polar to the budgeted family with the zero body adjoined. Deciding equality to zero is a stronger demand.

## Reproduction

Use Python 3.10 or newer with assertions enabled. All arithmetic in the checks is exact. The PDF build uses pdfLaTeX with AMS, Latin Modern, geometry, mathtools, TikZ, microtype and hyperref. From the extracted directory run

```sh
sha256sum -c SHA256SUMS
python3 -B check.py
python3 -B radial.py
sh build.sh
```

Only the first level was fully enumerated. It checks the initialization and the two example gauges on page 10. Generating later levels directly is extraordinarily expensive. A truncated list of rows cannot establish failure of the test.

The remaining checks exercise components separately. They compare primal and dual costs in 2,700 rational interval systems, enumerate every eight-step walk from the origin, enumerate assignments on a twelve-edge graph, check the nonconstant law of Section 6.3, check one-sided rounding on 160 inputs and verify the constants in the two-point example. These checks do not establish the limiting statements. The general argument is in the paper. There is no Lean formalization or independent referee report for this draft.

## Literature and scope

* [Auffinger, Damron and Hanson](https://arxiv.org/pdf/1511.03262v2) give the subadditive limit, the phase criterion and the shape theorem in Theorems 2.1, 2.5, 2.6 and 2.16 and (2.4). See their Remark 2.23 and [Häggström and Meester](https://doi.org/10.1214/aop/1176987792) for stationary ergodic environments.
* [Cox and Kesten](https://doi.org/10.2307/3213056) and [Garet, Marchand, Procaccia and Théret, Theorem 1.2](https://arxiv.org/pdf/1512.00742v2#page=3) already give qualitative continuity results. Compactness of the normalized image follows from known continuity and tightness. The point to check for novelty here is the finite lower certificate and its use in an effective uniform approximation of that image.
* [Bates, Theorem 2.1](https://arxiv.org/abs/2006.12580v3) gives a variational description of the forward time constant for a given direction. [Alm and Parviainen](https://doi.org/10.1017/S0963548302005266) study bounds on the time constant. [Hassler](https://arxiv.org/abs/2411.13030v2) studies a model where vertical times are deterministic and horizontal times may be random.
* The literature search on limit shapes, continuity, time constants and computability did not identify an earlier identical effective radial criterion. This is a limited search. No claim of priority, community acceptance or change of status by ProofAtlas is made.
