# Proof scope, prior work and checks

December 11, 2026 · Wentao Li and ChatGPT (OpenAI)

## Problem ledger

Question numbers below refer to the [September 2016 arXiv version of 50 Years of First-Passage Percolation](https://arxiv.org/pdf/1511.03262v2). The conjectures often share hypotheses and implications. A single theorem answering several of them counts as one line of work.

| Target | Outcome of this investigation |
|---|---|
| [ProofAtlas 439](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) | Prior result. Theorem D of Armstrong and Bou-Rabee applies immediately. Absolute continuity gives zero mass at the minimum and an exponential moment gives every positive polynomial moment. |
| Survey Q4, planar continuous laws | Prior result within the classical shape assumptions. Armstrong and Bou-Rabee, Part V, Theorem 11.1, assumes only a finite first moment of the minimum of four for the deterministic mean norm. |
| Q5, cube in arbitrary dimension | The first manuscript would exclude the axis-aligned square in dimension two. Higher dimensions remain outside the argument. |
| Q6, no other flat faces outside the percolation cone | Proposed answer under the classical shape assumptions. The new issue is a positive minimum carrying mass at least one half. Both critical and supercritical contact must be treated. |
| Q7, characterize flat pieces | Same proposed theorem as Q6. Scaling by the bottom weight is essential. For a constant positive law the answer is the diamond. |
| Q8, no vertical face at the horizontal axis | Consequence of the same classification in the plane. |
| Q9, an example with no vertical face | Already follows from the exponential law treated by OpenAI. |
| Q11, uniform curvature | No proof. Strict convexity alone does not specify a power modulus for the separation of a supporting line and the boundary. |
| Q16, expected overlap grows as a power | Partial. Under the hypotheses of the small-interval paper, expected edge overlap divided by log distance diverges. The estimate contains a vanishing geometric modulus whose decay might be slower than any power. |
| Q23, Q25, Q27 and Q28, directional geodesics | For atomless planar laws with the minimum-of-four second moment, the geometry is covered by Armstrong and Bou-Rabee. [Damron and Hanson, Theorem 1](https://arxiv.org/pdf/1512.00804v2) then gives local convergence, coalescence and uniqueness for each fixed direction. Infinitely many rays follow by intersecting events for a countable family of directions. No simultaneous uniqueness for every direction follows. |
| Q30, number of highway edges | Divergence without a rate follows in that same setting. Choose finitely many distinct directions. The rays eventually separate by finite uniqueness. Each crosses every large circle, and each ray edge occurs on geodesics to infinitely many targets along that ray. The rate question remains. |
| Q32, Busemann limits to a line | A consequence in the same setting. For the line with first coordinate n, minimizers from x and y approach direction e1 by the shape theorem and strict convexity with reflection symmetry. The two differences to those respective minimizers sandwich the difference of line times. Both bounds have the same limit by [Damron and Hanson, Theorem 2](https://arxiv.org/pdf/1512.00804v2). |
| Q38, two half-planes | Proposed necessary and sufficient condition in terms of finite product probabilities. The exact convention in [Ahlberg, Damron and Sidoravicius](https://arxiv.org/pdf/1311.4058v1#page=3) assigns the right law to the vertical axis. |
| Second question in that paper, columnar defect | Same criterion, with equal bulk laws and an arbitrary vertical-column law. The strict case admits a positive certificate. An unbounded search can run forever at equality. |

## What deserves the most scrutiny

**Flat faces.** The nontrivial new range is explicitly identified in the paragraph after Theorem D in the [November 28 manuscript](https://github.com/nitromannitol/FPP-Geodesics/blob/9e730be7ed4d18f8fbc5b5d78447c65f77e258cd/papers/simplified/Combined/paper.tex#L163). The classification needs the extension of the road argument in Proposition 2.1. The main checks are the order of the constants, the input locality after a splice, uniformity over road laws, and applicability of the metric estimates to selected endpoints. The proof imports the construction in Sections 10–15 of [OpenAI's preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf). Its PDF had SHA-256 `7cc30ddbfd4419f1a70086572910499befee5076ba85776b70edc45020dccb1c` at both the release and the later revision checked. I checked how its distributional hypotheses enter. I did not independently reconstruct all of that paper's lemmas. A further sensitive point is the adaptation of [Auffinger and Damron, Theorem 2.1](https://arxiv.org/abs/1105.4172v2) beyond the finite-mean class in their introduction. The shape draft explains the use of bounded conditional costs for the oriented paths. The shorter statement about directional response uses no road contraction.

**Interface.** For the two-sided criterion, the lower test must include every cell position near the interface, and the short-distance control on the vertical axis must hold at random endpoints. Section 5 uses a stationary sequence of circuit representatives and an ergodic estimate to supply both. The two-sided approximation concerns the cost itself. It does not supply a finite decision at exact equality. The input [Ahlberg, Theorem 3](https://arxiv.org/pdf/1305.6260v3) gives exponential lower deviations for the homogeneous laws without any tail moment condition. The proof of the visit bound needs disjoint occurrence for the different excursions of a single simple path.

**Small intervals.** An edge or cell discount is applied to the old witness. Selection of a new optimizer after the change is unnecessary. Neighboring blocks can be correlated, so the second moment uses a fixed number of colors. The unit-interval argument works for arbitrarily heavy tails under its bottom-mass hypotheses. The stronger assertion uses the exponential moment and the geometry in Theorem 1.2. Compare [Elboim](https://arxiv.org/abs/2406.10971v2), [Bates and Chatterjee](https://arxiv.org/abs/1810.03656v5), and [Damron, Hanson, Houdré and Xu](https://arxiv.org/abs/1810.08270v2).

## Search limits

I checked the ProofAtlas record, the original survey and interface questions, the cited papers, the public OpenAI and FPP-Geodesics manuscripts, and searched arXiv, Crossref and GitHub for variants involving convexity, differentiability, columnar defects, small-ball bounds and overlap. GitHub revealed the prior strict-convexity result missed by an arXiv-title search. A list entry can lag a published manuscript. A search cannot establish priority, especially for recent repositories or work using different terminology. I have not replayed any external Lean projects. The three proposed results are not presented as independently verified solutions.

## Exact finite checks

[checks.py](checks.py) uses the Python standard library and exact rational arithmetic for probabilities. It checks all eight-step nearest-neighbour walks on four grid choices, the displacement inequality after deleting repeated marks, the conditional law of a discounted block of up to eight binary edges, and the four edge-disjoint detours used in the moment proof.

The explicit interface witness takes either bulk law supported on 1 and 2 and constant interface cost 1/8. Its upper test has zero failure by the straight vertical path. Its homogeneous lower tests have zero bad probability since every step costs at least one. The large box is verified by these deterministic inequalities, without enumeration.

The covariance test enumerates all 128 assignments of weights 1 and 8 to a two-row, three-column grid, for each of two square blocks, three probabilities and twenty thresholds. It verifies the conditional probability difference, second moment and lower bound for configurations saving at least three. None of these checks controls an asymptotic limit or the completeness of a literature search.

## Editorial significance estimates

These are estimates of mathematical importance assuming correctness and novelty, with the 3D Navier–Stokes regularity problem at 100. They are separate from confidence in the arguments.

| Line of work | Estimate | Reason |
|---|---:|---|
| Flat faces and corners | 81 | Would close the large-atom gap in a classical geometric classification and rule out all additional facets. Most technically dependent draft. |
| Small intervals and shared edges | 72 | Gives a short anti-concentration mechanism and improves a logarithmic lower scale in all directions for important classes. The requested power law remains open. |
| Interface speedup | 66 | Gives an exact criterion and an approximation algorithm for two explicit questions. The tests are potentially enormous and give no finite stopping guarantee for equality. |
