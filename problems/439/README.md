# Planar first-passage percolation

Wentao Li and ChatGPT (OpenAI) · December 11, 2026 · Research drafts

Three manuscripts grew out of a check of [ProofAtlas 439](https://www.proofatlas.ai/open-problems/) and the questions in [Auffinger, Damron and Hanson](https://arxiv.org/abs/1511.03262v2). They concern travel on the square grid when each edge has an independent random travel time.

**Priority correction.** The strict convexity statement in ProofAtlas 439 is already a consequence of [Armstrong and Bou-Rabee, Theorem D](https://github.com/nitromannitol/FPP-Geodesics/blob/9e730be7ed4d18f8fbc5b5d78447c65f77e258cd/papers/simplified/Combined/paper.pdf). It is excluded from the count of proposed new results. A separate [specialization to the exact Atlas assumptions](https://github.com/jshunia/autoresearch/tree/main/fpp-absolutely-continuous) is also available.

| Manuscript | Central question | Read first |
|---|---|---|
| [Flat faces and corners](flat-faces.pdf) · [Source](flat-faces.tex) | Can long paths of minimum-cost edges produce any additional flat segment? | Lemma 3.2 and Proposition 3.3 explain the shortcuts. Proposition 2.1 identifies the largest proof dependency. |
| [Certifying strict speedup](interfaces.pdf) · [Source](interfaces.tex) | When is travel along a boundary faster than in either medium alone? | Theorem 1.1 gives equivalent tests and a path interpretation. Section 5 gives two-sided approximation. |
| [Small intervals and shared edges](small-intervals.pdf) · [Source](small-intervals.tex) | How concentrated can a long trip's time be? How much of the route persists in an independent sample? | Section 3 gives the covariance estimate. This four-page argument is the shortest to check. |

## What each manuscript uses

The shape manuscript uses two long arguments from [OpenAI](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf). The large minimum atom is the new range being tested. Its directional response proposition does not need the contraction.

The interface proof uses earlier lower-deviation results and a finite-cell construction from [our radial tests](https://github.com/VictorLiwentao/first-passage-shapes). It is independent of the other two manuscripts.

The small-interval proof derives the first estimate by a local calculation. The stronger estimate assumes geometric exposure. For minimum atoms of mass below one half and an exponential moment this follows from the prior theorem of Armstrong and Bou-Rabee. Neither estimate needs the proposed new classification.

## Reproduce

Run `./build.sh` on a system with pdfLaTeX, Latin Modern, AMS packages, microtype, PGF/TikZ and Python 3.10 or later. Run `python3 checks.py` for the finite checks alone. [Recorded output](checks.log) and [verification notes](verification.md) describe coverage. The checks are finite sanity tests. No new Lean formalization or external adjudication is included.

The papers are working manuscripts. Scores, search limits and unanswered questions are in the verification notes, separate from the mathematical claims.
