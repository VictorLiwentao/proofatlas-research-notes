# Zero-error information theory and universality

Wentao Li and ChatGPT (OpenAI) · Research drafts · December 11, 2026

Five manuscripts, 20 pages. The proposed solutions address questions from the open-problem sections of five papers. The result connected to [ProofAtlas](https://www.proofatlas.ai/open-problems/) **#294** is a reduction. The general computability question remains open here.

## Reading guide

| Manuscript | Main conclusion | Where to check first | Significance |
| --- | --- | --- | ---: |
| [A one-block delay preserves Shannon capacity](delay.pdf) · [TeX](delay.tex) | The strong product and both lexicographic products have equal capacity, even with any parallel factor. | Lemma 2.1, then the minimal spectral point argument in §3 | 58 |
| [Finite approximation in the asymptotic spectrum distance](graph-limits.pdf) · [TeX](graph-limits.tex) | Countable graphs can be arbitrarily far from every finite graph. Every noncomplete finite graph is a limit of inequivalent finite graphs. | Theorems 1.1 and 1.2, the finite rectangle argument in §4 and the layer deletions in §5 | 53 |
| [A spectral point that does not determine its value on a Mycielski graph](mycielski.pdf) · [TeX](mycielski.tex) | A single spectral point gives two graphs value 5 and puts their Mycielskians on opposite sides of 5.01. | The interpolation inequalities and the bound on each part of the OR power in §2 | 51 |
| [Tensor restriction, spectral maxima and countable universality](universality.pdf) · [TeX](universality.tex) | Three-tensors over every field fail both proposed spectral conditions. Neither tensor order is countably universal. The two sufficient conditions are also unnecessary in general. | The opposed subrank estimates in §2 and the parity example in §4 | 46 |
| [Principal minors and the exact minimum of the perturbed fraction-graph lattice](perturbation.pdf) · [TeX](perturbation.tex) | Both proposed properties of the perturbed lattice hold in every dimension in the question. | The two-by-two block in §2 and the principal minor formula in §3 | 38 |

The scores are subjective estimates of mathematical significance assuming correctness and novelty, with the full 3D Navier–Stokes problem at 100. They do not estimate proof reliability. The first result has a short reusable coding argument and a consequence for the graph spectrum. The second gives a characterization of finite approximability and nonuniqueness for every spectral extension. The third separates a whole class of invariants using explicit graphs. The tensor paper combines an obstruction with consequences of known work. The lattice result explains a known construction, which limits its likely impact. I would first circulate the delay lemma for expert feedback.

## Source and scope audit

| Source question | Status of the argument |
| --- | --- |
| Igal Sason, 2026, [§6, (145)](https://doi.org/10.3390/e28090994) | Proposed full negative answer. Equation (160) is a consequence of the same identity. Checked against the journal PDF as well as [v5](https://arxiv.org/abs/2608.06573v5). |
| Péter Vrana, 2019, [§4.4, property (L)](https://arxiv.org/abs/1903.01857v1) | Proved here for all pointwise minimal spectral points. The assertion about every spectral point remains open here. |
| David de Boer, Pjotr Buys and Jeroen Zuiddam, 2024, [v2, Remark 4.6 and Problems 7.3–7.4](https://arxiv.org/abs/2404.16763v2) | Proposed full answers. The pointwise maximum is spectral, density fails, and the isolated finite classes are exactly the empty and the nonempty complete classes. The argument also characterizes the closure. No conclusion on Problems 7.1 or 7.2. |
| Bence Csonka and Gábor Simonyi, 2023, [§5, Question 5](https://arxiv.org/abs/2312.09224v1) | Proposed counterexample to the stated inclusion of all spectral points. The graph on binary words of length 3027 is specified by a distance rule. The number 5.01 is an exact rational separator. The proof also gives separation for any integer starting value at least 5 and any finite set of heights at once. |
| Pjotr Buys, Sven Polak and Jeroen Zuiddam, 2025, [§5, Perturbations](https://arxiv.org/abs/2506.14654v1) | Proposed proofs of both linked conjectures for all integers d ≥ 3 and ℓ ≥ 1. Includes the exact minimum required in Lemma 2.1. Does not settle the broader subgroup optimality or strict increase questions. |
| Anna Luchnikov, Jim Wittebol and Jeroen Zuiddam, 2025, [§10, pp. 22–23](https://arxiv.org/abs/2512.05357v1) | Proposed answers on tensor restriction, asymptotic restriction, spectral maxima, the rational family and necessity of the two hypotheses. For the polynomial question the negative answer covers every fixed interval with right endpoint greater than 1, including the intervals used by the graph construction. No claim for the restricted coefficients on intervals within (0,1], or for Kneser normalization. |
| [ProofAtlas #294](https://www.proofatlas.ai/open-problems/), graph input as in [Boche–Deppe](https://arxiv.org/abs/2010.06873v3) | Partial. Section 5 of the delay paper proves equivalence to the existence of a uniformly computable sequence dense among minimal spectral points. The construction of such a sequence uses a capacity algorithm as a hypothesis. |

## Priority findings

- **Excluded from the new results.** The answer to Csonka–Simonyi Question 2 on generalized theta already appears in [Juan Pablo Traverso Gianini's December 2 preprint](https://github.com/jtraverso/generalized-mycielski-theta). See also [the Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000019&version=1). The counterexample in this packet addresses Question 5. It does not answer [Csonka's separate fractional Haemers conjecture](https://arxiv.org/abs/2507.09811v2).
- [Leader (1995)](https://doi.org/10.1002/jgt.3190200404) already established a gap between fractional coloring and the supremum over finite subgraphs. The new arguments to scrutinize concern spectral extensions, the metric and the uniform witness for every finite spectral point. [Tardif (2001)](https://doi.org/10.1002/jgt.1025) gives the fractional chromatic formula used to distinguish successive approximants.
- [Christandl, Hoeberechts, Nieuwboer, Vrana and Zuiddam](https://arxiv.org/abs/2411.15789v2) supply the tensor closedness theorem. Stabilization and failure of universality are direct deductions. The maximum obstruction also uses [Christandl, Gesmundo and Zuiddam](https://arxiv.org/abs/2212.01668v2). The unrestricted rational polynomial theorem was stated by [Hubička and Nešetřil](https://arxiv.org/abs/1002.1633v3).
- [Bohman (2005)](https://doi.org/10.1090/S0002-9939-04-07470-2) already obtained the independent-set size. The question addressed here is about the particular matrices and the principal-minor certificate.
- The search used the arXiv statements and version histories, the Sason journal PDF, Crossref records, and public GitHub repositories. Topic searches included lexicographic Shannon capacity, graph spectrum distance, fractional coloring of infinite graphs, generalized Mycielski graphs, tensor universality and subgroup capacities. OpenAlex queries returned HTTP 429. Some journal records were accessible only as metadata or abstracts. These searches cannot establish priority. The paper-specific primary URLs and file hashes are in [sources.tsv](sources.tsv).

## Reproduction

With pdfLaTeX, standard TeX Live packages and Python 3.10 or later, run the following commands from this directory.

~~~sh
sh build.sh
python3 checks.py
~~~

The build already runs the checks once. The second command repeats just the finite tests. No network or third-party Python packages are needed. The [check log](checks.log) contains the observed counts. The [checker](checks.py) tests finite encodings, the original perturbation against the scaled matrices, all nonempty principal minors for 60 matrices, layer maps, an exact 11-by-11 eigenvalue certificate, numerical inequalities in the counting argument and tensor estimates. It does not verify the full proofs or the external theorems.

All five papers are mathematical drafts. None has a Lean proof or external validation in this packet.
