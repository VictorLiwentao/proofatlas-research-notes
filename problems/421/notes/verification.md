# ProofAtlas 421 · Reading and verification notes

Research draft of December 11, 2026. See [the paper](masks.pdf) and [the LaTeX source](masks.tex).

## What is claimed

The [ProofAtlas release 36 status file](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) lists this question at rank 421, with the following exact target.

> For every Coxeter system and u less than or equal to v, construct an explicit finite combinatorial set M(u,v) and statistic s with P_{u,v}(q)=sum over a in M(u,v) of q raised to s(a), without a recursive definition of M.

See [Brenti, Problem 1.10, manuscript pp. 5–6](https://www.samuelfhopkins.com/OPAC/files/proceedings/brenti.pdf#page=5), [published in 2024](https://doi.org/10.1090/pspum/110/02019). The primary source calls for an explicit combinatorial construction and discusses why Deodhar's recursive rule is generally excluded.

Theorem 1 proposes an answer at full Coxeter generality. Section 2 defines a subset of binary masks by two finite matching tests. Section 7 gives an equivalent definition using bounded multisets and partitions. Neither definition queries a Kazhdan–Lusztig polynomial, a smaller instance of the selection rule, a decomposition of a bimodule, or a projector. The statistic is the number of positions where taking the next letter would shorten the partial product. The rule counts these positions even when the bit is zero.

**Main reservation.** The matching comparison encodes a determinantal test. The partitions in the second formulation also encode linear relations. The output counts masks with weight one, but membership can involve substantial cancellation. Readers may require a more local or intrinsically positive notion of a combinatorial interpretation. The claim is precise enough to separate the identity from that judgment. There is no claim of an efficient counting algorithm, an elementary proof of positivity, or a solution to Libedinsky–Williamson's specific canonical light leaves problem. The proof has not been formalized in Lean or assessed by outside referees.

## Proof audit

1. The phase filter is essential for composite Coxeter labels. Equality of counts only at opposite phases would be insufficient. Lemma 2 keeps exactly the primitive Fourier frequencies, then uses conjugacy of the primitive roots.
2. The first graph enumerates commutator coefficients with the empty input removed from the slots. Its *rows* still include the empty start. Omitting those rows would impose fewer equations. Cofactors give a basis of the kernel, so the free colors represent a generic map. Neither its rank nor the dimension of the desired summand is supplied as input.
3. In infinite type the simple roots need not be a full basis for a reflection-faithful realization. The proof retains the extra variables throughout the bimodule construction. Specializing the entries of a complementary projection at zero in only those extra variables preserves all commutators and its reduction modulo the positive ideal. This gives the nonempty open set required in Proposition 5.
4. The stalk is the restriction **image**, with its original polynomial lattice, before reduction. The exact shift uses Soergel's standard subquotient divided by the product of the inversion roots. See [Soergel, Notation 6.1, Proposition 6.4 and Satz 6.6](https://arxiv.org/pdf/math/0403496), and [Elias–Williamson, Theorem 1.1, Remark 3.2 and Section 3.5](https://arxiv.org/pdf/1212.0791). In particular a degree-one polynomial variable contributes two internal degrees, and the normalized word has shift equal to its length.
5. The unadjusted evaluation matrix need not be triangular. Lemma 4 first subtracts the value at the competing shorter prefix at each down position. The last differing bit gives a triangular matrix with nonzero root products on the diagonal. Matching the full Hilbert series proves these vectors generate over the polynomial ring. Only then can one pass to unadjusted monomials.
6. The main argument is Proposition 5. In a splitting into the top summand and a complement, a generic bottom-killing map has blocks (0,b,c,D) with D invertible. The apparent extra rank is controlled by the composite b D⁻¹ c. It kills the bottom line in an object whose degree-zero endomorphisms are scalars. It is therefore zero, so the whole image is a graph over the complement. This is a split image, which makes passage to every reduced stalk legitimate.
7. Evaluation at simple roots equal to one alone does not implement reduction at the origin. Quotienting by the span of the lower columns is essential. The homogeneous coefficients in the current degree are constants, which is why the quotient works. An open set of choices of the colors preserves all the selected minors at once.
8. The packet criterion uses a single common table per candidate column list and a different separating assignment for each column. The field norm supplies a positive integer on the diagonal. The bound is intentionally very large. This is a finite definition, not a practical way to run the checks.

## Reproduce the checks

Run from the directory containing these files. Python 3.12.14 and SymPy 1.14.0 were used. Run Python with assertions enabled.

```sh
python certificate.py
python check.py --long --golden
python check.py --s4
python check.py --multiple
```

| File | Coverage | Result |
| --- | --- | --- |
| [certificate.log](certificate.log) | Type A3, word 12321, endpoint identity | First graph of rank 2,220 on 2,222 columns. Selected masks 00000 and 10001 |
| [check.log](check.log) | 16 words including the empty word, three infinite systems and two words in I₂(5) | 201 word–endpoint pairs, 359 masks, 217 selected |
| [s4.log](s4.log) | Every reduced word in S₄ | 66 words, 959 word–endpoint pairs, 1,871 masks, 987 selected |
| [multiple.log](multiple.log) | Six examples with coefficients greater than one | 210 word–endpoint pairs, 320 masks, 288 selected |

The runs overlap. Counts in separate rows should not be added as counts of distinct problems.

[certificate.py](certificate.py) only needs Python's standard library. The two tables in [certificate.tsv](certificate.tsv) were obtained from the sparse solver. The checker reconstructs moves independently from literal decreasing paths, checks both tables on every nonempty row using circular phase counts, and proves a lower bound on rank by reduction modulo 13. Independence of the two tables gives the opposite bound in characteristic zero. It enumerates the signed colored matchings on the second graph for the identity endpoint. It does not import the solver or calculate the reference polynomial.

[check.py](check.py) performs exact elimination instead of enumerating all perfect matchings. It compares every endpoint and degree against the usual Hecke recurrence, implemented separately in the same script. The two calculations share the Coxeter operations. The optional `-v` prints nontrivial identity blocks for the rational cases. In the first run the three infinite cases, in order, are infinite dihedral, affine A₂ and universal rank three. In the multiple-coefficient run the first four cases alternate between the diagram with edge orders (∞,3,3) and universal rank three. The last two are A₄ and D₄. In each of the first two diagrams, word 121321 gives 1+2q+q² at the identity from six candidate masks. None of the finite checks proves the general result.

To rebuild the PDF, run `pdflatex -halt-on-error masks.tex` twice, repeating once if cross-references change.

## Scope of the priority check

- [Scott and Sprowl](https://arxiv.org/abs/1309.7265) compute an individual basis element by eliminating terms. Their algorithm already avoids precomputing other Kazhdan–Lusztig basis elements. Nonrecursive computation by itself would not be new.
- [Libedinsky and Williamson](https://arxiv.org/abs/2004.00045) construct canonical light leaves and ask for a specific projected subset in Problem 1.2. The basis and projection used here differ. [Agrawal and Sotirov](https://arxiv.org/abs/2107.08522) discuss Deodhar's approach, algorithms and special factorizations. [Franco](https://arxiv.org/abs/2308.01585) gives a recursive extraction.
- Earlier fibre bases and the broader geometric setting are covered by [Härterich](https://arxiv.org/abs/math/0412337) and [Braden and Proudfoot](https://arxiv.org/abs/2510.09488). The proof uses established Soergel theory. The proposed contribution is the combination of a down-set monomial basis, a generic complement, and a choice of masks by finite matching or partition conditions.
- The [OpenAI combinatorial invariance paper](https://github.com/openai/math/blob/main/preprints/Combinatorial-Invariance-of-Kazhdan-Lusztig-Polynomials-September-24-2026/paper.pdf) addresses equality under interval isomorphisms. [Sandvik](https://arxiv.org/abs/2610.05299) computes double-leaf coefficients. [Burrull, Li and Zeng](https://arxiv.org/abs/2610.32832) treat a family of permutations. These have different targets.
- I searched arXiv titles and abstracts for combinations of Kazhdan–Lusztig, combinatorial interpretation, counting formula, masks, subexpressions, Soergel projectors and moment graphs, and checked Crossref title results. I found no identical general selection rule in the sources checked. This is not a certification of novelty. The Atlas release explicitly carries forward its previous assessment.
