# What the proof and checks establish

## Target and dependencies

[Libedinsky and Williamson, Problem 1.2](https://arxiv.org/pdf/2004.00045v1#page=2) asks for a subset indexing an isomorphism after applying their canonical light leaves and the projection in §2.6. The test in this paper retains the first independent projected rows, in each defect separately, using a fixed order on descent sets. This order is determined by the positions in the chosen word. Changing the reduced word can change the set.

1. **Which projection?** The top indecomposable can have several embeddings into a whole word. Proposition 3 uses the unique top block inside the preceding favourite summand tensored with the new factor. Only this smaller product has the unshifted decomposition needed for the proof. The elimination of extra realization variables uses an idempotent in an ideal whose powers intersect in zero.
2. **Which leaf?** In [arXiv v1, §3.2, p. 8](https://arxiv.org/pdf/2004.00045v1#page=8), the bottom normalization following (3.3) for the down map conflicts with the stated degree in Lemma 3.3. We use the nonzero degree −1 map of that lemma, normalized by the Demazure merge on the next possible degree. The bottom maps to zero. A change of nonzero scalar rescales a row and leaves the selection unchanged.
3. **Why triangular?** In Lemma 4 the adjustment of a descent variable kills the shorter of the two possible prefix endpoints. If both steps are down, the value at the longer endpoint determines the result after tensoring with this factor. On equal weights the correction terms vanish under the leaf by homogeneity. This proves the comparison for the actual maps.
4. **Why reduction works.** Lemma 5 first gives a basis for the polynomial image by the determinant-one pairing. A separate last-difference argument gives invertibility at the all-ones evaluation point. Coefficients in a fixed weight are constant, so the lower-weight columns must be discarded when using this specialization.
5. **Why a basis in the required quotient?** The argument uses the ordinary double leaves theorem for an upper bound and the pairing for independence. Lemma 6 identifies restriction of functionals with restriction to the column image of the favourite projector. A lower triangular row operation with nonzero diagonal preserves every initial row span there. The final polynomial identity uses [Elias and Williamson, Theorems 1.1 and 3.5](https://arxiv.org/abs/1212.0791).
6. **How finite is the test?** The simultaneous constraints mention all prefixes. No previously selected mask sets or polynomial coefficients are inputs. Section 6 bounds certificates by finite arithmetic lists with finite residue-multiset comparisons. Sequential elimination is the practical alternative. This is a global algebraic test with cancellation.

## Exact computations

The scripts use rational arithmetic on examples with integral Cartan entries. Python 3.12.14 and SymPy 1.14.0 produced the attached logs. The original project’s [check.py](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/kazhdan-lusztig-polynomials/checks/check.py) is preserved as `original_check.py`. It supplies sparse polynomial commutator equations, Coxeter operations and a reference Hecke recurrence. No recurrence value enters the selected sets.

| Run | Words | Word–endpoint pairs | Masks | Outcome |
|---|---:|---:|---:|---|
| `python verify.py -v` | 23 | 477 | 887 | 579 retained, all coefficients agree |
| `python verify.py --s4` | 66 | 959 | 1,871 | 987 retained, all coefficients agree |
| Direct leaves in type A₃ | 66 | 959 | 1,871 | 1,551 graded blocks, all pivot sets agree |
| Direct leaves in affine A₂ | 7 | 202 | 416 | 328 graded blocks, all pivot sets agree |

The last two rows come from `python direct_leaves.py`. They overlap the counting tests. The direct run covers 2,287 leaves. There are 90 nonidentity equal-weight triangles across the two families. In six affine blocks the actual restricted rows differ from the projector rows. The initial ranks still agree.

### Projector and counting check

`verify.py` computes the kernel of the commutator equations before evaluation. It then evaluates the kernel basis at simple roots one. With the already computed prefix compression E, let Aᵢ be the evaluated compressed bottom-killing maps E Tᵢ E. The program proposes P = E − Σ cᵢ Aᵢ by solving the trace equations tr(Aⱼ P) = 0. It checks the matrix equalities Aⱼ P = 0, both corner identities, preservation of the bottom vector and idempotence. On the compressed image the solution is unique even after evaluation. The true evaluated complementary projection lies in the span of Aᵢ, so the annihilation forces the image into the top block. Conversely each Aᵢ kills that block and preserves the lower part by the polynomial decomposition. Thus P = E − Σ cᵢ Aᵢ has the required action.

For each endpoint the check uses the full matrix of descent columns and its exact inverse. It compares row pivots using every raw column of the specified size with those obtained from the square block on the descent basis. Only then does it run the separate Hecke comparison. This procedure tests the specialized equations. It does not enumerate the arithmetic certificates in Section 6.

### Direct check of leaf maps

`direct_leaves.py` shares the projector computation. It independently constructs the maps on split mask coordinates. A tensor with the last identity makes two copies of the previous matrix. Multiplication selects bit zero. On an up take, the new reduced model uses the corresponding word projector. On a down step, the program transports the reduced model to one ending in the required letter. It applies the divided difference on the middle tensor position, projects back and, for a take, multiplies and projects to the shorter prefix.

For a commuting interchange the local map permutes the two bits. For a three-letter braid aba to bab, the generic local fibres at the identity and at a on the source have two rows. The remaining fibres are singletons. Write r,t for the prefix-transformed simple roots of a,b evaluated at ones. In either double fibre the bottom vector has entries (1,1). The lower summand is generated in that fibre by (t,r+t), the entries of the map inserting the middle b factor. More explicitly the inserted element is the sum of the two copies of the b root divided by two. It has zero value when b is taken. When b is skipped, the two values are the b root and its reflection by a. This is the inclusion of the lower a summand obtained by splitting the two a factors and inserting the invariant tensor for b. The functional with coefficients ((r+t)/r,−t/r) sends the bottom to one and kills that summand. On singleton fibres it suffices to copy the value. The output is constant on each target fibre, as required by the bottom in its one-dimensional top component. The program sandwiches the braid map between the two favourite projections and checks both inverse compositions. It uses no braid of length greater than three.

Each actual top-coordinate leaf is paired against all descent columns of its endpoint. The program checks vanishing on lower weights, unitriangularity at equal weight, agreement of the restricted block with the product of the two matrices, and equality of row pivot lists. The examples in Section 7 are printed in `direct.log`. The tests cannot establish the universal theorem and do not check Lean code.

## Priority and interpretation

[Henriksson’s first draft](https://doi.org/10.5281/zenodo.24963199) and [second draft](https://doi.org/10.5281/zenodo.24988322) are dated December 8, 2026, before the December 11 matching draft. In particular, page 2 of the second explicitly distinguishes the projected canonical light-leaf question. Neither a priority claim for the broader counting question nor a claim that historical expectations for a combinatorial explanation are settled is warranted here. The substantive claim to check in this paper is that the word-only test gives the specified basis for the specific inclusion, including the normalization qualification above.
