# 221 · Deterministic polynomial-time exact bipartite matching

**Partial progress** · Theoretical computer science

## Question

Does there exist a deterministic algorithm which, for every explicitly encoded finite simple bipartite graph G=(U∪V,E), a red/blue colouring of E and an integer k encoded in binary, decides in time polynomial in the total input bit length whether G has a perfect matching with exactly k red edges? Unequal side sizes or k outside 0,...,|U| are immediate No instances.

## Progress

The notes reduce the search to a restricted matching family and give a determinant test under symmetry assumptions.

## Research files

- [notes/brace-reduction.md](notes/brace-reduction.md)
- [notes/brace-reduction.pdf](notes/brace-reduction.pdf)
- [notes/check.py](notes/check.py)
- [notes/symmetry-test.md](notes/symmetry-test.md)
- [notes/symmetry-test.pdf](notes/symmetry-test.pdf)

[Source for the question](https://a3nm.net/work/research/questions/)

## Further work

[Cancellation in the affine-slice determinant](affine-slice/) gives a family with perfect matchings of the desired weight but zero signed coefficient. The general algorithmic question remains open.

[Return to the problem index](../../README.md)
