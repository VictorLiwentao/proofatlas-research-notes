# Source and scope

## The claim

[Du, *Bipartite Exact Matching in P*, version 3, pages 3–4](https://arxiv.org/pdf/2604.01571v3#page=3) uses row labels and column exponents 0 through n−1. Theorem 1.2 asserts that whenever the exact-t family is nonempty on a bipartite brace, the degree-t coefficient in the red variable is a nonzero polynomial in the common shift. The counterexample uses precisely these labels and the intended 2-extendibility definition stated on page 13. The displayed Hall inequality on page 12, if read literally at size n−1, would be impossible for any such balanced graph. The paper addresses this explicitly.

[The author’s December 7 update](https://arxiv.org/abs/2604.01571v4) reports a flaw in the proof. It does not itself give a counterexample. The argument here shows the assertion fails for the published formula. It does not refute the existential algorithmic claim. [Amarilli's problem list](https://a3nm.net/work/research/questions/#complexity-of-the-exact-bipartite-matching-problem) asks for any deterministic polynomial-time algorithm. [Goel's December preprint](https://arxiv.org/abs/2612.04427) gives a subexponential algorithm in greater generality.

An arXiv, GitHub, DataCite, OpenAlex and Stack Exchange search did not identify an earlier explicit refutation in the sources examined. Some searches timed out. The two papers identified by OpenAlex as citing Du, [Bérczi–Csaplár–Yamaguchi](https://arxiv.org/abs/2604.20009) and [arXiv:2612.05064](https://arxiv.org/abs/2612.05064), describe a claimed algorithm. The search does not establish priority.

## Reproduction

Run `python3 verify.py --matrix`. The literal adjacency matrix uses a dot for an absent edge and B or R for its color. The script verifies each entry against the four-block graph rule and checks every nonempty left and right subset against the capped neighborhood bound.

The matching search tries every available column and prunes only when the running red count exceeds two. It checks the direct integer expansion for each exact-two permutation, with the inversion parity supplying the sign. The degree bound is 66, so all 67 coefficients must vanish. It separately checks the three profiles have 16 matchings each and give three nonzero polynomial contributions in the ratio −2 to 1 to 1. Exchanging labels 0 and 1 gives a nonzero polynomial, a control against a checker that always returns zero.

## Extensions

- Theorem 2 applies to a universal linear combination at a common sufficiently large positive shift. It requires nonnegative contributions on individual permutations. It does not exclude short lists of tests whose outputs are inspected separately. The proof uses the full polynomial filtration on the symmetric group.
- Theorem 3 concerns monomial substitutions with exponents of bounded total degree in the two vertex labels. The finite check constructs the signed cycles for degrees one to four and verifies connectedness, parity and each moment by integer arithmetic. The induction in the paper treats every degree. The combined example defeats either test separately.
- Neither theorem is a lower bound on the running time of all exact matching algorithms. No Lean proof is included.
