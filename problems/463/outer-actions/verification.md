# What the argument establishes

## Question and attribution

Farah and Hirshberg explicitly ask whether a counterexample to Naimark’s problem can have an outer automorphism. See [arXiv:1612.01170v2, p. 2](https://arxiv.org/pdf/1612.01170v2#page=2) after their Theorem 1.2. The existence question is also on [p. 19 of Vaccaro’s preprint](https://arxiv.org/pdf/1711.05845v4#page=19). Vaccaro’s **numbered Question 6.2** asks a different question about extending an automorphism to every ambient algebra. No solution to that question is asserted here.

The paper answers the existence question with an action of a finite cyclic group, chosen in advance. Each pair of group and simplex can give a different algebra. The result does not assert a simultaneous action of all cyclic groups on one algebra.

## Checks of the logical dependencies

1. **Fixed algebras.** For a stabilizer of order h, take the generator m/h of the subgroup in the cyclic group of order m. The forward shift on each h-block has character +1 in units of 1/h. The embedding on the next tensor stage uses weight of the column minus weight of the row. This cancels the character of the original matrix unit. The nested full matrix copies make the fixed algebra simple. No assumption about simplicity of fixed algebras for general actions is needed.
2. **Fixed representation classes.** An implementing unitary for the stabilizer generator can be normalized to have finite order by Schur’s lemma. One eigenvector supplies an invariant pure state. This is why the paper restricts to cyclic groups. An arbitrary finite group need not have a common eigenline for the implementers.
3. **Pure extensions.** A proposed extension of the restriction to the fixed algebra has orbit average equal to the chosen invariant pure state. Purity forces each state in the average to equal that state. This works for mixed extensions as well. Homogeneity is used only on the separable simple fixed algebra. It is unnecessary to extend the resulting automorphism to the whole base.
4. **Equivariance.** Both the flag and every partial isometry are fixed by the stabilizer. Transporting them around an orbit is independent of the group representative. The chosen GNS maps preserve cyclic vectors and compose exactly, avoiding any scalar ambiguity in the group action.
5. **Representations.** Strong limits are taken afresh after applying the finite identities in the representation under study. The range of each flag determines the full isotypic subspace through its base orbit. The complement contains no irreducible base subrepresentation. An irreducible representation supported there would restrict irreducibly to the base, a contradiction. The other summand is the concrete representation with a multiplicity space. Irreducibility forces multiplicity one.
6. **Trace.** The initial and final projections of the remainder both tend strongly to zero on the base GNS subspace by the uniform trace estimate. Both a generator and its adjoint preserve that subspace. This gives uniqueness among all state extensions. The tracial GNS weak closures of the two algebras agree. No factoriality of the trace is needed.
7. **Outerness.** A sequence of tail shifts commutes asymptotically in tracial 2-norm with any fixed unitary in that weak closure, but the action multiplies every shift by the same nontrivial phase. Section 6 gives a separate test using compact off-diagonal blocks. Spatial implementation in the unique irreducible representation is consistent with outerness in the algebra.

## Literature checked on December 11, 2026

- [Kishimoto–Ozawa–Sakai, Theorem 1.1](https://arxiv.org/pdf/math/0110152) gives homogeneity with the same-kernel hypothesis. Simplicity gives zero kernels here.
- [Tanaka, Sections 2–5](https://arxiv.org/abs/2609.26930v1) constructs the original shell example. [OpenAI’s September preprint](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/A-counterexample-to-Naimarks-problem-in-ZFC-September-24-2026) gives another ZFC existence argument.
- [Lupini, November 2026](https://doi.org/10.5281/zenodo.24270969) supplies the general representation decomposition, nuclearity, arbitrary metrizable trace simplices and the description of intermediate algebras. The paper adapts these arguments to stabilizer-dependent flags. The intermediate-algebra consequence in Section 6 is included for its connection to the original research notes. It is not counted separately.
- The search covered arXiv, OpenAlex citation records, DataCite and relevant GitHub sources. I found no earlier proof of the cyclic-action assertion in the sources checked. Index coverage and recently posted preprints limit any priority inference.

## Scope of the executable

The Python check uses integer arithmetic for cyclic weights and permutations, at several tensor stages and every subgroup order for m from 2 to 18. It catches sign errors in the embeddings and tail phases. It cannot certify GNS theory, the representation decomposition or any assertion about limits. The proofs of those statements are in the paper.
