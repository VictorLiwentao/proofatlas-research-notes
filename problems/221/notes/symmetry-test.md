---
title: "A deterministic determinant test for symmetric exact-matching families"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

Let $F$ be the family of perfect matchings of one specified red count $k$ in a finite simple bipartite graph. View each matching as its binary edge incidence vector. For $F\ne\varnothing$ let
$$V=\{v:F+v=F\},\qquad q=|F|/|V|,$$
where addition is symmetric difference. The set $V$ is a binary vector subspace. Its translates partition $F$ into $q$ parts of equal size.

**Theorem.** Assign distinct primes $p_e$ to the edges. For an integer $t\ge1$, put $p_e^t y^{\rho_e}$ in the matrix entry of edge $e$, where $\rho_e$ is one for red and zero for blue. Put zero in every missing entry, and let $D(t)$ be the coefficient of $y^k$ in the determinant. If $F\ne\varnothing$, then $D(t)\ne0$ for some $1\le t\le q$. Consequently, under the promise that $F$ is empty or $q\le Q$, membership is deterministically decidable in time polynomial in the graph size and $Q$. Neither $V$ nor an element of $F$ is required as input. When $F$ itself is affine, the first test $t=1$ suffices. The unrestricted polynomial-time question remains open in this argument.

## Factoring a translation symmetry

Choose a nonzero $v\in V$ minimal under inclusion of edge supports. It is the symmetric difference of any $M\in F$ and $M+v$, hence its edges form disjoint alternating even cycles. Every member of $F$ covers the vertices of these cycles entirely with edges of $v$, using one of two orientations on each cycle. On these vertices the markings in $M+v$ are precisely the complementary orientations. Since their red counts agree and all other edges are unchanged, **every** $M\in F$ uses half the red edges of $v$ on the affected vertices.

Thus $F$ is an exact Cartesian product. The first factor $C$ consists of all orientation choices on the cycles of $v$ selecting half their total red edges. The other factor consists of all perfect matchings of the remaining vertices at the remaining red count. Any choice from each factor combines to a matching of the original target. Edges incident to the cycle vertices but outside $v$ are absent from every member of $F$.

Translation stabilizers multiply for a nonempty Cartesian product on disjoint coordinates: projecting an invariant translation gives an invariant translation of each factor, and the converses combine. Fixed-zero coordinates contribute only zero. The stabilizer of $C$ has exactly two elements. Complementing every orientation stabilizes $C$. Any further nonzero stabilizing vector would be a proper subset of $v$ and extend by zero to stabilize $F$, contradicting minimality.

Repeat on the remaining vertices until the remaining family $C_0$ has trivial translation stabilizer. If the extracted factors are $C_1,\ldots,C_h$, put $a_i=|C_i|/2$ and $a_0=|C_0|$. The product and stabilizer identities give
$$q=a_0\prod_{i=1}^h a_i.$$
An empty vertex set contributes the single empty matching.

## Why one list of powers tests all the hidden factors

After a fixed reordering of rows and columns, the sign of a matching is a fixed sign times the product of the permutation signs on these vertex blocks. Hence $D(t)$ is, up to one sign, the product of the factors' signed sums. For a factor $C$, its sum has the form
$$f_C(t)=\sum_{M\in C}\epsilon_M b_M^t,\qquad b_M=\prod_{e\in M}p_e,\qquad \epsilon_M\in\{-1,1\}.$$
The bases are distinct positive integers by unique factorization. A linear combination of $s$ exponentials with nonzero coefficients and distinct positive bases has at most $s-1$ distinct real zeros. Divide by the smallest base to the power $t$, differentiate, and apply Rolle's theorem and induction. A singleton factor never vanishes; a two-term sum with distinct bases never vanishes at a positive $t$.

In an extracted factor the two complementary matchings $M$ and $M+v$ have prime products $b_M$ and $P/b_M$, where $P=\prod_{e\in v}p_e$. Their signs differ by a fixed factor $\eta\in\{-1,1\}$: flipping a cycle with $2\ell$ edges has permutation sign $(-1)^{\ell-1}$ in either direction. Pairing complements gives
$$f_{C_i}(-t)=\eta P^{-t} f_{C_i}(t).$$
Its real zeros occur in opposite pairs away from zero. Since there are at most $2a_i-1$ distinct real zeros in total, at most $a_i-1$ are positive. The residual factor excludes at most $a_0-1$ positive arguments. Therefore $D$ has at most
$$\sum_{i=0}^h(a_i-1)\le\prod_{i=0}^h a_i-1=q-1$$
distinct positive real zeros, by expanding $\prod(1+(a_i-1))$. At least one of the integers $1,\ldots,q$ works. This proves the theorem. In the empty case the determinant coefficient is identically zero by expansion. The first $|E|$ primes can be sieved in polynomial time. For $t\le Q$ all entries at $y=0,1,\ldots,n$ and their determinants have polynomial bit length in input size and $Q$, so exact interpolation gives the claimed running time.

## Connection with parity probes

One natural test specifies some edges that a matching must contain, and uses the determinant in characteristic two to check whether an odd number of solutions remain. Let $b$ be the smallest number of required edges yielding odd parity for a nonempty $F$. Then $|F|\ge2^b$. At equality $F$ is affine and the prime test succeeds immediately, even if $b$ is large.

Here are details of this binary support bound. Vanishing parity of all probes of size below $b$ means the sum over $F$, in $\mathbb F_2$, of every polynomial of degree below $b$ vanishes. Squarefree coordinate monomials are the original probes, and linearity gives the rest. For any nonempty set with these vanishing moments, split along a varying coordinate when $b\ge1$. Both parts have vanishing moments below $b-1$ on the remaining coordinates, by multiplying the test by the relevant coordinate or its complement. Induction gives at least $2^{b-1}$ points on each side. The base case $b=0$ only uses nonemptiness.

At equality take any nonzero difference $v$ of two points of $F$. In the binary quotient by the line spanned by $v$, let $J$ be the cosets meeting $F$ in exactly one point. Every polynomial of degree below $b$ on the quotient pulls back to such a polynomial on the original space, so its sum on $J$ vanishes. At least one coset contains two points and $|F|=2^b$, giving $|J|<2^b$. The bound forces $J$ to be empty. Thus every difference of two points stabilizes $F$, making $F$ a coset of its translation stabilizer. This is the binary minimum-weight Reed–Muller argument specialized to the probes.

## Limit of the guarantee

For example, take $K_{3,3}$ with just the three diagonal edges red, together with $b$ disjoint four-cycles. In each four-cycle color the two edges incident with one left vertex red. Target $b+1$. The first component has three feasible permutations (the transpositions), with trivial translation stabilizer because the family has odd size. Each four-cycle has two choices of the same red count. Thus $|F|=3\cdot2^b$ while $q=3$. The matching-preserving brace construction in the accompanying note can hide this product inside a connected, 2-extendible graph, without altering $q$.

The parameter $q$ can grow faster than any polynomial. For the all-blue complete bipartite graph $K_{n,n}$ with $n\ge3$ and target zero, all $n!$ permutations belong to $F$. Any nonzero invariant translation would constrain a touched row to two particular columns in every matching, while all $n$ choices occur. Thus $V=0$ and $q=n!$. The example is easy to decide directly; it disproves a universal polynomial bound on this parameter. An unrestricted algorithm would need a separate bound on the power tests, or another way to handle the remaining families.

The written results here concern ProofAtlas #221. Priority of this parameterized test has not been established. The classical randomized determinant method is due to Mulmuley, Vazirani and Vazirani. [Original paper](https://doi.org/10.1007/BF02579206).
