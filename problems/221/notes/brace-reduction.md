---
title: "Exact bipartite matching on braces"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

ProofAtlas #221 asks for a deterministic polynomial-time decision algorithm for a perfect matching with exactly $k$ red edges in an arbitrary red/blue bipartite graph. The construction below reduces this problem to one instance on a brace, preserving the entire set of solutions. It also transfers any counterexample to a proposed determinant identity from arbitrary bipartite graphs to braces. The determinant identity and the general algorithm remain unresolved here. No priority claim is made for the reduction.

## A matching-preserving reduction

Let $G$ have $n$ vertices on each side, assume $0\le k\le n$, and first check for an ordinary perfect matching by a deterministic bipartite matching algorithm. If none exists, reject. For any $2\le r\le n$, construct an $r$-extendible bipartite graph $H$ with $N=n+r\max(1,k)$ vertices on each side, in which the perfect matchings with $k$ red edges are in explicit bijection with those of $G$. Here $r$-extendible means the graph is connected and every matching of size $r$ extends to a perfect matching. For $r=2$ this gives a bipartite brace. Inputs with $n<2$ can be decided directly.

Put $L=\max(2,k+1)$ balanced layers around a directed cycle. Layer zero is $G$. Each other layer has $r$ vertices on each side. Its only internal edges are one fixed blue perfect matching. From **every left vertex** of layer $i$ add red edges to **every right vertex** of layer $i+1$ modulo $L$. These are the only edges between layers.

Let $c_i$ be the number of edges of a perfect matching going from layer $i$ to its successor. If a layer has $b_i$ pairs, its internal edges must number both $b_i-c_i$ and $b_i-c_{i-1}$. Hence all $c_i$ equal a common integer $c$. A matching using a forward edge uses at least $L$ red edges. Since $L>k$, every solution is internal to the layers and consists of a solution in $G$ and the uniquely prescribed blue edges elsewhere. Conversely each original solution extends in this way. In fact the same bijection holds at every red count less than $L$.

To check extendibility, identify each right vertex with its partner under a fixed internal perfect matching, using the one found in $G$ for layer zero. Regard the layer pairs as vertices of a directed graph, with each bipartite edge now an arc. It includes a loop at every vertex. After deleting any set of fewer than $r$ vertices, every layer is still nonempty and the forward arcs connect the remaining directed graph strongly. For two distinct vertices in one layer one can travel once around the cycle.

For a nonempty set $S$ of left vertices with $|S|\le N-r$, its right neighborhood, in the identified labels, contains $S$. If it had fewer than $r$ vertices outside $S$, deleting those outside neighbors would separate $S$ from at least one other remaining vertex, contradicting strong connectivity. Thus $|N_H(S)|\ge |S|+r$. Prescribe any $r$ independent edges and delete their endpoints. Every remaining nonempty left subset has size at most $N-r$ and has lost at most $r$ right neighbors. Hall's theorem completes the prescribed matching. The forward arcs and the internal matching ensure connectivity of the original graph. The construction adds $2nr+(L-2)r^2+(L-1)r$ edges, hence is linear-size in the input for each fixed $r$. Swapping the meanings of the two colors before construction can replace $k$ by $\min(k,n-k)$ when only the decision problem is of interest.

## Consequence for the affine-slice determinant

Label the original vertices first on each side, by $0,\ldots,n-1$. Define
$$
 P_{G,t}(\lambda)=[y^t]\det\big[ {\bf1}_{ij\in E(G)}(\lambda+i)^j y^{\rho_{ij}}\big],\qquad
 \rho_{ij}={\bf1}_{ij\text{ red}}.
$$
Give each added internal blue matching edge identical new row and column indices. The Leibniz expansion and the proved bijection give the exact polynomial identity
$$P_{H,k}(\lambda)=
 \left(\prod_{j=n}^{N-1}(\lambda+j)^j\right) P_{G,k}(\lambda).$$
Every extended permutation fixes the new indices, so even its sign is preserved. The multiplier is nonzero. Consequently the assertion that a nonempty target always has a nonzero polynomial is **equivalent on braces and on arbitrary bipartite graphs**. The implication from braces to all graphs uses one constructed graph and needs no gluing of decisions from several graph components. The same reasoning works for every fixed $r$ (small inputs can be padded by forced internal pairs).

A nonvanishing theorem would give the desired deterministic algorithm: the degree in $\lambda$ is at most $N(N-1)/2$ and that in $y$ at most $N$, so interpolation uses a polynomial-size grid of integers, with polynomial bit lengths also for the determinants. We have not proved that nonvanishing theorem. The 2026 article proposing it reported a flaw in its proof in December. A more recent preprint on deterministic subexponential algorithms for general exact matching does not claim the polynomial bound for this target. [Du, v3, Theorem 1.2](https://arxiv.org/abs/2604.01571v3) · [Author's December update](https://arxiv.org/abs/2604.01571) · [Subexponential algorithm](https://arxiv.org/abs/2612.04427).

## A scope check

The construction can give a graph with arbitrarily high extendibility while preserving gaps in the feasible red counts. Start with an alternating even cycle whose two perfect matchings have respectively zero and $n$ red edges, and use $L=n+1$ layers. All intermediate counts remain impossible. Thus interpolation between the minimum and maximum attainable counts does not follow even under high extendibility. This is an obstruction to that particular strategy; testing the exact count by other means remains possible.

For the original algebraic randomized method see K. Mulmuley, U. Vazirani and V. Vazirani, *Matching is as easy as matrix inversion*. [Combinatorica, 1987](https://doi.org/10.1007/BF02579206).
