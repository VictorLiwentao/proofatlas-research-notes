---
title: "Evasiveness of monotone properties determined by component sizes"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

## The decision problem

An algorithm learns a simple graph on $n$ labelled vertices by asking whether a chosen pair is an edge. A graph property is *evasive* if every deterministic algorithm deciding it asks all $\binom n2$ questions on some input. The Aanderaa--Karp--Rosenberg conjecture asserts this for every nonconstant, isomorphism-invariant, edge-deletion-monotone property. Write $\lambda(G)$ for the integer partition of $n$ formed by the orders of the connected components of $G$.

**Theorem.** Fix $n\ge2$. Every nonconstant, edge-deletion-monotone property of the form $G\mapsto f(\lambda(G))$ is evasive.

For instance, this covers the property that every component has at most $k$ vertices, for every $1\le k<n$. More generally one may allow any collection of component-size patterns closed under splitting parts. The general conjecture also permits dependence on edges inside a component. The theorem below is a research note on a subclass. Its priority is undetermined.

## A weighted fixed-graph identity

For a permutation $\sigma$ of the vertices, write $m_j(\sigma)$ for its number of $j$-cycles. For a graph fixed by $\sigma$, let $o_\sigma(E(G))$ count its orbits on the edges of $G$. Put
$$w_n(\sigma)=\sum_{j\mid n,\ j>1}j m_j(\sigma).$$
For **every** real function $f$ on the partitions of $n$,
$$
\frac{1}{n!}\sum_{\sigma\in S_n}\operatorname{sgn}(\sigma) w_n(\sigma)
 \sum_{G:\,\sigma G=G}(-1)^{o_\sigma(E(G))} f(\lambda(G))
 =(-1)^{n-1}\big(f(1^n)-f((n))\big).
\tag{1}
$$
The two surviving *types* are the edgeless type and the connected type. Individual connected graphs can have different coefficients.

**Generating functions.** Give $p_k$ degree $k$ and let $\psi_j(p_k)=p_{jk}$, extended multiplicatively and linearly. For a permutation $\tau$ let $p(\tau)=\prod_k p_k^{m_k(\tau)}$. Let $B_i$ be the sum of $(-1)^{o_\tau(E(H))}p(\tau)/i!$ over permutations of $i$ vertices and connected graphs $H$ they fix. Set $B=\sum_{i\ge1}B_i$. For unrestricted graphs the analogous series, including degree zero, equals $1+p_1$. Indeed, for $i\ge2$ each permutation has at least one orbit on possible edges. Summing over all choices of orbits gives zero.

Decomposing a graph into its components gives
$$
1+p_1=\exp\left(\sum_{j\ge1}\psi_j(B)/j\right).
$$
To see the normalization, consider one cycle of $j$ components of order $i$. There are $(ij)!/((i!)^j j)$ cyclic arrangements of their disjoint label sets. Choose the bijections between successive sets, apart from the last, in $(i!)^{j-1}$ ways. The final bijection is specified by the return permutation $\tau$ on the first set. A connected graph there fixed by $\tau$ determines all the others. Its edge orbits under $\tau$ correspond bijectively to global edge orbits in this cycle, and each vertex cycle becomes $j$ times as long. Dividing by $(ij)!$ gives the factor $1/(j i!)$. Taking an unordered set of these cycles gives the exponential.

Formal logarithms and divisor Möbius inversion now give
$$
 B=\sum_{k\ge1}\frac{\mu(k)}{k}\log(1+p_k),\qquad
 B_i=\frac1i\sum_{k\mid i}\mu(k)(-1)^{i/k-1}p_k^{i/k}.
$$
Indeed, the coefficient multiplying $\psi_d(B)$ in the inversion is $d^{-1}\sum_{k\mid d}\mu(k)$. For a prescribed component pattern, multiply, over component sizes $i$, the factors
$$
 T_{i,m}=[u^m]\exp\left(\sum_{j\ge1}u^j\psi_j(B_i)/j\right),
$$
where $m$ is the number of components of that size. The exponent of $u$ records the number of components in a cycle. Each coefficient extraction uses its own variable.

**Selecting the two types.** Write $c_s=1$ if $s>1$ divides $n$, and $c_s=0$ otherwise. Substitute $p_s=(-1)^{s-1}(1+\epsilon s c_s)$, with $\epsilon^2=0$, in the degree-$n$ expressions. The coefficient of $\epsilon$ in $p(\sigma)$ becomes $\operatorname{sgn}(\sigma) w_n(\sigma)$. It therefore suffices to calculate this coefficient for each component pattern.

For $i>1$, all summands in $\psi_j(B_i)$ have the same constant sign $(-1)^{ji-1}$. Their constants sum to zero because $\sum_{k\mid i}\mu(k)=0$. Their combined linear coefficient is $j(-1)^{ji-1}\sum_{k\mid i}\mu(k)c_{jk}$. It follows that for $m>0$
$$
 T_{i,m}=\epsilon(-1)^{mi-1}\sum_{k\mid i}\mu(k)c_{mk}.
$$
For singletons $B_1=p_1$ and the series from which $T_{1,m}$ is extracted is
$$
 (1+u)\left(1+\epsilon\sum_{j\ge1}(-1)^{j-1}c_j u^j\right).
$$
Thus two distinct nonsingleton sizes give a zero product. One nonsingleton size accompanied by two or more singletons also gives zero. It remains to check the following possibilities.

* All singletons give $(-1)^{n-1}(c_n-c_{n-1})=(-1)^{n-1}$ as the linear coefficient.
* For $m$ parts of size $i>1$ and one singleton, $mi=n-1$. Every $mk$ with $k\mid i$ divides $n-1$, so $c_{mk}=0$.
* With no singleton, $mi=n$. If $m>1$ then every $mk$ divides $n$ and exceeds one, so the Möbius sum vanishes. If $m=1$, the sum is $\sum_{k\mid n,\, k>1}\mu(k)=-1$, giving coefficient $(-1)^n$.

This proves (1) by linearity.

## From the identity to the query lower bound

A nonconstant deletion-monotone property accepts the empty graph and rejects the complete graph. For a component property these have values $f(1^n)=1$ and $f((n))=0$. Equation (1) implies that some permutation has nonzero signed sum over the accepted graphs it fixes.

Here is the obstruction to a short decision tree. Accepted edge sets form a simplicial complex $K$ on the possible edges. A non-evasive monotone complex is collapsible, hence has zero reduced rational homology (see Miller). The property accepting only the empty graph can also be handled directly by running an algorithm on the empty input. Every permutation acts on the augmented rational chains of $K$. The alternating sum of chain traces equals the alternating sum of homology traces by additivity of trace in short exact sequences, so it would vanish for an acyclic complex. But an invariant face with $e$ edges has orientation sign $(-1)^{e-o_\sigma}$ and chain degree $e-1$. Its contribution is $-(-1)^{o_\sigma}$, also valid for the augmented empty face. Non-invariant faces have zero trace. Thus the chain trace is precisely the negative of the fixed-graph sum, a contradiction. This proves the theorem.

## Limit of this test

On four vertices the monotone property “at most two edges” distinguishes a three-vertex path plus an isolated vertex from a triangle plus an isolated vertex. The two graphs have the same component sizes. Its weighted sum on the left of (1), with the property indicator in place of $f$, is zero. In fact the only cycle types with nonzero weight are $(2,1,1),(2,2),(4)$, with normalized weights $-1/2,1/2,-1$ and fixed-graph sums $-2,-2,0$, respectively. The identity permutation alone has fixed-graph sum $1-6+15=10$ and certifies evasiveness in this example. Thus the obstruction used in (1) can vanish for a monotone property outside the theorem.

**Why changing the permutation weights alone cannot extend (1) to every monotone property.** For every $n\ge4$, no single vertex permutation is transitive on the $N=\binom n2$ potential edges. For an $n$-cycle, cyclic distances one and two give different orbits. With multiple vertex cycles, an edge within a nontrivial cycle and an edge across cycles have different orbits, and the identity fixes all edges. Write $d_1,\ldots,d_a$ for the edge-orbit lengths of a permutation, so $a\ge2$. Its signed fixed-graph enumerator by edge count is
$$Q_\sigma(x)=\prod_{b=1}^a(1-x^{d_b}).$$
The fixed-graph trace for the threshold property $|E|\le r$ is $[x^r]Q_\sigma(x)/(1-x)$. This quotient is a polynomial of degree $N-1$ vanishing at one. Consequently the traces for $r=0,\ldots,N-1$ sum to zero, for each permutation separately. The same is true after taking any fixed linear combination of those traces, although **every one** of the $N$ threshold properties has endpoint difference one. No choice of permutation weights can recover that difference for all monotone properties, or even give a strictly positive certificate on every threshold. This obstruction still permits choosing a different permutation for each property.

**Computational check.** The accompanying Python script directly enumerates the unions of edge orbits in each contributing permutation class and computes their component sizes. Exact rational arithmetic checks all coefficients of (1) for $2\le n\le7$ and the four-vertex example. The proof applies to all $n\ge2$.

**Reference.** Carl A. Miller, *Evasiveness of Graph Properties and Topological Fixed-Point Theorems*, [arXiv:1306.0110](https://arxiv.org/abs/1306.0110). This supplies the decision-tree and topological background.
