---
title: "Extending a partial minimal transversal using private edges"
date: "December 11, 2026"
geometry: margin=1in
---

**Problem.** Given a hypergraph, enumerate its inclusion-minimal hitting sets in time polynomial in the input and the complete output. Here we give an exact prefix-extension test. It yields polynomial delay for a restricted class and an unconditional example where the proposed unrestricted algorithm takes exponential time.

### A prefix-extension test

At a node of a binary enumeration tree let $I$ be the vertices already chosen, $F$ the free vertices and all others forbidden. Write $P$ for the edges containing exactly one member of $I$ and $D$ for those disjoint from $I$. For $v\in F$ write $C(v)=\{e\in P:v\in e\}$. Form the attainable unions $U=\bigcup_{v\in B}C(v)$ over $B\subseteq F$. There is no need to retain the set $B$ that produced a union. For each such $U$ put
$$F_U=\{v\in F:C(v)\subseteq U\}.$$

**Lemma.** There is a minimal hitting set extending this prefix exactly when some attainable $U$ satisfies both conditions below.

1. Each $a\in I$ owns an edge of $P\setminus U$, meaning that $a$ is its unique vertex in $I$.
2. $F_U$ hits every edge of $D$.

**Proof.** Given an extension $T$, take $B=T\setminus I$. Each $a\in I$ has a private edge in $T$ by minimality; it lies outside $U$. Every unhit edge meets $B$, and $B\subseteq F_U$. Conversely, start with $I\cup F_U$. It hits all edges. For each $a\in I$ its edge in condition 1 contains no vertex of $F_U$, so it is private even after including *all* those free vertices. Repeatedly discard redundant free vertices. When this ends every surviving free vertex is necessary and every original chosen vertex still has its private edge. The result is the desired extension. This also works for the empty edge and for the empty hypergraph.

### An output-sensitive consequence

Compute the unions starting with the empty set and updating the list by union with each successive column, removing duplicates. Intermediate lists are subsets of the final one. If there are at most $K$ distinct attainable unions at each visited node, the test costs $K\operatorname{poly}(L)$ time and space, where $L$ includes the vertex list and all edge incidences. Sorted lists allow deterministic duplicate removal within this bound since $\log K\le L$. Branch on each vertex, using the test to prune exactly infeasible prefixes. Between successive outputs, and before the first or after the last, a depth-first traversal visits $O(n+1)$ nodes, including rejected children. The delay is $K\operatorname{poly}(L)$ and independent of the number of earlier outputs.

In particular, suppose the vertex–edge incidences are the union of $k$ rectangles $A_j\times B_j$ with vertices on the left and hyperedges on the right. The rectangles may overlap. Every private column is a union of some $B_j\cap P$, so $K\le 2^k$. This gives delay $2^k\operatorname{poly}(L)$, polynomial when $k=O(\log L)$. The enumerator operates on the ordinary incidence lists. It needs neither an optimal cover nor any supplied cover. More generally the bound uses the unions on *live private edges*, which may be far fewer than the unions on all input edges.

### Why this does not resolve the full question

On ordinary vertices $1,\ldots,n$ and one selector $s$, with $n\ge4$, use as edges all $(n-1)$-subsets of the ordinary vertices and all triples $\{s,i,j\}$ with $i<j$. Without $s$, a hitting set must contain at least $n-1$ ordinary vertices to meet every triple. With $s$, at least two ordinary vertices are necessary and sufficient to meet every $(n-1)$-set. Hence the minimal outputs are exactly the listed edges. Both lists have $n+\binom n2$ members.

For **every** variable order the eager union-list algorithm encounters exponentially many unions as soon as it explores the branch including the first vertex. If that vertex is ordinary, say $i$, select arbitrary subsets of the other $n-1$ ordinary vertices as free choices. The private edges $\{s,i,j\}$ distinguish all $2^{n-1}$ choices through the incidences at $j$. If the first vertex is $s$, a subset of ordinary vertices leaves precisely the pairs in its complement untouched among the private triples. For complements of size at least two, this recovers the complement from the pairs. There are at least $2^n-n-1$ such unions. The input and output lengths are polynomial in $n$. This refutes an output-polynomial bound for eager construction of every union, even with a freely chosen first vertex. It leaves open tests that find a sufficient union implicitly or skip unnecessary unions.

### Checks and context

Run `python private_profiles.py`. The script compared every prefix answer and every output with exhaustive enumeration on all 199 clutters on zero through four labelled vertices (14,213 prefix tests), and checked the self-dual family through nine ordinary vertices. The extension lemma and exponential obstruction above are general proofs. For the wider complexity context see [Kobayashi, Kurita and Wasa](https://arxiv.org/abs/2610.11473) and the accompanying note on ETH. The algorithm here uses no ETH assumption. Its priority relative to width-parameterized enumeration algorithms has not been established.
