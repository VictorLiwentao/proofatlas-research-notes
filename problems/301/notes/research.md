---
title: "A matching test for one-vertex replication"
subtitle: "Working note on the Conforti–Cornuéjols conjecture · ProofAtlas 301"
date: "December 2026"
geometry: margin=1in
fontsize: 11pt
---

# Why one replication matters

A clutter is a finite family of inclusion-minimal edges. It packs if the minimum number of vertices meeting every edge equals the maximum number of disjoint edges. It has the packing property if all its minors pack, with the usual convention for degenerate minors. The conjecture asks whether this implies equality, with integral optima, for arbitrary nonnegative integer vertex capacities [1].

Genuinely sufficient for the full conjecture would be a proof that every clutter with the packing property packs when one vertex has capacity two and all others have capacity one. Indeed, replacing that vertex by two interchangeable copies changes the dual capacity to two. Every minor of the replicated clutter either reduces to an ordinary minor of the original or retains both copies of a vertex of such a minor. Deleting either copy leaves at most one; contracting one makes the other redundant, since the edge using the contracted copy dominates its twin. Deletions and contractions on other elements commute with replication and removal of redundant edges. Thus a universal one-doubling theorem preserves the packing property. Iteration realizes all integral capacities, with zero handled by deletion. This is the standard replication formulation.

# Trying the exchange

Fix a vertex $v$ and give the other vertices unit capacity. Let $k$ be the ordinary optimum and assume every minimum cover uses $v$; otherwise the ordinary packing already attains the weighted optimum. The new minimum cover cost is $t=k+1$. A minimum cover through $v$ shows that deleting $v$ gives a clutter with cover number $k-1=t-2$, since a cheaper cover there could be augmented by $v$. Contracting $v$ gives a clutter with cover number at least $t$, since any cover avoiding $v$ costs at least $k+1$.

Assume first that $\{v\}$ is not an edge. By packing in the deletion and contraction minors, there exist a packing $P$ of $t-2$ edges avoiding $v$ and a family $Q$ of $t$ original edges disjoint outside $v$. For the latter, lift edges of the contraction to original edges. Write $Q_0$ for the edges avoiding $v$ and $M$ for the edges containing it. If $|M|\le2$ the task is done. If $\{v\}$ is an edge, all other edges avoid $v$ by minimality, and one can simply take the singleton twice and a maximum packing avoiding $v$.

**Exchange criterion.** Fix $P,Q$ with $|M|>2$. Construct the bipartite graph on $P,Q$ joining edges that intersect outside $v$. Write $r(X)$ for the maximum matching size from $X\subseteq Q$ into $P$. There is an integral packing of size $t$ using the two families as its pool of labeled edges if and only if there are two distinct $e,f\in M$ with
$$r(Q_0\cup\{e,f\})=|Q_0|.$$
Here labeled edges common to $P$ and $Q$ count on both sides of the conflict graph and conflict with each other.

Indeed $r(Q_0)=|Q_0|$ by Hall's theorem. A deficient set $S\subseteq Q_0$ could replace its neighbors in $P$, exceeding the maximum unmarked packing size. Fix two marked edges to allow. Independent sets in the induced bipartite graph on $P$ and $Q_0\cup\{e,f\}$ are exactly feasible mixes of those labeled edges. By König's theorem the largest size is
$$ (t-2)+|Q_0|+2-r(Q_0\cup\{e,f\}).$$
It reaches $t$ precisely under the stated condition. Any feasible mix uses at most two marked edges, and their allowed set can be padded to two. This proves the criterion. Equivalently, two marked elements must lie in the closure of $Q_0$ in the transversal matroid of the conflict graph. This reformulation concerns a fixed pair of packs.

# An explicit failure of the exchange strategy

Use vertices $a_1,a_2,a_3,v,b_1,b_2,b_3$. Take the paths $a_i,v,b_j$ for all $i,j$ and the bypass $P_*=\{a_1,b_2\}$. Discard the triple containing that bypass. These are the minimal internal vertex sets of directed source-to-sink paths: start at any $a_i$, go through $v$ to any $b_j$, or go directly from $a_1$ to $b_2$. Consequently the full clutter has the integral weighted min-max property by the vertex-capacitated max-flow theorem. Omitting a nonminimal path never decreases the attainable packing size, because it can be replaced by the bypass.

Choose $P=\{P_*\}$ and the diagonal $Q=\{\{a_i,v,b_i\}:1\le i\le3\}$. These are optimal for their respective deletion and contraction problems. Here $k=2$, $t=3$, and $Q_0$ is empty. The bypass meets two diagonal paths, so only one marked element is in the closure of the empty set. The exchange criterion fails. Nevertheless the bypass together with $\{a_2,v,b_1\}$ and $\{a_3,v,b_3\}$ attains three at capacity two. Getting the third path requires an edge outside the specified pool.

This rules out an argument that takes arbitrary optimal packs in the two minors and then exchanges whole edges between them. The unresolved step is forcing a suitable choice or replacement in every packing clutter. The switching of path segments available in this example uses its network representation; the conjecture supplies no such representation in general.

# Source and check

1. [Testing the max-flow min-cut property and the replication conjecture](https://arxiv.org/abs/2606.16543), 2026, Conjecture 1 and Theorems 1–5. The paper gives finite weight bounds and proves classes of cases.
2. The accompanying Python script computes both integer optima on the example for capacities zero through three and checks the restricted pool at capacity two.
