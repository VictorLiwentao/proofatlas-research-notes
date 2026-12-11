---
title: "Edge reconstruction and independent edge switches"
subtitle: "Working note on ProofAtlas 429"
date: "December 2026"
geometry: margin=1in
fontsize: 11pt
---

# Target

Harary asks whether any two finite simple graphs with the same edge-deletion deck and at least four edges must be isomorphic. The cards retain every vertex, including isolates. The result below excludes a construction of potential counterexamples and gives a necessary condition on an arbitrary counterexample. It does not establish the conjecture.

# A construction that works at three edges

Choose $m$ disjoint pairs of edge *labels* $(e_i^0,e_i^1)$ on a finite common vertex set. All $2m$ edges are distinct; their endpoints may overlap. For $x\in\{0,1\}^m$ let $G_x$ consist of the edges $e_i^{x_i}$. Suppose all even choices have one isomorphism type $G$ and all odd choices have one type $H$. They have the same edge deck. In fact, across all choices, pair a deletion at position $i$ with the identical deletion after flipping bit $i$. Each parity has equally many choices.

There is a genuine example for $m=3$. Partition the six edges of $K_4$ into its three perfect matchings, pairing the two edges in each matching. Every choice is either a triangle plus an isolated vertex or a claw. Flipping one bit interchanges the two types. These two graphs have the same edge deck.

**Proposition 1.** For every $m\ge4$ the construction forces $G\cong H$.

**Proof.** For an edge $e=uv$ let $b_e\in\mathbb R^V$ have ones at $u,v$ and zero elsewhere. Define $d_i=b_{e_i^1}-b_{e_i^0}$. Then the degree vector of a choice is
$$
 D(x)=\sum_i b_{e_i^0}+\sum_i x_i d_i .
$$
The number of pairs of adjacent edges is $(\|D(x)\|^2-2m)/2$. This is a polynomial of degree at most two in the bits. A function constant on each parity class has the form $a+b(-1)^{\sum x_i}$. For $m>2$ its degree can be at most two only if $b=0$, by uniqueness of multilinear interpolation on the Boolean cube. Therefore $\|D(x)\|^2$ is constant. Its mixed coefficient at $x_ix_j$ gives $d_i\cdot d_j=0$ for $i\ne j$.

The $d_i$ are nonzero, since distinct edges have distinct incidence vectors. They are pairwise orthogonal and consequently independent. Take their exterior product and expand:
$$
 0\ne d_1\wedge\cdots\wedge d_m
   =\sum_x(-1)^{m-|x|}
        b_{e_1^{x_1}}\wedge\cdots\wedge b_{e_m^{x_m}}.
$$
Some choice thus has independent unsigned edge-incidence columns. In any connected component with $v$ vertices these columns lie in $\mathbb R^v$, so there are at most $v$ edges. Each component is a tree or has just one cycle. In the latter case the cycle is odd, since the alternating sum of columns on an even cycle vanishes. In particular this graph is outerplanar.

Giles proved vertex reconstructibility for outerplanar graphs [2], and the standard implication from vertex to edge reconstruction for a graph without isolates and at least four edges applies [1,3]. For clarity, isolates cause no exception here. If an $m$-edge star occurs, a purported mate has all pairs of edges adjacent, hence is itself a star up to isolates when $m\ge4$. Otherwise neither graph has a vertex of degree $m$. The deck gives all proper star subgraph counts, hence $\sum_v\binom{\deg(v)}k$ for $2\le k<m$, as well as the vertex count and degree sum. Binomial inversion recovers the common number of isolates. Removing this many isolates from every card gives equal edge decks for the two graphs after discarding their original isolates. Apply vertex-to-edge reconstruction to the outerplanar choice and restore the isolates. $\square$

# What this says about an arbitrary pair

**Proposition 2.** If distinct isomorphism types $G,H$ are a counterexample on a common labeled set of $n$ vertices with $m\ge4$ edges, then *each* type has strictly more than $2^{m-1}$ distinct labeled copies on that set.

**Proof.** Put uniform probability on the labeled copies of each type. For every set of fewer than $m$ prescribed edges, the probability that all occur is the same for the two types. Indeed, repeated deletion gives equal decks at every smaller level, and labeling uniformly preserves that equality. Subtract the two probability measures and rescale their difference so that each copy of $G$ has weight $+1$. Copies of $H$ then have a common negative weight.

Fix a copy $A$ of $G$ with edges $a_1,\ldots,a_m$. Index each possible intersection with $A$ by its missing set $I\subseteq[m]$. The signed mass of that intersection class equals $(-1)^{|I|}$: inclusion-exclusion for the missing edges cancels every proper containment probability, leaving just the signed weight of $A$. Thus every even class contains at least one copy of $G$. If there are exactly $2^{m-1}$ copies, each even class contains a single positive block of weight one and no negative blocks. Each odd class then contains only negative blocks, of total absolute weight one.

We show this equality case forces the construction of Proposition 1, even if the negative weights were initially fractional. For $I=\{i\}$ the new edge outside $A$ has a probability distribution $\mu_i$ given by the negative absolute weights. In the unique block at $I=\{i,j\}$ let its two new edges be the set $U_{ij}$. For any edge $b$ outside $A$, the signed mass of blocks containing $(A\setminus\{a_i,a_j\})\cup\{b\}$ vanishes. Listing the possible intersections gives
$$
 \mu_i(b)+\mu_j(b)=\mathbf1_{b\in U_{ij}} .
$$
If some $\mu_i$ is not a point mass, its support consists of two elements; the same pair must then support every $\mu_j$ and be $U_{ij}$ for all pairs. For three distinct indices, prescribe all edges of $A$ except those three, together with the two common outside edges. This prescribes $m-1$ edges. The three even classes missing two of the indices contribute three positive blocks. The odd class missing all three has negative absolute mass at most one, and no other class can contribute. This contradicts balance. Consequently all $\mu_i$ are point masses on distinct edges $b_i$.

Inductively the whole mass of class $I$ lies on the block obtained by replacing every $a_i$ in $I$ with $b_i$. The statement holds for $|I|\le1$. For $|I|\ge2$ and $j\in I$, take the known block in class $I\setminus\{j\}$ and delete $a_j$. Among blocks extending this $(m-1)$-set, only class $I$ can have opposite sign: an extension can restore at most one missing edge of $A$. Balance and the total absolute mass one in class $I$ force every block there to contain this set. Varying $j$ forces all $b_i$ for $i\in I$ and determines the block. Proposition 1 now contradicts nonisomorphism. Interchanging the two graphs proves strictness on both sides. $\square$

If the two automorphism groups have equal order, the unweighted sets of labeled copies form a simple $(m-1)$-trade. The known gap in the volume spectrum immediately strengthens the bound in this case to at least $3\cdot2^{m-2}$ copies of each graph [4].

The strict bound is equivalent to $n!/|\mathrm{Aut}(G)|>2^{m-1}$ and its counterpart for $H$. The inclusion-exclusion part is the classical overlap-counting approach; no priority claim is made for the bound. Above equality an intersection class may carry several blocks of either sign. The Boolean choices in Proposition 1 have not been extracted from that situation. This is the step missing from a proof of #429.

# Allowing an alternating cycle of choices

The cube argument extends beyond independent binary choices. Replace its last two positions by an arbitrary alternating cycle: take distinct edge labels $s_1,\ldots,s_{2k}$, with $k\ge2$, and choose one block $\{s_j,s_{j+1}\}$, indices cyclic. Its sign is $(-1)^j$. The other $m-2$ positions remain independent edge pairs on distinct labels disjoint from the cycle labels. The sign of a realization is the product of its signs. If all positive realizations are isomorphic and all negative realizations are isomorphic, their decks agree. Indeed the signed deletions in a binary position cancel by flipping its bit, and a deletion in the last block leaves one cycle label which occurs once at either sign.

**Proposition 3.** For $m\ge4$ this construction also forces the two graph types to be isomorphic.

**Proof.** Equal edge decks give equal counts of adjacent edge pairs by counting those pairs on the cards: each occurs $m-2$ times. Hence the squared degree norm is constant throughout the construction. As before the $m-2$ binary differences $d_i$ are pairwise orthogonal. Let $U$ be their span and write $w_j=b_{s_j}$. Compare the change in the squared norm under flipping bit $i$ when the selected block is $\{s_j,s_{j+1}\}$ and when it is $\{s_{j+1},s_{j+2}\}$. Their difference is $2d_i\cdot(w_j-w_{j+2})$, which vanishes. Thus $w_j-w_{j+2}\in U^\perp$.

In the quotient by $U$, each $w_j$ still has coordinate sum two, since vectors in $U$ have sum zero. If every consecutive pair of these images were linearly dependent, the two members of every consecutive pair would be equal. All images would then agree. This would put the nonzero difference $w_1-w_3$ in both $U$ and $U^\perp$. Hence some consecutive pair is independent modulo $U$. Its exterior product with all the $d_i$ is nonzero. Expand just the binary differences to obtain a realization with independent incidence columns. The outerplanar argument in Proposition 1 applies. $\square$

# Why the squared-degree argument cannot settle the full conjecture by itself

There are nonzero signed, deletion-balanced families supported entirely on **nonouterplanar** graphs with the same adjacent-edge-pair count. Here the signs can involve many graph types. This shows exactly where the two-type hypothesis is needed in trying to extend the proof.

To see this, take $n$ sufficiently large and $m=2n$. Every simple graph on $n$ vertices with $m$ edges exceeds the outerplanar edge bound $2n-3$. Select a uniform $m$-edge subset of the $N=\binom n2$ labels. Let $W$ count its adjacent pairs and write $p=m/N$. There are $N(n-2)$ possible adjacent pairs. Indicators for two pairs sharing no edge have nonpositive covariance by sampling without replacement. For distinct pairs sharing an edge their joint probability is at most $p^3$; each edge belongs to $2(n-2)$ pairs. It follows that
$$
 \operatorname{Var} W\le N(n-2)p^2+4N(n-2)^2p^3=O(n).
$$
By Chebyshev's inequality, some one value of $W$ occurs on at least a constant times $\binom Nm/\sqrt n$ graphs. The number of possible labeled cards is just $\binom N{m-1}=O(\binom Nm/n)$. For large $n$ there are more columns than rows in the edge-deletion incidence matrix restricted to this one value of $W$. Its rational kernel therefore contains a nonzero vector. Clearing denominators gives the claimed signed family. Every column has sum $m$, so this relation uses both signs.

This argument yields no pair of individual isomorphism types with equal decks. It demonstrates that neither signed balance nor constancy of the degree norm can substitute for that restriction.

# Checks and sources

The accompanying script enumerates disjoint pairs of edge labels and compares all realizations up to all vertex permutations. On four vertices it finds the triangle/claw construction exactly once among the 15 pairings. On five vertices it tests 4,725 systems with four pairs and 945 with five pairs. None gives two distinct parity types. These computations check examples; the exterior-product proof covers all sizes.

1. Maxine E. Calle and Julian J. Gould, [A combinatorial K-theory perspective on the Edge Reconstruction Conjecture in graph theory](https://arxiv.org/abs/2402.14986). The introduction states the edge-deck problem and the implication from vertex to edge reconstruction.
2. William B. Giles, [The reconstruction of outerplanar graphs](https://doi.org/10.1016/0095-8956(74)90066-5), *Journal of Combinatorial Theory, Series B* 16 (1974), 215–226.
3. J. A. Bondy, *A graph reconstructor’s manual*, in *Surveys in Combinatorics, 1991*, 221–252.
4. E. Ghorbani, S. Kamali, G. B. Khosrovshahi and D. S. Krotov, [On the volumes and affine types of trades](https://arxiv.org/abs/1810.02296), *Electronic Journal of Combinatorics* 27 (2020). See the introduction and Lemma 12 for the volume gap.
