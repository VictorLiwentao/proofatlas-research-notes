---
title: "An effective type-class reduction for Shannon capacity"
subtitle: "Research note on ProofAtlas 294"
date: "December 2026"
geometry: margin=1in
fontsize: 11pt
---

# The question

For a nonempty simple graph $G$, write $\Theta(G)=\sup_{N\ge1}\alpha(G^{\boxtimes N})^{1/N}$. The input to #294 is the exact adjacency matrix and a precision; the task is to output a rational approximation with that guaranteed accuracy. Finite independent sets give arbitrarily good lower bounds. The missing ingredient is an effective test that a proposed upper bound is accurate. Noncomputability statements for channels given by names for real transition probabilities address a different input model [1].

# A quantitative reduction to permutation groups

Let $d=|V(G)|$ and $n>d$. For each vector $b$ of $d$ nonnegative integers summing to $n$, let $T_b$ be the words with exactly $b_i$ copies of symbol $i$ and $H_b=G^{\boxtimes n}[T_b]$. Write $M_n=\max_b \Theta(H_b)$. Then
$$
 M_n^{1/n}\ \le\ \Theta(G)\ \le\
 \left((n+1)^d M_n\right)^{1/(n-d)}. \tag{1}
$$
In particular the difference between the logarithms of the displayed bounds is at most
$$ \frac{d(\log(n+1)+\log d)}{n-d}. $$

**Proof.** The lower bound follows by concatenating independent codes of $H_b$; also $M_n\le d^n$. For the upper bound take a largest independent code of length $N$. Partition it by its word histograms and retain a class $C$ of at least $\alpha(G^{\boxtimes N})/(N+1)^d$ words. Let $q_i$ be that class's symbol frequencies. Choose $b_i\ge\lceil(n-d)q_i\rceil$ with sum $n$; the ceilings sum to at most $n$. Put $k=\lceil N/(n-d)\rceil$. Append to each word the same suffix with $kb_i-Nq_i$ copies of $i$. The padded code remains independent and lies in $T_{kb}$.

Permuting its $nk$ positions uniformly sends each padded word uniformly into $T_{kb}$. Its probability of landing in $T_b^k$ is $|T_b|^k/|T_{kb}|$. With $P=b/n$ and entropy $H(P)$, the elementary multinomial type bounds are
$$
 |T_b|\ge e^{nH(P)}/(n+1)^d,\qquad |T_{kb}|\le e^{nkH(P)} .
$$
For the first bound, $b$ is a mode of the multinomial law with probabilities $P$, and there are at most $(n+1)^d$ types; the second follows by bounding one type's probability by one. Thus some permutation puts at least $|C|/(n+1)^{dk}$ members in $T_b^k$. They form an independent code in $H_b^{\boxtimes k}$, of size at most $M_n^k$. Take $N$-th roots and let $N\to\infty$, using supermultiplicativity of the independence numbers. This proves (1) and its logarithmic estimate.

**Cayley realization.** Fix $w\in T_b$. On the symmetric group $S_n$, declare $\pi,\sigma$ confusable when $\pi w,\sigma w$ are equal or adjacent in $H_b$, and remove loops to obtain a simple graph $K_b$. Confusability depends only on $\pi^{-1}\sigma$, so this is a Cayley graph. Its adjacency is completely specified by the input graph and the multiplicities. The orbit map is onto $T_b$. An independent code in any power of $K_b$ maps injectively to an independent code in the corresponding power of $H_b$. Conversely a choice of one representative per word lifts every independent code. Consequently both graphs have exactly the same independence numbers in all strong powers.

**Computability consequence.** It suffices to have a uniform algorithm on these Cayley graphs that returns a positive rational $U_b$ satisfying $\Theta(K_b)\le U_b\le 2\Theta(K_b)$. Let $U=\max_b U_b$. Then $(U/2)^{1/n}$ and $((n+1)^dU)^{1/(n-d)}$ bracket the answer. Their logarithmic gap is at most the bound following (1) plus $\log(2)/(n-d)$, since $U\le 2d^n$. The lower endpoint is at most $d$, so an explicitly small enough logarithmic gap gives any desired additive accuracy; approximate the endpoints with outward rational rounding. Conversely an algorithm for #294 gives a factor-two upper approximation for any nonempty graph by additive approximation since $\Theta\ge1$. This proves equivalence. The factor-two algorithm itself is unknown here. Each call concerns a graph on $n!$ vertices; computational efficiency is not required for #294.

Type classes, probabilistic refinements, and averaging over transitive graphs are established methods [2–4]. The quantitative estimate above is given directly to specify an effective stopping rule *conditional on* the coarse oracle. No priority claim is made.

# An obstruction to two possible shortcuts

First, computing Lovász theta on the permutation graphs need not supply a factor-two oracle. If $\vartheta(G)>\Theta(G)$, some type graph has $\vartheta(H_b)\ge \vartheta(G)^n/(n+1)^d$. Indeed $G^{\boxtimes n}$ maps by the identity into the disjoint union of its type classes in the cohomomorphism order: removing cross-type edges preserves nonedges. Use monotonicity of theta in that order, its additivity on disjoint unions, and multiplicativity on strong products. Every $\Theta(H_b)\le\Theta(G)^n$. The ratio is therefore exponential in $n$ up to a polynomial factor. The same theta values hold on the clique blowups $K_b$ by cohomomorphisms in both directions. Graphs with a strict gap are classical [5].

Second, even imposing exact uniformity of the codeword on every small subset of coordinates can preserve capacity. The following construction explains why these local tests alone cannot furnish the missing global upper bound.

**Proposition.** Fix a finite noncomplete Cayley graph $K$ with group $\Gamma$, $D=|\Gamma|$. For any independent length-$N$ code $C$ and any positive integer $t=t(N)=o(N)$, for sufficiently large $N$ there is an independent code of length $N+o(N)$, size at least $|C|$, whose uniform random codeword is exactly uniform on $\Gamma^j$ on every choice of $j\le t$ coordinates, headers included.

**Proof.** Identify the alphabet, as a set, with $\prod_{i=1}^s\mathbb F_{q_i}$ using the prime-power factors of $D$. No compatibility with the group law is required. Let
$$ B=\sum_{j=0}^t\binom{2N}{j}D^j,\qquad r=\lceil\log_2(8s B)\rceil . $$
Then $r=O(t\log(2eN/t)+t\log D+\log N)=o(N)$. A seed is a tuple of vectors in $\mathbb F_{q_i}^r$, so there are $D^r$ seeds. For each coordinate and field independently choose a uniform column vector in $\mathbb F_{q_i}^r$. A coordinate value is obtained by taking the seed's dot product with each field's column, then identifying the resulting tuple with $\Gamma$.

For at most $2N$ columns, the probability of any nontrivial linear dependence on at most $t$ columns in any single field is at most $s B 2^{-r}\le1/8$. Indeed a fixed nonzero combination vanishes with probability $q_i^{-r}$. With all such dependencies absent, a uniform seed gives independent uniform alphabet values at any $j\le t$ positions.

Use $N$ data coordinates and $L$ additional header coordinates. Independently permute the $D$ output symbols uniformly at each header position. Two different fixed seeds differ in some field component. Before permutation their header symbols are distinct with probability at least $1/2$ at each position. Conditional on distinctness, the permutation turns them into a uniform ordered distinct pair. Let $p>0$ be the fraction of such pairs that are nonadjacent in $K$. The probability any fixed seed pair is confusable throughout the header is at most $(1-p/2)^L$. Take $L$ large enough that $D^{2r}(1-p/2)^L<1/4$. This requires only $L=O_K(r)=o(N)$, so $N+L\le2N$ for large $N$. A union bound makes both desired properties hold for one choice of arrays and permutations.

For each seed, left-translate each coordinate of every word of $C$ by that seed's data symbol, and append its header. Within a seed this preserves independence; different seeds are distinguished by the header. The union has exactly $D^r|C|$ words. A uniform codeword thus has an independent uniform seed and uniform base word. Conditional on the base word, the data-coordinate translations and the header permutations are bijections of the uniformly distributed symbols on any selected $j\le t$ coordinates. This gives the claimed exact projection law. The finite choices in the proof can also be found by exhaustive search.

The proposition addresses marginals of one random codeword. It leaves open upper certificates involving relations among codewords or a global constraint on a code.

# References

1. H. Boche and C. Deppe, [Computability of the zero-error capacity of noisy channels](https://arxiv.org/abs/2010.06873).
2. P. Vrana, [Probabilistic refinement of the asymptotic spectrum of graphs](https://arxiv.org/abs/1903.01857).
3. [The asymptotic spectrum distance, graph limits, and the Shannon capacity](https://arxiv.org/abs/2404.16763), particularly its transitive-subgraph bounds.
4. A. Luchnikov, J. Wittebol and J. Zuiddam, [Universality of asymptotic graph homomorphism](https://arxiv.org/abs/2512.05357), Section 5. Universality of an order alone does not supply an effective reduction from an undecidable language.
5. W. Haemers, [On some problems of Lovász concerning the Shannon capacity of a graph](https://doi.org/10.1109/TIT.1979.1056027), 1979.
