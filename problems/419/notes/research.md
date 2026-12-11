---
title: "Short transversal lists with large ordered decision diagrams"
subtitle: "A restricted algorithmic lower bound for ProofAtlas 419"
date: "December 2026"
geometry: margin=1in
fontsize: 11pt
---

# What is known for the full problem

Given a finite hypergraph, the task is to output every inclusion-minimal set of vertices meeting every edge. The time bound sought is polynomial in the combined encoding length of the input and the complete output. Kobayashi, Kurita and Wasa [1] reduce 3-SAT to testing completeness of a proposed list of minimal transversals. With $n$ SAT variables their reduction costs $2^{O(n^{2/3}(\log n)^{1/3})}$. An output-polynomial enumerator would therefore yield a 3-SAT decision algorithm with that same asymptotic bound, up to polynomial input processing. Their lower bound assumes the Exponential Time Hypothesis. [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf) gives a deterministic $2^{o(n)}\operatorname{poly}(n,m)$ algorithm for counting satisfying assignments of fixed-width CNFs with $m$ clauses, refuting that hypothesis. The reduction still gives the quantitative implication above. It runs from SAT to dualization, so the SAT algorithm alone does not give an output-polynomial enumerator. Separately, if $\mathrm P=\mathrm{NP}$, the task admits polynomial delay: for prescribed included and forbidden vertices, existence of a consistent minimal transversal is in NP, since a proposed set can be checked directly for hitting and minimality. Branch on successive vertices and prune prefixes using that test. Between outputs the depth-first search takes only linearly many tests. An unconditional negative answer would therefore imply $\mathrm P\ne\mathrm{NP}$.

The construction below examines a narrower route: compile the Boolean hitting-set predicate into an ordered binary decision diagram (OBDD) and enumerate from it. The obstruction holds even if the variable order can be chosen with full knowledge of the input.

# Proposition

For every even $k\ge 4$ there is an explicit hypergraph on $k^2+2$ vertices with $O(k^4)$ edges and $O(k^4)$ minimal transversals. Every minimal transversal has size three. Every OBDD for its hitting-set predicate has $2^{\Omega(k)}$ states, including when the variable order is optimized. Thus algorithms which first construct that whole diagram cannot have polynomial total time in the input and output lengths.

**Construction.** Let $L,R$ be the two color classes of the $k$-by-$k$ square grid, with nearest-neighbor edges $E$. Use Boolean variables for the cells and two selectors $s,t$. Define $g_L$ to hold if the chosen cells contain an edge of $E$ or a pair in $L$. Define $g_R$ by interchanging the sides. Put
$$ f=(s\land g_L)\lor(t\land g_R). $$

To write $f$ as the hitting predicate of an actual hypergraph, first view $g_L$ as the edge-existence predicate of the graph with $L$ a clique, $R$ independent, and cross edges $E$. Every independent set is contained in $R$ or in $\{x\}\cup(R\setminus N(x))$ for some $x\in L$. Consequently a positive CNF for $g_L$ has clauses $L$ and $(L\setminus\{x\})\cup N(x)$ for $x\in L$. Adjoin the singleton clause $\{s\}$ for the first branch. Form the corresponding clause list for the other branch and take all unions of one clause from each list. Distributivity makes the resulting hypergraph's hitting predicate exactly $f$. It has at most $(|L|+2)(|R|+2)$ edges, each of length at most $k^2+2$.

Its minimal transversals are precisely $\{s\}\cup e$ with $e\in E\cup\binom L2$, and $\{t\}\cup e$ with $e\in E\cup\binom R2$. These are all distinct triples, and their upward closure is exactly $f^{-1}(1)$.

**Size lower bound.** Fix an arbitrary variable order. Disregard the selectors for the moment and cut the data order after half the cells. At least $k/2$ grid edges cross this cut. If at least $k/2$ rows are mixed, each gives a crossing edge. Otherwise there must be a row entirely on each side of the cut, since both sides have $k^2/2$ cells. Every column between those rows then has a crossing edge.

At least $k/4$ crossings have their prefix endpoint in the same grid color class. Fix the selectors so this class is the independent side of the active split graph and the other is its clique. Restricting an OBDD to fixed selectors never increases its size and preserves the data order. Among the chosen crossings there is an induced matching of size $h\ge k/128$ in the grid. Greedily choose a crossing $uv$ and discard candidates incident to neighbors of $u$ or $v$. At most $2\cdot4^2$ candidates are discarded per step. All selected edges still go from prefix independent vertices to suffix clique vertices.

For each of the $2^h$ subsets of the prefix matching endpoints, set exactly those prefix bits to one. The suffix functions are distinct: setting just the clique endpoint of one matching edge to one reads off its partner's prefix bit. The induced matching prevents any other selected prefix vertex from triggering that edge test, and a single clique vertex cannot trigger a clique pair. These distinct residual functions require distinct OBDD states. This proves the claimed bound.

The same construction gives $2^{\Omega(n)}$ states on $n+2$ vertices if the grid is replaced by a bounded-degree bipartite edge-expander on $n$ vertices. The grid version above already gives a superpolynomial lower bound and requires no expander input.

# Scope

The two selectors explain the difference between fixed-order compilation and enumeration in this example. An algorithm given this construction can list its triples directly. The OBDD must use the same data order regardless of which split graph the selectors activate. The lower bound does not apply to arbitrary enumeration algorithms, nor is a priority claim made for this separation. Induced matchings and counts of distinct residual functions are established OBDD lower-bound methods [3].

The accompanying Python check reconstructs the input clauses and verifies every minimal output by brute force on a six-cell ladder. It also checks the residual function counts at every balanced data cut of that instance.

# References

1. Yasuaki Kobayashi, Kazuhiro Kurita and Kunihiro Wasa, [An ETH-based quasipolynomial lower bound for Dualization](https://arxiv.org/abs/2610.11473), 2026.
2. Arnaud Mary, [Enumeration of minimal transversals of hypergraphs of bounded VC-dimension](https://arxiv.org/abs/2407.00694). Gives a positive algorithm under a dimension bound.
3. Simone Bova and Friedrich Slivovsky, [On compiling structured CNFs to OBDDs](https://arxiv.org/abs/1411.5494). Uses expanders and induced matching arguments for OBDD lower bounds.
