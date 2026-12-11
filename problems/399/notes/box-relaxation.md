---
title: "A limitation of local box-counting for trifferent codes"
subtitle: "Research note on ProofAtlas problem 399"
date: "December 11, 2026"
geometry: margin=1in
---

Let $T(n)$ be the largest size of a subset of the ternary cube in which every three different words have a coordinate where all three symbols occur. Problem 399 asks for the exact value of $\limsup_n n^{-1}\log_2 T(n)$. We examine a relaxation of the exact packing problem. The result describes the power of this relaxation and gives no construction of a trifferent code of the indicated size.

**The integer program.** Let $V=\{0,1,2\}^n$, $N=3^n$ and $B=2^n$. A mask specifies the binary box of words that avoid its symbol in every coordinate. Three words fit in a common box exactly when they have no rainbow coordinate. Thus maximize $\sum_{v\in V}x_v$ subject to $0\le x_v\le1$, integrality, and $\sum_{v\in Q}x_v\le2$ for all binary boxes $Q$. There are $N$ boxes and each word is in $B$ of them. Summing the inequalities gives $T(n)\le 2N/B$.

**Proposition.** For $r\ge0$ and $B+r\le N$, the Sherali–Adams relaxation of this formulation that multiplies starting inequalities by products of at most $r$ literals has objective value at least
$$
\frac{2N}{B+r}.
$$
Here literal means $x_v$ or $1-x_v$. Products are multilinearized using $x_v^2=x_v$. The claim concerns the specified starting inequalities, with cardinality as objective.

**Proof.** Write $K=B+r$. For each scope $U\subseteq V$ of size at most $K$, inject $U$ into a set of $K$ slots. Draw two distinct slots uniformly without replacement and mark the preimages that lie in $U$. These laws agree under restriction: the law on any chosen subcollection depends only on its size. In particular the moments for a singleton, a pair of distinct indices, and a tuple of three or more distinct indices are respectively $2/K$, $2/(K(K-1))$ and zero. The empty moment is one.

Assign these moments to the lifted variables. For every lifted box inequality, the entire box and the literals in its multiplier involve at most $B+r=K$ indices. The scope law marks at most two indices, so the original box inequality and the product of the literals are nonnegative on every outcome. Their expected product is exactly the linearized left-hand slack. The same check covers the variable bounds. The claimed objective is the sum of the singleton moments. This proof needs no joint law on all $N$ variables.

**Implication.** For $r=o(2^n)$ the hierarchy retains a $1-o(1)$ fraction of the box-counting bound. Even $r=2^{n+o(n)}$ cannot improve the exponential base $3/2$. Bhandari and Khetan prove $T(n)=O((3/2)^n/\sqrt n)$ using interactions between boxes. For the specified relaxation to reproduce that polynomial saving requires $r=\Omega(2^n\sqrt n)$. This is a lower bound on a relaxation parameter; the same authors obtain the saving directly by combinatorial counting.

**An additional pair-moment constraint.** Even imposing positive semidefiniteness on the moment matrix indexed by the constant and the individual variables does not improve the exponential rate of this approach for $r=2^{n+o(n)}$. Use a different scope law. For a scope of size $s\le K$, assign mass $p^2$ to each exact pair and $p-(s-1)p^2$ to each exact singleton, with $p=1/K$. Put the remaining mass $1-sp+\binom{s}{2}p^2$ on the empty set. All masses are nonnegative, and restriction preserves the singleton and pair moments $p,p^2$ and the vanishing higher moments. The same lifted inequalities follow. The covariance block after taking the Schur complement of the constant entry is $p(1-p)I$. The objective is $N/K$. Higher-order semidefinite constraints are outside this argument.

**Why the argument stops.** These distributions need only agree on common scopes. They cannot be glued into one probability distribution on actual codes with these moments when $2N/K>2$: all triple moments would vanish, so a joint law would almost surely select at most two words in all of $V$. Recovering a global construction from these data is therefore impossible. Nor do these bounds on a relaxation give an improved upper bound for actual codes.

**Sources.** The target appears in the [ProofAtlas list](https://www.proofatlas.ai/open-problems/). The box formulation and a stronger bound for actual codes are in Siddharth Bhandari and Abhishek Khetan, [Constructions and Upper Bounds for Trifferent Codes](https://arxiv.org/abs/2611.33212), especially Theorem 3.1. Their theorem and construction give exponential bases at most $1.5$ and at least $1.162579$, respectively. For the hierarchy see Hanif Sherali and Warren Adams, [A Hierarchy of Relaxations between the Continuous and Convex Hull Representations for Zero-One Programming Problems](https://doi.org/10.1137/0403036) (1990). No priority claim is made for the relaxation argument.
