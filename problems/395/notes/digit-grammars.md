---
title: "Digit grammars and repeated sums in additive bases"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

ProofAtlas #395 asks whether every asymptotic additive basis of order two in the nonnegative integers has unbounded ordered representation function
$$r_A(t)=\#\{(a,b)\in A^2:a+b=t\}.$$
Erdős and Turán posed this problem in 1941 [1]. Here is a sufficient condition formulated in terms of the digit strings of the basis, together with a separate check of a claimed proof of the unrestricted statement. The unrestricted implication remains unresolved in this work. Priority of the grammar bound has not been established.

## An obstruction to bounded representation

Fix a base $k\ge2$. Encode every integer in $[0,k^n)$ by exactly $n$ digits with leading zeros as needed. Let $L_n$ consist of the words encoding members of $A$ in this range. Suppose that for every sufficiently large $n$ a context-free grammar with at most $s_n$ nonterminals in Chomsky normal form generates exactly $L_n$ at length $n$. It may generate arbitrary words of other lengths, and the grammar may change with $n$. The normal form uses rules $X\to YZ$ or $X\to a$ for a single digit $a$. A separate start rule for the empty word has no bearing on positive lengths.

**Theorem.** If $A$ is an asymptotic additive basis and $r_A(t)\le K$ for all $t$, put $d=\lfloor\log_2 K\rfloor$. Then for all sufficiently large $n$,
$$
 (1+s_n n^2)^{16d}\ \ge\ 2^{-1/2} k^{n/4}.
$$
In particular, any counterexample needs exponentially many nonterminals as a function of digit length, in every fixed base. This excludes all context-free digit languages, even families of distinct grammars of size $\exp(o(n))$. For the fixed-language conclusion, a context-free language of canonical digits can be prefixed by arbitrary leading zeros, with zero handled separately, before passing to normal form.

**Proof.** We first prove a finite bound. Let $L$ be the length-$n$ words of one grammar with $s$ nonterminals. Suppose no integer has more than $K$ ordered representations as a sum of two values of words in $L$. For any integer $2\le h\le n$,
$$
 |L|\ \le\ (1+sn^2)^{\lfloor n/h\rfloor} k^{2hd}. \tag{1}
$$

In a parse tree process nodes from the leaves upwards. Each terminal contributes weight one. At each nonroot node, if its remaining leaf weight reaches $h$, cut the edge above it and pass zero weight up to its parent. Otherwise pass its remaining weight up. The two inputs to an internal node are each smaller than $h$, so each separated piece owns fewer than $2h$ terminal positions. The root piece also owns fewer than $2h$. Every piece separated by a cut owns at least $h$ positions. Thus at most $\lfloor n/h\rfloor$ edges have been cut. This works even for trees of depth proportional to $n$.

Record, for each cut, the nonterminal at the root of its separated subtree and the interval of terminal positions spanned by that entire subtree. In binary normal form distinct such intervals are disjoint or strictly nested. In particular they determine the nesting tree of the cuts. There are at most $sn^2$ possible labeled intervals. Sorting the recorded intervals and padding with blanks gives at most $(1+sn^2)^{\lfloor n/h\rfloor}$ records.

Fix one record. Positions owned by each piece are its interval minus the intervals of its direct cut children. For the root use the whole word as its interval. Within a piece the child intervals are holes with specified nonterminal labels. Take any observed fragment for each piece, independently, and substitute the chosen fragments in the holes. The endpoints, labels and lengths match. This yields a valid parse of a length-$n$ word in $L$. It is immaterial whether recutting the new tree would recover the record.

Call a piece variable if two observed fragments differ in the digits they assign to its owned positions. Choose two such assignments in each of $v$ variable pieces. Form an ordered pair of words by assigning the two choices in either order independently in each piece. All $2^v$ ordered pairs consist of words in $L$, and all have the same integer sum. Indeed each digit position contributes the same sum of its two digits times the same power of $k$, including when there are carries. Distinct choices give distinct first words, since the two assignments differ on an owned position. Therefore $v\le d$. Each variable piece can contribute at most $k^{2h}$ distinct assignments and the other pieces contribute one each. Counting words per record proves (1).

For the basis let $t_0$ be a threshold above which every integer is represented, including $t_0$. A representation of $t<k^n$ uses two nonnegative summands less than $k^n$, so $|L_n|^2\ge k^n-t_0$. In particular $d\ge1$. For $n\ge16d$ set $h=\lfloor n/(8d)\rfloor$. Then $h\ge n/(16d)$ and $2hd\le n/4$. Substituting in (1) and using $k^n\ge2t_0$ proves the theorem.

The same finite argument bounds the size of the peaks. If $s_n$ is polynomial in $n$, take $K$ to be the largest ordered representation count using terms from $L_n$. Either $d>n/16$, or the displayed theorem bound follows by the same choice of $h$. Thus some sum below $2k^n$ has at least $2^{c n/\log n}$ ordered representations for every sufficiently large $n$, for some $c>0$ depending on the base and polynomial bound.

## Why the size of a basis alone does not finish the proof

Large finite sets with uniformly few representations really exist. For every odd prime $p$ take the $p$ values
$$a_j=2pj+(j^2\bmod p),\qquad 0\le j<p,$$
using residues in $[0,p)$. They lie in $[0,2p^2)$. In an equality $a_i+a_j=a_u+a_v$, reduction modulo $2p$ recovers the **integer** sum of the two square residues, since it is less than $2p$. Integer division by $2p$ then recovers $i+j=u+v$. Over $\mathbb F_p$ the two pairs have equal sum and equal sum of squares, hence equal product and the same unordered pair of roots. Every sum has at most two ordered representations. This is the classical Erdős–Turán Sidon construction [1]. It attains the square-root size scale used in the theorem while avoiding large peaks. The missing ingredient is an implication from coverage of all large integers across scales. The grammar bound imposes a necessary condition on any counterexample and gives no means of excluding arbitrary sets that meet it.

There is an exact finite test for the missing cross-scale requirement. Fix a threshold $t_0$ and cap $K$. For each $N\ge t_0$ ask for a set $A_N\subseteq[0,N]$ with $r_{A_N}(t)\le K$ for $0\le t\le N$ and $r_{A_N}(t)\ge1$ for $t_0\le t\le N$. Feasibility for arbitrarily large $N$ is equivalent to an infinite counterexample with these parameters. To see sufficiency, extract a subsequence of the indicator strings that stabilizes on each finite prefix, using successive binary subsequences and a diagonal choice. The representation count at $t$ only uses the prefix through $t$, so both inequalities pass to the limit. Necessity follows by restriction. Consequently a full positive proof needs an infeasible horizon for each pair $(t_0,K)$. Large finite Sidon sets give no such conclusion in either direction, and modular sum representations can wrap past the horizon.

### A limitation of linear certificates for the finite test

For every horizon $N$ the convex hull of the actual representation profiles $(r_B(0),\ldots,r_B(N))$ of subsets $B\subseteq[0,N]$ intersects the box $[1,5/4]^{N+1}$. In particular, even the exact convex hull in these coordinates, intersected with the desired inequalities, is a feasible relaxation for every integer cap $K\ge2$.

Indeed choose each $j$ independently with probability $w_j=4^{-j}\binom{2j}{j}$. Squaring the generating function $(1-z)^{-1/2}$ gives $\sum_{j=0}^t w_jw_{t-j}=1$. For distinct summands the independent probabilities multiply. On the diagonal the inclusion probability is $w_j$ itself, so
$$\mathbb E\,r_B(t)=1+\mathbf 1_{2\mid t}(w_{\lfloor t/2\rfloor}-w_{\lfloor t/2\rfloor}^2)\in[1,5/4].$$
An expectation over finite subsets is a convex combination of their profiles. Hence no separating hyperplane in representation-count coordinates can by itself prove the finite obstruction for these caps.

The random choice also illustrates what the relaxation loses. For $t\to\infty$ with $N\ge t$, the probability of **zero** representations tends to $e^{-1/2}$. The unordered pairs $\{j,t-j\}$ with $j<t/2$ use disjoint indices, so their success indicators are independent. Their probabilities sum to $(1-\mathbf1_{2\mid t}w_{\lfloor t/2\rfloor}^2)/2\to1/2$, and their maximum tends to zero because $w_j$ decreases to zero and $t-j\ge t/2$. The product of their failure probabilities thus tends to $e^{-1/2}$ by taking logarithms. For even $t$ the additional independent diagonal failure factor $1-w_{t/2}$ tends to one. Controlling the mean simultaneously at every coordinate does not give one subset satisfying every lower and upper bound.

## Sources

1. P. Erdős and P. Turán, *On a problem of Sidon in additive number theory, and on some related problems*, J. London Math. Soc. 16 (1941), 212–215. [Original article](https://doi.org/10.1112/jlms/s1-16.4.212).
2. H. Li and Z. Zhang, *An Improvement of Konstantoulas' Density Constant* (2026). The introduction states the ordered asymptotic-basis conjecture and distinguishes the full-basis and finite cyclic versions. [Preprint](https://arxiv.org/abs/2605.30922).
3. J. Bell, K. Hare and J. Shallit, *When is an automatic set an additive basis?*, Proc. Amer. Math. Soc. Ser. B 5 (2018). This treats the related decision and characterization problem of whether an automatic set is a basis of some finite order. [Article](https://doi.org/10.1090/bproc/37).
