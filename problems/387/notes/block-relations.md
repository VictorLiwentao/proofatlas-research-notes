---
title: "Digit-block relations in the mixed Littlewood problem"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

For a prime $p$, put $D_p(x)=\inf_{q\ge1}q|q|_p\|qx\|$, where $\|\cdot\|$ is distance to the nearest integer. ProofAtlas #387 asks whether $D_p(x)=0$ for every real $x$ and every prime $p$. This is equivalent to the formulation with a limit inferior at infinity: for irrational $x$, no fixed denominator gives zero, and rational $x$ has arbitrarily large exact denominators. We obtain a sufficient condition from finite blocks of digits and identify words that avoid it. Priority of the condition has not been established.

### A quantitative criterion

Read the base-$p$ digits of the fractional part of $x$ from left to right, using the terminating expansion for terminating rationals. After skipping any $s\ge0$ digits, group the next digits into blocks of length $m\ge1$, each a digit in base $P=p^m$. Suppose **37 consecutive blocks** have integer values in $\{A,A+B,A+2B\}$ for integers $A$ and $B\ge0$. Then
$$D_p(x)\le \frac{169(2B+1)}{p^m}.$$
In particular $x$ satisfies the conjecture whenever such segments occur for unbounded $m$ with $B=o(p^m)$. The location, block length and progression may all vary. This includes 37-block segments identical except in their final digit, when the possible final digits are in a three-term arithmetic progression.

The same test can be used on integer multiples of $x$. Indeed $D_p(x)\le t|t|_pD_p(tx)$ for every positive integer $t$, by testing denominators divisible by $t$. Thus the approximation also succeeds for varying $t$ if the controlled blocks occur in $tx$ and $t|t|_p(2B+1)/p^m$ tends to zero.

### An exact finite word lemma

Write a block value as $A+B e$, $e\in\{0,1,2\}$. Every word of 36 such symbols has a factor $e_1\cdots e_{2n}$ and an integer vector $v=(v_0,\dots,v_{n-1})$ for which
$$
\sum_{j=0}^{n-1}v_j(e_{i+j+1}-e_{i+j})=0
\quad(1\le i\le n).
\tag{1}
$$
One may choose $v$ from the following list. In polynomial notation $V(t)=\sum_j v_j t^j$, write $S_d(t)=1+t+\cdots+t^d$. The list consists of
$$
\begin{gathered}
1,\ S_1,\ S_2,\ 1+t^2,\ S_3,\ 1+t^3,\ 1+t^4,\\
1+3t+3t^2+3t^3+t^4,\quad
2+3t+3t^2+3t^3+2t^4,\\
S_5,\quad (t-1)(t+1)^2(t^2+t+1),\quad 1+t^9 .
\end{gathered}
$$
Thus $n\le10$, $H=\sum_j|v_j|\le13$, and $V(t)>0$ for $t\ge2$. Equation (1) says that an $n$ by $n$ Hankel matrix of consecutive first differences has a kernel vector of controlled size.

Here is an exhaustive proof of the finite assertion. Begin with the empty word. At each step append each of the three letters to each survivor and discard the new word precisely when a suffix satisfies (1) for one of the listed vectors. Induction on length shows that the survivors are exactly the words with no qualifying factor. The accompanying integer-arithmetic checker finds two survivors at length 35 and zero at length 36. One of the two is $02012021012010201210201021012021020$. This computation checks a single finite combinatorial assertion, independent of $p$, $m$ and $x$.

For example, the square-free factor $210121$ has differences $-1,-1,1,1,-1$ and satisfies (1) with $V(t)=1+t^2$. The resulting denominator is $(P-1)(P^2+1)$. Repetition of an entire block word is unnecessary.

### Turning the relation into a rational approximation

Apply the lemma to the first 36 blocks. Move the start to the factor it finds, adding a multiple of $m$ to the number of skipped digits. Call the new number of skipped digits $s'$. At least one further constrained block follows the factor, so the first $2n+1$ digits $b_i$ of $y=\{p^{s'}x\}$ in base $P$ belong to the progression. Later digits need only satisfy $0\le b_i<P$.

Write $\delta_i=b_{i+1}-b_i$. The identity
$$(P-1)y=b_1+\sum_{i\ge1}\delta_i P^{-i}$$
removes the common offset $A$ from all the controlled differences. Upon multiplication by $V(P)$, the terms with nonnegative powers of $P$ are integers. The coefficient at $P^{-i}$ is $c_i=\sum_jv_j\delta_{i+j}$. By (1), $c_1,\dots,c_n$ vanish. The extra constrained block gives $|c_{n+1}|\le2BH$. All subsequent coefficients satisfy $|c_i|\le(P-1)H$. Summing the geometric tail therefore gives
$$\|(P-1)V(P)y\|\le H(2B+1)P^{-(n+1)}.$$
With $Q=(P-1)V(P)$ we have $1\le Q\le H P^n$. For the original real number, use $q=p^{s'}Q$. Then $q|q|_p=Q|Q|_p\le Q$ and $\|qx\|=\|Qy\|$. The stated bound follows. This tail estimate is the reason the sufficient condition asks for a 37th block.

### A different criterion for periodic templates over any digit alphabet

Suppose that for arbitrarily large periods $m$, the **whole** digit sequence is constant on each residue class modulo $m$ except possibly one. This also implies $D_p(x)=0$, with no restriction on the possible digits in the exceptional class. Here the proof uses the repetition mechanism of Blackman, Kristensen and Northey [2].

Intersect the exceptional progressions for finitely many templates. If the intersection is empty, the word is periodic with period the least common multiple. Otherwise there is at most one exceptional progression for that least common multiple. We may thus take strictly increasing periods $m_i\mid m_{i+1}$ with nested exceptional progressions. The sets of digits appearing infinitely often in those progressions decrease and eventually stabilize.

Read the digits on the $i$th exceptional progression as a new sequence. It has a periodic template of period $m_{i+1}/m_i\ge2$ with one exceptional class. The class immediately preceding that class carries a fixed digit $c$ infinitely often. By stabilization, $c$ occurs infinitely often in the exceptional class too. There are therefore two consecutive $i$th-level exceptional positions, $m_i$ apart in the original sequence, both carrying $c$. From just after the exceptional position before the pair to just before the position after the pair, the original word agrees with an $m_i$-periodic word for $3m_i-1$ digits. Choose the pair late enough that these positions exist. The shifted real is within $p^{-(3m_i-1)}$ of a rational with denominator $p^{m_i}-1$. As above the skipped digits do not increase the mixed product. The resulting upper bound is at most $p^{1-m_i}$, tending to zero.

### Why the local condition cannot finish the problem by itself

An abelian square is the concatenation of two nonempty words with the same multiset of letters. Keränen constructed an infinite word on four letters containing no abelian square [3]. Encode these letters by four different base-$p$ digits for any prime $p\ge5$. This word has no run of even **eight** equally long blocks using only three different block words. Indeed every word of length eight over three letters contains an abelian square, as the checker also verifies. An abelian square of block symbols expands to an abelian square of the original digits. This obstruction persists at zero symbolic entropy. Keränen's fixed point is generated by a substitution of constant length 85. A factor of length $n$ lies in at most two successive substituted letter blocks of length $85^k$, with $k$ least such that $85^k\ge n$. Choosing their two letters and the starting offset gives at most $16\cdot85^k$ factors, a linear bound. Thus neither the digit alphabet nor a zero-entropy assumption forces the 37-block hypothesis on the original expansion. This argument makes no assertion about the mixed approximation constant of Keränen's word.

To settle #387 by this direction would require another argument for words that evade the approximation patterns, or a real number with a positive lower bound against **every** integer denominator. Avoiding a family of patterns does not give such a bound.

### Sources

1. M. Einsiedler and D. Kleinbock, *Measure rigidity and p-adic Littlewood-type problems*. [Paper](https://arxiv.org/abs/math/0506514).
2. J. Blackman, S. Kristensen and M. J. Northey, *A note on the base-p expansions of putative counterexamples to the p-adic Littlewood conjecture*, Theorems 2.1 and 2.3 for the repetition and reduced-denominator criteria. [Paper](https://arxiv.org/abs/2306.09853).
3. V. Keränen, *Abelian squares are avoidable on 4 letters*, ICALP 1992. [Paper](https://doi.org/10.1007/3-540-55719-9_62).
4. D. Badziahin, V. Pavlenkov and E. Zorin, *Positive logarithmic Hausdorff measures of exceptional sets for the p-adic and t-adic Littlewood conjectures*, 2026. Its assertion about the real $p$-adic exceptional set assumes that it is nonempty. [Preprint](https://arxiv.org/abs/2608.22078).
