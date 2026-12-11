---
title: "A two-coordinate formulation of Frankl’s union-closed sets conjecture"
author: "Wentao Li and GPT-6.2 Astra (OpenAI)"
date: "Research note · December 10, 2026"
geometry: margin=0.95in
fontsize: 11pt
colorlinks: true
---

Frankl's conjecture says that every finite union-closed family containing a nonempty set has an element in at least half of its members. We examine the full conjecture by splitting a family according to one element. We show that the relative weights of the two parts can be varied freely in a particular interval when searching for a counterexample. This gives an equivalent two-coordinate criterion. We exhibit a pair for which no single coordinate satisfies the criterion and use entropy to exclude a class of attempted counterexamples. The universal two-coordinate criterion remains unproved.

# Splitting at an element

Write $p_A(j)$ for the fraction of members of a finite nonempty family $A$ that contain $j$. All ground sets below are finite. Call $(A,B)$ a compatible pair if $A$ and $B$ are nonempty and union-closed and $a\cup b\in B$ for every $a\in A$, $b\in B$. For an element $i$ of a union-closed family, the two projections obtained by deleting $i$ from the members without and with $i$, respectively, form such a pair when both parts are nonempty. Conversely, any compatible pair gives a union-closed family by adjoining a fresh element to every member of $B$ and retaining $A$ as it is.

**Proposition 1.** Frankl's conjecture is equivalent to the following assertion. For every compatible pair with $a=|A|>b=|B|$, there is a probability distribution $w$ supported on at most two ground elements such that
$$
 \sum_j w_j p_A(j)\ \ge\ \tfrac12,
 \qquad
 \sum_j w_j\big(p_A(j)+p_B(j)\big)\ \ge\ 1. \tag{1}
$$

**Proof.** For $0\le t\le1/2$ put $f_j(t)=(1-t)p_A(j)+t p_B(j)$. Suppose some $t$ satisfies $\max_j f_j(t)<1/2$. By continuity we may take $0<t<1/2$. Take $k$ disjoint copies of the ground set. One layer consists of all $a^k$ tuples from $A^k$. The second consists of tuples from $B^k$, each with a fresh marker and one of $L$ distinct nested labels on additional fresh coordinates. A chain of $L$ subsets, including the empty label, suffices. The union of two second-layer members is in that layer, because the labels are nested. A mixed union remains in it by compatibility in each copy. First-layer unions stay in the first layer.

The proportion of second-layer members is $t_k=Lb^k/(a^k+Lb^k)$. Choose $L$ to be the nearest positive integer to $(a/b)^k t/(1-t)$. Since $a>b$, $t_k\to t$. Every original coordinate in any copy has frequency $f_j(t_k)$. The marker and all label coordinates have frequency at most $t_k$. For large $k$ these are all strictly below one half. The family contains a nonempty set and would disprove Frankl's conjecture.

In the other direction, suppose a counterexample already exists. Choose an element of its union and form the compatible pair from its two layers. Its frequency is $t=b/(a+b)<1/2$ and $a>b>0$. Every other coordinate has frequency $f_j(t)<1/2$. This proves equivalence with $\min_{0\le t\le1/2}\max_j f_j(t)\ge1/2$ for every admissible pair.

Finally, each $f_j$ is affine. The minimum of a weighted average of these lines on this interval is attained at an endpoint. Finite minimax for the game with columns $t=0,1/2$ converts the last inequality exactly to (1). To see the support bound, maximize a variable $z$ subject to $\sum w_j=1$, $w_j\ge0$ and the two endpoint payoffs being at least $z$. At an optimal vertex with $s$ positive weights there are $s+1$ remaining variables including $z$ and at most three independent tight equations. Thus $s\le2$. $\square$

The weights can depend on the entire pair. They certify that some coordinate is frequent for each mixture. The particular frequent coordinate may change with the mixture.

# Why one coordinate does not suffice

We give a compatible pair with $a>b$ for which no $j$ has both $p_A(j)\ge1/2$ and $p_A(j)+p_B(j)\ge1$.

First construct a block with three ordinary points $S=\{1,2,3\}$ and three tag points $T=\{t_1,t_2,t_3\}$. Define $D$ by its tag traces. At trace $T\setminus\{t_i\}$ the allowed ordinary parts are $2^{S\setminus\{i\}}\cup\{S\}$, five possibilities. At trace $T$ all eight ordinary parts are allowed. Within a layer unions are allowed, and unions from distinct lower layers land in the full-tag layer. Thus $D$ is union-closed and stable under adjoining $S$. Each ordinary point occurs in $1+3+3+4=11$ of its 23 sets. Each tag occurs in 18.

Take five disjoint blocks $(S_i,T_i)$ of this type and a further set $P$ of 18 labels. Let $A$ contain the empty set and, for every nonempty $I\subseteq[5]$, all sets $(\bigcup_{i\in I}S_i)\cup Q$, $Q\subseteq P$. Let $B$ consist of independent choices of a member of $D$ in each block, together with all of $P$. These are union-closed. Every member of $A$ adds only whole ordinary blocks and labels already present in $B$, so the pair is compatible. The following are exact counts.

| Coordinate | Frequency in $A$, with $a=1+31\cdot2^{18}=8{,}126{,}465$ | Frequency in $B$, with $b=23^5=6{,}436{,}343$ |
|:---|:---:|:---:|
| Ordinary point | $16\cdot2^{18}/a$ | $11/23$ |
| Block tag | $0$ | $18/23$ |
| Further label | $31\cdot2^{17}/a$ | $1$ |

Only ordinary points reach half in $A$. Their two frequencies sum to $185860107/186908695<1$. This excludes every one-coordinate certificate. Giving equal weight to one ordinary point and one further label satisfies both inequalities in (1). Thus this family distinguishes the two-coordinate criterion from its one-coordinate strengthening. It satisfies Frankl's conjecture at the displayed split.

The construction also explains why the size condition in Proposition 1 matters. Take $A=\{\varnothing,S\}$ and $B=D$ for a single block. Ordinary points have frequencies $1/2$ and $11/23$, and tag points have frequencies $0$ and $18/23$. All mixed frequencies are below half for $0<t<1/2$, but now $|A|=2<23=|B|$. The interpolation argument cannot use this pair to construct a counterexample.

# Can the surplus be removed?

In the example, the additional labels in $B$ compensate for the decrease on ordinary points. A way to try to defeat this compensation is to allow labels in fewer members of $A$. There is an entropy obstruction to this whole construction.

**Proposition 2.** Take $k$ nonempty, disjoint ordinary blocks $S_i$. Let $U\subseteq2^{[k]}$ be increasing under inclusion. Start $A$ with every union of whole blocks. At each block choice in $U$ allow all $R=2^{|P|}$ subsets of a nonempty, disjoint label set $P$. Outside $U$ allow only the empty label. Let $B$ be any nonempty family on this ground set, possibly with further points, stable under adjoining any whole block and containing all of $P$ in every member. If $|A|>|B|$, every mixture $0\le t\le1/2$ has a coordinate of frequency at least $1/2$.

**Proof.** Put $d=2^k-|U|$, $a=2^k+(R-1)|U|$ and let $\Delta_i$ count cube edges in direction $i$ crossing from outside $U$ into $U$. If $d=0$ each label is already at least half in both layers. If $U$ is empty, labels are absent from $A$; the argument below still applies. For an ordinary point in $S_i$ its imbalance $2p_A-1$ is $(R-1)\Delta_i/a$. For a label it is $-d/a$. These formulas follow by pairing the two endpoints of each edge in direction $i$.

Suppose all mixed frequencies were below half. Then $t>0$. Set $s=t/(1-t)$. Rarity of the labels implies $s<d/a$. With $Y$ uniform in $B$ write $q_i=\Pr(S_i\subseteq Y)>0$. Since $q_i$ is at most the frequency of each point of $S_i$, rarity of the ordinary points implies
$$
 1-2q_i>\frac{(R-1)\Delta_i}{as}\ \ge\ \frac{(R-1)\Delta_i}{d}.
$$
When the part of $Y$ outside $S_i$ is fixed, the conditional distribution is uniform on its fibre. That fibre contains exactly one member with the full block because adjoining the block is allowed. Its conditional entropy, in nats, is therefore the negative logarithm of the conditional full-block probability. Jensen gives $H(Y_{S_i}\mid Y_{\bar S_i})\ge-\log q_i$. By disjointness and the entropy chain rule the sum of these conditional entropies is at most $H(Y)=\log |B|$.

The ordinary edge boundary satisfies $\sum_i\Delta_i\ge 2|U|d/2^k$. Indeed, for the indicator of $U$ under the uniform cube, variance tensorization bounds its variance by the sum of the one-bit conditional variances, which equals $\sum_i\Delta_i/(2\cdot2^k)$. Hence, using $-\log x\ge1-x$,
$$
 \log(|B|/2^k)\ge\sum_i -\log(2q_i)
 > (R-1)\sum_i\Delta_i/d\ \ge\ 2(R-1)|U|/2^k
 \ \ge\ \log(a/2^k).
$$
This contradicts $a>|B|$. $\square$

The argument uses disjoint blocks to sum conditional entropies. Proposition 1 permits arbitrary compatible pairs, where the sets one can adjoin overlap. The missing step is proving (1) for all those pairs or constructing one that violates it. No priority claim is made for the reformulation or the auxiliary results.

# Sources

- J. Gilmer, [“A constant lower bound for the union-closed sets conjecture”](https://arxiv.org/abs/2211.09055), 2022. This gives the first dimension-independent constant by analyzing the entropy of a union.
- B. Poonen, [“Union-closed families”](https://doi.org/10.1016/0097-3165(92)90068-6), *Journal of Combinatorial Theory, Series A* **59** (1992), 253–268. Weighted certificates for union-closed families have a substantial prior literature.
- S. Costa and A. Sadhu, [“Beyond Liu’s 0.382709 threshold for the union-closed sets conjecture”](https://arxiv.org/abs/2610.02295), 2026 preprint. Reports the lower bound $0.3828852549667978$.
- A. Astronage, [“A strict 38.50905% frequency bound for union-closed families”](https://hexagonmath.org/2612.00374), December 2026 preprint. Its abstract reports the bound $0.3850905$ and a Lean proof of the family-wise statement. This note does not use that result.
