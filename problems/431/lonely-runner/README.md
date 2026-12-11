# A prime-square test for the lonely runner conjecture

The full conjecture remains unresolved in this investigation. For an odd prime number of total runners, I derived a graph lemma that gives a common witness for an unlimited family of relative speed sets. I also found an infinite family showing exactly where one natural extension of this proof fails. I have not established priority for the lemma or the construction.

## Setting and literature

Write $V$ for the $n$ distinct positive integer speeds relative to a stationary runner and $\|x\|$ for the distance to the nearest integer. The conjecture asks whether $\operatorname{ML}(V)=\max_t\min_{v\in V}\|vt\|\ge 1/(n+1)$ for every $V$. The standard reduction to integer speeds suffices for the full conjecture. Wills studied the problem in simultaneous approximation, and Cusick formulated its view-obstruction version. Perarnau and Serra trace its history, including Wills’s 1965 thesis. [Wills (1968)](https://doi.org/10.1007/BF01362551) · [Cusick (1973)](https://doi.org/10.1007/BF01832623) · [Historical survey](https://arxiv.org/abs/2409.20160)

Barajas and Serra used prime filtering to prove the seven-runner case. Allikvere subsequently reported a proof through fifteen total runners using product bounds and modular covering computations. Hu and Jing reported the unrestricted lower bound $(1+c)/(2n)$ for an absolute $c>0$. These are different restrictions on the general problem. A finite checking bound also exists for each fixed dimension. [Barajas and Serra](https://arxiv.org/abs/0710.4495) · [Allikvere](https://arxiv.org/abs/2609.02604) · [Hu and Jing](https://arxiv.org/abs/2610.23790) · [Malikiosis, Santos and Schymura](https://arxiv.org/abs/2411.06903)

## A triangle-free graph of blocking speeds

Fix an odd prime $p$, set $D=p^2$ and use the times $k/D$ with $p\nmid k$. Identify $k$ with $-k$. A speed *blocks* a time when its distance is **strictly less** than $1/p$. The $p$ baseline speeds are $b_j=1+jp$ for $j\in\mathbb F_p$.

Each time corresponds to an edge of the complete graph on the $p$ baseline indices. Indeed, if $k=a+hp$ with $1\le a<p$, the two baseline speeds blocking it are the unique $i,j$ with $h+ai=0$ and $h+aj=-1$ modulo $p$. Their residues $b_i k$ and $b_j k$ modulo $D$ are $a$ and $a-p$. Conversely the oriented pair $i,j$ determines $a=(i-j)^{-1}\bmod p$ in $[1,p-1]$ and $k=a(1-ip)\bmod D$. Reversing the edge negates $k$.

**Lemma.** For every speed $v$ prime to $p$, the edges whose times are blocked by $v$ form a triangle-free graph.

**Proof.** Suppose a blocked triangle has cyclic vertices $x_1,x_2,x_3$. Orient the edges cyclically and let $k_i$ represent edge $x_i x_{i+1}$ in that orientation. Choose $0<A_i<p$ with

$$
b_{x_i}k_i\equiv A_i,\qquad b_{x_{i+1}}k_i\equiv A_i-p\pmod{D}.
$$

Let $R_i$ be the signed residue of $vk_i$ with $0<|R_i|<p$. At the common vertex $x_i$, the two expressions for $v b_{x_i} k_i k_{i-1}$ give

$$
D_i=A_iR_{i-1}+(p-A_{i-1})R_i\equiv0\pmod{p^2}.
$$

Reversing the cycle changes all signs of the $R_i$. If all have the same sign, take them positive. Then each $D_i$ is positive, so their sum is at least $3p^2$. But

$$
\sum_i D_i=\sum_i R_i(A_{i+1}+p-A_{i-1})<p(3p).
$$

Otherwise reverse and relabel so $R_1,R_2>0$ and $R_3<0$. The terms of $D_1$ have opposite signs and individual magnitudes below $p^2$, so $D_1=0$. The same holds for $D_3$. These equations give

$$
A_1/R_1=(p-A_3)/|R_3|,\qquad
(p-A_2)/R_2=A_3/|R_3|.
$$

Substitute them into $D_2$ to obtain

$$
0<D_2=p(R_1+R_2-R_1R_2/|R_3|)
 <p(R_1+R_2-R_1R_2/p)<p^2.
$$

The final inequality follows from $(p-R_1)(p-R_2)>0$. This contradicts divisibility by $p^2$ and proves the lemma.

**Consequence for any odd prime $p$.** Let $V$ contain $p-1$ speeds, none divisible by $p^2$. Suppose that, except for at most one speed, each speed prime to $p$ is congruent to $a$ or $-a$ modulo $p$ for a common nonzero $a$. Then some $k/p^2$ is a lonely time at threshold $1/p$.

If there are no multiples of $p$, take $k=p$. Otherwise the speeds divisible by $p$ are automatically safe at every unit time. Multiply all speeds by a unit modulo $p^2$ reducing $a$ to $1$ modulo $p$, and change individual signs if necessary. These operations permute the unit times or preserve distances. Each concentrated unit speed now blocks a single baseline vertex’s incident edges. If there is one exceptional unit speed, the concentrated speeds occupy at most $p-3$ vertices. The missed vertices contain a triangle, which the exceptional speed cannot block in full. With zero exceptions the concentrated speeds occupy at most $p-2$ vertices, leaving an unblocked edge.

More generally, for $r\ge1$ exceptional units, let $J$ be the unused baseline indices. If every $r$-coloring of the edges of $K_{|J|}$ has a monochromatic triangle, some unit time survives. Otherwise covering every edge would color it by a speed that blocks it, contrary to the lemma. This suffices, for example, when $r=2$ and $|J|\ge6$.

## Two exceptions can defeat the grid in arbitrarily large dimensions

For every prime $p\equiv1\pmod 6$, take $J=\{0,1,2,4\}$ and the following $p-1$ speeds modulo $D$:

$$
\{b_j:j\notin J\}\ \cup\ \{p,\ 2b_1,\ 2b_2\}.
$$

At nonunit times $k/D$ the speed $p$ has zero distance. At unit times with an edge incident to a vertex outside $J$, a retained baseline speed blocks the time. The table treats the six remaining edges. An entry is a signed representative of the product of the stated blocking speed with $k$, with absolute value strictly below $p$.

| Oriented edge | Blocking speed | Residue modulo $p^2$ |
| --- | --- | --- |
| $(0,1)$ | $2b_1$ | $-2$ |
| $(0,2)$ | $2b_1=b_0+b_2$ | $2A-p$ |
| $(0,4)$ | $2b_2=b_0+b_4$ | $2A-p$ |
| $(1,2)$ | $2b_2$ | $-2$ |
| $(1,4)$ | $2b_1$ | $2(p-1)/3$ |
| $(2,4)$ | $2b_2$ | $p-1$ |

Here $A=(i-j)^{-1}\bmod p$ lies in $[1,p-1]$. On $(1,4)$, $A=(p-1)/3$ because $p\equiv1\pmod 3$. On $(2,4)$, $A=(p-1)/2$. These calculations verify that every $k/p^2$ fails.

To exhibit the gap from a genuine counterexample, choose the actual speeds $D+s$ for each positive representative $s$ in this construction. They are distinct and lie between $D$ and $2D$. The time $1/(3D)$ places every runner at distance at least $1/3$, while every $k/D$ still fails at threshold $1/p$. There are arbitrarily large primes $p\equiv1\pmod6$, so this obstruction persists as the number of runners increases. For an elementary infinitude argument, take $N$ a multiple of $3$ and of any finite list of such primes. Any prime divisor of $N^2+N+1$ is different from $3$, is outside the list, and has $N$ of order three in its multiplicative group.

A small unshifted example is $V=\{1,5,6,7,19,20\}$. Its best distance over $k/49$ is $6/49$, while $t=6/13$ attains $3/13$. The infinite construction and the table give the obstruction independently of this example.

The surviving gap in the argument is precise. Two exceptional units can cover the six remaining edges, even though each blocking graph is triangle-free. The real times between points of the grid can still have large simultaneous distance. A general argument needs control of these times or another source of witnesses.

## Reproduction

Run `python check.py` in this directory. The standard-library script checks the triangle statement for all odd primes through 251 and all unit speed classes up to baseline relabeling. It checks the six-edge calculation for every such prime congruent to 1 modulo 6, enumerates the entire grid for the instances through 43, and verifies the continuous witness by integer arithmetic. The determinant argument and the table establish the dimension-unbounded statements.
