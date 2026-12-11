---
title: "Two attempts to break cutoff on a transitive expander"
date: "Research note, December 8, 2026"
geometry: margin=0.95in
fontsize: 11pt
colorlinks: true
---

**Status.** ProofAtlas #485 asks about continuous-time rate-one simple random walk on finite, connected, bounded-degree vertex-transitive graphs with a uniform spectral gap. This note gives an exact example that fails cutoff when long jumps are allowed. It also analyzes a bounded-degree construction meant to produce the same effect. The original problem remains open in this analysis.

Write $D(t)$ for total variation distance from uniform from a fixed vertex, and $t(u)=\inf\{t:D(t)\leq u\}$. On a transitive chain the initial vertex makes no difference. Cutoff means $t(\epsilon)/t(1-\epsilon)\to1$ for every fixed $0<\epsilon<1/2$.

# A rare global jump creates precisely the missing split

Start with any fixed-degree vertex-transitive expander family. For each graph write $N$ for its order, $P$ for its simple random walk transition matrix, $J(x,y)=1/N$, and $r=1/\log N$ for sufficiently large $N$. Consider the rate-one chain with transition kernel $K=(1-r)P+rJ$. It is reversible and vertex-transitive. If $I-P$ has gap $\gamma$, the gap of $I-K$ is $(1-r)\gamma+r$, since $J$ vanishes on mean-zero functions. In particular the gaps stay uniformly positive.

**Claim.** The modified family fails cutoff. In fact for some fixed $\epsilon>0$,
$$
\liminf_{N\to\infty}\frac{t_K(\epsilon)}{t_K(1-\epsilon)}\geq 2 .
$$

**Proof.** Run two independent Poisson clocks, at rates $1-r$ for an ordinary walk step and $r$ for a fresh uniform vertex. Once a uniform jump has occurred, subsequent transitions preserve its uniform law. Thus
$$
D_K(t)=e^{-rt}D_P((1-r)t)
$$
exactly. Here $D_P$ uses a rate-one continuous-time walk. Choose $a>0$ with $4a\log d<1$, where $d$ bounds the original degree. At both $t=a\log N$ and $t=2a\log N$, the ordinary walk has with probability $1-o(1)$ made at most $4a\log N$ jumps. The ball of that radius has $o(N)$ vertices, so $D_P((1-r)t)=1-o(1)$ at both times. It follows that the two limiting distances are $e^{-a}$ and $e^{-2a}$. Take $0<\epsilon<\min(1/2,1-e^{-a},e^{-2a})$. For large $N$ the first time is at least $t_K(1-\epsilon)$ and the second is at most $t_K(\epsilon)$. The displayed bound follows. $\square$

At the earlier time a positive fraction of the probability is exactly uniform and a positive fraction is concentrated on a set of polynomially smaller size than $N$. This realizes the two behaviors from the original path-count argument in a vertex-transitive chain with a uniform gap and a logarithmic mixing scale. Its transition kernel, however, has support on every vertex in a single step.

**Why a quick local replacement fails.** Start any bounded-degree rate-one walk on a set $S$ of size at most $N^{1-\alpha}$ for fixed $\alpha>0$. After $s=o(\log N)$ time it is still, with probability $1-o(1)$, in the $L$-neighborhood of $S$, where $L=\lceil2s+\sqrt{\log N}\rceil$. This follows by the Poisson jump tail. The neighborhood has size at most $|S|(1+d+\cdots+d^L)=N^{1-\alpha+o(1)}$. Thus a local update from that component cannot approximate the uniform jump in $o(\log N)$ time. The estimate leaves open a gradual mechanism operating over logarithmic time.

# A local switch between two expanding coordinates

Here is a different attempt that really does use bounded-degree simple graphs. Take a finite group $H$ of size $m$ with a symmetric generating set $S$ of fixed size $d$ excluding the identity. Let $G=(H\times H)\rtimes C_2$, where the involution $w$ interchanges the factors. Use right multiplication by the $d$ generators $(s,e;0)$ and by $w$. The resulting graph is connected and vertex-transitive. The last coordinate determines which copy of $H$ the next ordinary generator updates.

The two-coordinate graphs really are expanders when the bases are. Write $p=d/(d+1)$ and $q=1/(d+1)$. In a product of two base eigenfunctions with $I-P$ eigenvalues $\lambda,\mu$, the generator on the two sign states is represented by
$$
\begin{pmatrix}p\lambda+q & -q \\ -q & p\mu+q\end{pmatrix}.
$$
These blocks exhaust the space by an orthonormal base eigenbasis. The constant-coordinate block has eigenvalues $0,2q$. If at least one coordinate is nonconstant, the smallest possible lower eigenvalue is attained at $(\lambda,\mu)=(\gamma,0)$ or its reversal, by monotonicity in the diagonal entries. For base gap $\gamma$ it equals $(p\gamma+2q-\sqrt{(p\gamma)^2+4q^2})/2>0$. This gives a uniform lower bound for fixed $d$ and a common positive lower bound on $\gamma$.

The mechanism has the desired algebraic capacity. If $U,V$ are independent uniform elements of the *first* factor, the endpoint of $UV$ is uniform on $m$ elements, whereas the endpoint of $UwV$ is uniform on $m^2$ elements. A fair choice between these products has a concentrated and a diffuse part on different polynomial scales in $|G|=2m^2$. This experiment prescribes the two blocks and the middle switch. Its endpoint distribution need not be a heat kernel.

**Claim.** Suppose the Cayley walks on $H$ are expanders and have cutoff at times $T_m$ with $m\to\infty$. The simple walks on these two-coordinate graphs have cutoff at $2(d+1)T_m/d$.

**Proof.** Put $q=1/(d+1)$ and $p=d/(d+1)$. An independent clock at rate $q$ flips the last coordinate $B_s\in\{0,1\}$. Let $A_i(t)$ be the occupation time in state $i$ up to $t$. Conditional on the entire flip trajectory, the two group coordinates are independent rate-one base walks run for times $pA_0(t)$ and $pA_1(t)$. This follows by splitting the independent Poisson process of ordinary updates over the disjoint active time intervals.

Start at $B_0=0$ and write $Z_s=(-1)^{B_s}$. Then $\mathbb E Z_s=e^{-2qs}$ and $\mathbb E Z_sZ_u=e^{-2q|s-u|}$. Since $A_0(t)=(t+\int_0^t Z_s\,ds)/2$, its mean differs from $t/2$ by at most $1/(4q)$ and its variance is at most $t/(4q)$. The same bounds hold for $A_1(t)$. Thus at $t=(1\pm\theta)2T_m/p$, for fixed $0<\theta<1$, both base times differ from $(1\pm\theta)T_m$ by at most $T_m^{2/3}$ with probability tending to one. Here $T_m=\Theta(\log m)$ by the fixed degree and spectral gap.

At the later time, conditional product distance to uniform on $H\times H$ is at most the sum of the two base distances, and this tends to zero on the high-probability clock event. Replacing the conditional pair with independent uniforms leaves only the sign distance $e^{-2qt}/2$. This proves the upper bound.

For the earlier time one must account for mixing distributions at different clock values. Put $u=(1-\theta)T_m$ and let $h_u$ be the base law there. There is a set of size at most $m^{1-\alpha}$ with $h_u$-mass $1-o(1)$, for some fixed $\alpha>0$. Indeed, set $S_u=\{x:h_u(x)>m^{-1+\alpha}\}$. The complementary submeasure has density with centered $L^2(\pi)$ norm at most $m^{\alpha/2}$. After a further $b=\theta T_m/2$ it contributes at most $e^{-\gamma b}m^{\alpha/2}/2$ in total variation relative to its mass times uniform, where $\gamma$ is a common lower bound on the base gaps. Take $\alpha>0$ sufficiently small using $T_m\geq c\log m$. Since $D_H(u+b)\to1$ by base cutoff, $h_u(S_u)\to1$.

Couple the first group coordinate at its random base time to the same base walk at $u$, independently of the flip clock. Except on probability $o(1)$, the two times differ by at most $T_m^{2/3}$. The count of jumps on the deterministic interval $[u-T_m^{2/3},u+T_m^{2/3}]$ is at most $4T_m^{2/3}$ with probability tending to one. Consequently a *single* neighborhood of $S_u$ contains the random-time coordinate with probability $1-o(1)$. Its size is $m^{1-\alpha+o(1)}$. Projection proves the full walk has distance tending to one at the earlier time. $\square$

To obtain only order-one switches during logarithmic time in this construction, one might reduce the flip rate to $q_m=O(1/\log m)$. The sign function is an eigenfunction of $I-K$ with eigenvalue $2q_m$ for the corresponding rate-one kernel $K$. This forces the gap to vanish. The rare global jump of the first construction avoids this gap obstruction, but its unbounded support violates the simple-walk hypothesis.

**Unresolved step.** These attempts exclude an instantaneous global reset and a particular local two-register switch as counterexamples to #485. A bounded-degree transitive graph could in principle separate path probabilities over a logarithmic interval without admitting a slow two-state quotient. Ruling out, or realizing, that possibility is the outstanding implication.

# References

- Justin Salez, *Modern aspects of Markov chains: entropy, curvature and the cutoff phenomenon*, Problem 2.3 (2025). [Lecture notes](https://arxiv.org/abs/2508.21055)
- Eyal Lubetzky and Yuval Peres, *Cutoff on all Ramanujan graphs*, Geometric and Functional Analysis 26 (2016), 1190–1216. [Published paper](https://doi.org/10.1007/s00039-016-0382-7)
- Dylan J. Altschuler, *Long-range expanders: construction and cutoff*, Conjecture 1.10 (2026). [Preprint](https://arxiv.org/abs/2609.14945)
