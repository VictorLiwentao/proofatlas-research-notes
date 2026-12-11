---
title: "Checking an estimate in a proposed proof of the Erdős–Turán conjecture"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

K. Smpokos's 2024 manuscript claims a proof of the asymptotic additive basis conjecture. Proposition 3.3 is an intermediate inequality stated for an infinite set $B$ of positive integers. As written it fails for $B=\{1,2,3,\ldots\}$. This example tests the proposition; the set itself satisfies the Erdős–Turán conjecture. [Manuscript, pp. 6 and 11](https://doi.org/10.31219/osf.io/mxgbu).

Write $B(t)=\#\{b\in B:b\le t\}$ and $F(\lambda)=\int_1^{\lambda-1} B(t)B(\lambda-t)\,dt$ for $\lambda\ge2$, extended by zero below $2$. The notation in the manuscript is $B^*$ up to a fixed positive normalization, which does not affect the estimates below. For our $B$, $F$ is positive on $[4,4.25]$, is locally bounded, and satisfies $F(\lambda)=O((1+\lambda)^3)$. The manuscript has $W(m)=(-1)^m r_B(m)$, hence $W(m)=O(m)$.

Put $c=\cos(\pi\lambda)$, $s=\sin(\pi\lambda)$, $u=m-\lambda$. Its kernel $\Lambda^*(\lambda,m)$ is
$$K_m(\lambda)=4\pi^2 c/u-4\pi(c-s)/u^2-4s/u^3.$$
On multiplying the asserted inequality by $N^2e^{-2\pi N}$, its left side becomes
$$
\frac{N^2}{2\pi}\int_{\lambda<2N,\ c>0}
 F(\lambda)e^{-\pi\lambda}\,\big||K_{2N+1}(\lambda)|-|K_{2N}(\lambda)|\big|\,d\lambda.
$$
It has strictly positive lower limit. Indeed on $I=[4,4.25]$ both kernels are positive for large $N$ because $c\ge1/\sqrt{2}$. Uniformly on this fixed interval, with $u=2N-\lambda$,
$$K_{2N}-K_{2N+1}=\frac{4\pi^2 c}{u(u+1)}+O(u^{-3}).$$
After multiplication by $N^2$ the difference tends uniformly to $\pi^2 c$. The integral restricted to $I$ consequently tends to a strictly positive number.

Every term on the normalized right side tends to zero. The term $N^2e^{-2\pi N}(W(2N)-e^\pi W(2N+1))$ tends to zero by its polynomial bound. The first error term, up to its fixed implicit constant, is
$$N^2\int_{|\lambda-2N||c|\le C}F(\lambda)e^{-\pi\lambda}\min(1,|\lambda-2N|^{-2})\,d\lambda.$$
For $\lambda\le N$ the factor $N^2\min(1,|\lambda-2N|^{-2})$ is at most one. The indicator tends to zero except at the half-integers, so dominated convergence applies. For $\lambda>N$ bound the remaining integral by $N^2\int_N^\infty F(\lambda)e^{-\pi\lambda}d\lambda=o(1)$. The second error is bounded by $O(N^2\int_{2N-1}^\infty F(\lambda)e^{-\pi\lambda}d\lambda)=o(1)$. This contradicts the asserted inequality for every fixed $C$.

There is an exact cancellation worth preserving in any attempted repair. For complex $z$ with positive real part, termwise integration gives
$$\int_0^\infty e^{-z\lambda}F(\lambda)\,d\lambda
 = z^{-2}\left(\sum_{b\in B}e^{-zb}\right)^2.$$
Indeed $F$ is the convolution of the two counting functions extended by zero. At $z=\pi(1-i)$ the sum is real and $z^{-2}$ is purely imaginary. Therefore $\int F(\lambda)e^{-\pi\lambda}\cos(\pi\lambda)\,d\lambda=0$. Its positive-cosine portion alone is strictly positive for the example. Isolating that portion needs an error large enough to account for the other sign.

This check concerns Proposition 3.3 in the June 2024 version. The general conjecture is also stated as Conjecture 1 in H. Li and Z. Zhang's 2026 preprint. [Li–Zhang](https://arxiv.org/abs/2605.30922).
