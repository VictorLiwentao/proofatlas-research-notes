---
title: "Selecting a plurality winner by comparing block maxima"
subtitle: "A large-label test for counterexamples to ProofAtlas 424"
date: "December 11, 2026"
geometry: margin=1in
fontsize: 11pt
---

# Result

Take $m$ independent blocks of $q$ independent standard normal scores. Each party observes one copy; corresponding scores have correlation $0<\rho<1$. A selector sees the largest score in each block, chooses a block by an arbitrary measurable rule, and returns the winning label in that block. This is balanced by symmetry. Write $S_q$ for single-block plurality agreement and $S_q(g)$ for selector agreement. Fix $m$ and $\rho$ as $q$ tends to infinity. Then
$$ \sup_g S_q(g)/S_q \longrightarrow 1. $$
The selectors may depend on $q$. Moreover, a sequence attaining ratio tending to one must choose one fixed-in-advance block with probability tending to one, where the identity of that block may depend on $q$. The limit does not decide the sign of a lower-order difference at finite $q$. The finite-label and large-label statements in these research notes concern different limits.

# The distribution of a winning maximum

For one block let $M,N$ be the two maxima and transform them to $u=q\bar\Phi(M)$ and $v=q\bar\Phi(N)$. Write $F,\phi_\rho$ for the one-pair bivariate normal distribution and density, $\phi,\Phi$ for standard normal quantities, and set
$$ h=1/(1+\rho),\quad \beta=1-h,\quad b_q=\Phi^{-1}(1-1/q),\quad
 k_q=\frac{\exp(\beta b_q^2)}{q\sqrt{1-\rho^2}}. $$
With $x=\Phi^{-1}(1-u/q)$, $y=\Phi^{-1}(1-v/q)$, the subprobability density of $(u,v)$ together with the event of a common winning index is
$$ q^{-1}\frac{\phi_\rho(x,y)}{\phi(x)\phi(y)}F(x,y)^{q-1}. $$
Indeed the common winning pair may have any of $q$ indices and all other pairs must fall below it on both coordinates.

Dividing this density by $k_q$ gives an $L^1$ limit $(uv)^{-\beta}\exp(-u-v)$ on the positive quadrant. Here are details of the tail justification. For fixed positive $u,v$, normal tail asymptotics give $x=b_q-(\log u)/b_q+o(1/b_q)$ and likewise for $y$. The joint upper tail is $o(1/q)$ by bounding it with $\Pr[X+Y>x+y]$, hence $F(x,y)^{q-1}\to e^{-u-v}$. The copula density is exactly
$$ (1-\rho^2)^{-1/2}\exp\{\beta(x^2+y^2)/2-\rho(x-y)^2/[2(1-\rho^2)]\}. $$
For $0<u\le1$ we have $x^2-b_q^2\le2\log(1/u)$ by integrating the standard normal hazard bound $\phi(t)/\bar\Phi(t)\ge t$ for $t\ge0$. For $1\le u\le q/2$ this difference is nonpositive. Also $F^{q-1}\le e^{-(u+v)/4}$ for $q\ge2$. Thus the scaled density on $(0,q/2]^2$ is dominated by the integrable function $(u\wedge1)^{-\beta}(v\wedge1)^{-\beta}e^{-(u+v)/4}$. Outside that square at least one maximum is negative, an event of probability at most $2^{1-q}$. This proves the claimed limit by dominated convergence.

Consequently $S_q\sim k_q\Gamma(h)^2$, with $qS_q\to\infty$ and $S_q\to0$ by the normal tail asymptotics. Conditional on common victory, the pair of transformed maxima converges in total variation to *independent* gamma variables of shape $h$ and rate one. Without conditioning the limit is two independent rate-one exponentials, also in total variation. To verify the latter assertion, differentiate $F(x,y)^q$ in both arguments. Besides the common-victory density already computed, the transformed density has term
$$ (1-1/q) F^{q-2}\,[F_x/\phi(x)]\,[F_y/\phi(y)]. $$
Both bracketed conditional probabilities tend to one pointwise, so the full probability density tends pointwise to $e^{-u-v}$. Its integral and the limit's integral are both one, giving convergence in $L^1$.

# Optimizing the choice of block

Regard $g$ as operating on transformed maxima. Write $\mu$ for $m$ independent rate-one exponentials and $\mu_i$ for the same law with coordinate $i$ replaced by an independent gamma variable of shape $h$. Let $a_i=\mu_i\{g=i\}$. Conditional on common victory in block $i$, the two vectors of maxima converge in total variation to independent copies of $\mu_i$, by block independence and the preceding limits. Thus the contribution of agreement from both selecting $i$ is $S_q(a_i^2+o(1))$. The errors are uniform over selectors, since total variation controls arbitrary decision sets and $m$ is fixed. If different blocks are selected, the two selected labels are independent uniform conditional on the maxima, by independent relabeling of whole block pairs. Their total agreement contribution is at most $1/q=o(S_q)$. Therefore
$$ S_q(g)/S_q=\sum_i a_i^2+o(1) . $$

For $U\sim\mu$, the likelihood ratio of $\mu_i$ is $U_i^{-\beta}/\Gamma(h)$. For any nonnegative weights $c_i$,
$$ \sum_i c_i a_i
 \le \Gamma(h)^{-1}\mathbb E\max_i c_i U_i^{-\beta}
 =\Big(\sum_i c_i^{1/\beta}\Big)^\beta. $$
The equality follows because the minimum of the scaled exponentials $U_i/c_i^{1/\beta}$ is exponential with rate $\sum_i c_i^{1/\beta}$, ignoring zero weights. By duality, $\|a\|_{1/h}\le1$. Since $1/h=1+\rho<2$, $\sum_i a_i^2\le1$. The constant selector realizes equality in the original comparison. If the ratio tends to one, $\sum a_i^2\le(\max a_i)^{2-1/h}$ forces some $a_i\to1$ along the maximizing indices. Mutual absolute continuity of the fixed laws $\mu_i,\mu$, the finiteness of $m$, and marginal total variation convergence imply that the actual selector chooses such a predetermined block with probability tending to one.

# Finite-label numerical check

The companion script tests a narrower rule that accepts the first block when its maximum exceeds $t$ and otherwise uses the second. If $D$ is the event that both maxima in the first block fall below threshold, $H$ that both exceed it, and $C$ common victory there, its exact agreement probability is
$$ \Pr(C\cap H)+\Pr(D)S_q+(1-\Pr(D)-\Pr(H))/q. $$
The script integrates the common-victory density in score coordinates by a rectangular trapezoidal grid and computes the bivariate normal distribution via Plackett's correlation derivative. For $q=3,4,8,32,128$ and $\rho=0.10,0.40,0.70,0.90,0.98$, all tested thresholds with marginal fallback probability between 10% and 90% had lower computed agreement than the single block. This is exploratory quadrature without certified error bounds. The asymptotic proof is independent of this computation.

The underlying Gaussian benchmark and the discrete conjecture are discussed by [Isaksson and Mossel](https://doi.org/10.1007/s11856-011-0181-7) and [Heilman](https://arxiv.org/abs/2306.03312).
