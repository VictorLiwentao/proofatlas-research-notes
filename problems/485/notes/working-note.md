---
title: "Can a transitive expander mix in two stages?"
subtitle: "A path-count criterion for Peres’s cutoff conjecture"
date: "Research note, December 8, 2026"
geometry: margin=0.95in
fontsize: 11pt
colorlinks: true
---

**Question and status.** ProofAtlas #485 asks whether every bounded-degree sequence of finite connected vertex-transitive expander graphs exhibits total-variation cutoff for continuous-time simple random walk. In concrete terms, must the time to get within 10% of uniform be asymptotically the same as the time to get within 90%, and likewise for every fixed pair of complementary thresholds? The question remains unresolved in this note. Below is an equivalence for the full class, followed by an obstruction to constructing a counterexample by graph covers. No priority claim is made for these deductions.

Salez poses the expander question as Problem 2.3. Lubetzky and Peres prove cutoff for all fixed-degree Ramanujan graphs. Altschuler states the general conjecture again in September 2026 and treats long-range expansion. Salez also gives a sharp criterion on expanders in terms of the variance of the logarithm of the heat kernel. Here the test counts nonbacktracking paths at one deterministic length and works even on bipartite graphs.

# A counterexample seen at one path length

Let $N=|V|$, let $d$ be the degree, and fix a root $o$. Let $p_t$ be the law of rate-one simple random walk from $o$ and $D(t)=\|p_t-\pi\|_{\rm TV}$ for the uniform law $\pi$. Set $t(\epsilon)=\inf\{t:D(t)\leq\epsilon\}$. On a transitive graph these quantities are independent of the root. The gap of $I-P$ is at least $\gamma>0$ throughout. A subsequence may always be taken to have constant $d\geq3$, since degrees are bounded and growing connected cycles cannot be expanders.

Write $m_r(v)$ for the number of length-$r$ paths from $o$ to $v$ with no immediate edge reversal. For $r\geq1$ let $M_r=d(d-1)^{r-1}$ and $q_r(v)=m_r(v)/M_r$. The following two sums concern the *same* root and the *same* radius.

**Proposition 1.** A sequence in the question fails cutoff if and only if, on a subsequence, there exist constants $\alpha,\delta>0$, radii $r=\Theta(\log N)$, and numbers $\eta_N\geq0$ tending to zero with both properties below.

1. Some set $S$ of at most $N^{1-\alpha}$ vertices has $q_r(S)\geq\delta$.
2. $\sum_v \min\{q_r(v),N^{-1+\eta_N}\}\geq\delta$.

The second sum is the largest mass that can be retained when no vertex is allowed more than $N^{-1+\eta_N}$ mass. The first sum can be checked by taking the largest endpoint counts. Together the inequalities demand that a positive fraction of paths concentrate on a polynomially small fraction of vertices while a positive fraction already spread over at least $N^{1-o(1)}$ vertices.

**Proof, from slow mixing to the two sums.** For each fixed threshold in $(0,1)$ its mixing time is of order $\log N$. The upper bound follows from $D(t)\leq \tfrac12\sqrt{N-1}\,e^{-\gamma t}$. For the lower bound, in time $c\log N$ the number of jumps is at most $2c\log N$ with probability tending to one. For sufficiently small fixed $c$ the ball of that radius has $o(N)$ vertices.

Failure of cutoff therefore gives fixed $\epsilon\in(0,1/2)$ and $b-a\geq c\log N$ along a subsequence, where $a=t(1-\epsilon)$ and $b=t(\epsilon)$. Continuity gives $D(a)=1-\epsilon$. The submeasure $\min(p_a,\pi)$ has mass $\epsilon$ and point masses at most $1/N$.

To find concentrated mass at time $a$, let $S=\{v:p_a(v)>N^{-1+\alpha}\}$. Then $|S|\leq N^{1-\alpha}$. Put $h=p_a(S)$, and let $\mu$ be the restriction to its complement. If a subprobability $\mu$ has mass $m$ and all atoms at most $N^{-1+\alpha}$, its density with respect to $\pi$ has centered $L^2(\pi)$ norm at most $N^{\alpha/2}$. Thus at time $s$,
$$
\tfrac12\|\mu P_s-m\pi\|_1\leq\tfrac12 e^{-\gamma s} N^{\alpha/2},
$$
where $P_s$ is the continuous-time transition kernel. The remaining mass contributes at most $h$ to total variation after subtracting $h\pi$. At $s=(b-a)/2$ the distance still exceeds $\epsilon$. Taking $0<\alpha<\min(1,\gamma c)$ proves $h\geq\epsilon-o(1)$.

**Passing to an exact radius.** Lift the walk to the rooted $d$-regular covering tree and let $R_a$ be its distance from the root. Conditional on that distance its endpoint is uniform on the tree sphere. Consequently one can couple $p_a$ with $q_r$ by projecting two points on a single independent uniform nonbacktracking ray, at depths $R_a$ and $r=\lfloor (d-2)a/d\rfloor$. This coupling is a statement about the two marginal laws. The graph distance in the coupling is at most $|R_a-r|$.

In fact this difference is at most $L=\lceil a^{2/3}\rceil$ with probability $1-o(1)$. Use a rate-one Poisson clock and independent signed steps with probabilities $(d-1)/d$ and $1/d$, reflecting attempted negative steps at zero. The unrestricted sum has mean $(d-2)a/d$ and variance $a$. Each reflected attempt adds two to the difference. After leaving zero, the radial walk returns with probability $1/(d-1)$, so the number of visits has a geometric tail uniformly in $a$. Chebyshev’s inequality gives the claim.

For any coupling within distance $L=o(\log N)$ except on probability $o(1)$, the two properties transfer in either direction, with arbitrarily small fixed losses in $\alpha,\delta$. Indeed, thicken $S$ by $L$, multiplying its size by at most $B_L=1+d+\cdots+d^L=N^{o(1)}$. For the second property, transport a retained submeasure along the coupling, discarding exceptional pairs. Each destination receives mass from at most $B_L$ possible origins, so the upper bound on each atom increases by at most $B_L$. This gives both inequalities at the same $r$.

**Conversely**, use the same coupling at $a=rd/(d-2)$ to transfer both properties back to the heat kernel. After reducing constants, it has mass at least $\delta'$ on at most $N^{1-\alpha'}$ vertices, as well as a submeasure of mass at least $\delta'$ with all atoms at most $N^{-1+u_N}$, where $u_N\geq0$ tends to zero. Take $s=(u_N\log N/2+\sqrt{\log N})/\gamma=o(\log N)$. The spectral estimate above makes the latter submeasure $o(1)$ in total variation from its mass times $\pi$. Hence $D(a+s)\leq1-\delta'+o(1)$.

For a sufficiently small fixed $c'>0$, at time $a+c'\log N$ the concentrated part is still within distance $2c'\log N$ of its supporting set with probability $1-o(1)$ relative to its initial mass. This neighborhood has $o(N)$ vertices, giving $D(a+c'\log N)\geq\delta'-o(1)$. For any fixed $0<\epsilon<\delta'/2$ the two mixing times differ by order $\log N$, which proves failure of cutoff. $\square$

# Trying to rule out the two sums spectrally

A necessary consequence of Proposition 1 is that a counterexample has polynomially many adjacency eigenvalues a fixed distance outside $[-2\sqrt{d-1},2\sqrt{d-1}]$. Here and below eigenvalues are counted with multiplicity. The derivation illustrates a limitation of an argument based only on counting such eigenvalues.

Let $Q_r$ be the transition matrix with rows given by the normalized endpoint counts. The diffuse mass forces $M_r\geq\delta N^{1-\eta_N}$, since the support has size at most $M_r$. Hence $r\geq(1-o(1))\log_{d-1}N$. Transitivity, symmetry and Cauchy–Schwarz on $S$ give
$$
\operatorname{tr}(Q_r^2)=N\sum_v q_r(v)^2\geq \delta^2 N^\alpha.
$$
Write $A$ for adjacency. The count matrices satisfy $W_1=A$, $W_2=A^2-dI$, and $W_{r+1}=AW_r-(d-1)W_{r-1}$ for $r\geq2$, by removing the paths that immediately reverse their first edge. Then $Q_r=W_r/M_r$. For $z=\lambda/(2\sqrt{d-1})$, the eigenvalue polynomial of $W_r$ equals $(d-1)^{r/2}(U_r(z)-(d-1)^{-1}U_{r-2}(z))$ for $r\geq2$, by the recurrence for Chebyshev polynomials of the second kind. If $|z|\leq\cosh u$, then $|U_j(z)|\leq(j+1)e^{ju}$, by its finite geometric-sum formula. Choose $u>0$ so $2u/\log(d-1)<\alpha/2$. All eigenvalues in this enlarged interval together contribute at most
$$
O\big(N(r+1)^2(d-1)^{-r}e^{2ru}\big)\leq N^{\alpha/2+o(1)}
$$
to the trace. Each remaining eigenvalue contributes at most one, since $Q_r$ is symmetric and stochastic. At least $(\delta^2-o(1))N^\alpha$ eigenvalues must therefore lie outside the enlarged interval.

**Why this does not settle the conjecture.** Take a fixed-degree vertex-transitive Ramanujan family with $n$ vertices per graph and degree $d_0\geq3$, for example an LPS Cayley family. Form the Cartesian product of five copies of each graph, of size $N=n^5$ and degree $5d_0$. Functions of the first coordinate give $n$ eigenvalues $4d_0+\lambda\geq3d_0>2\sqrt{5d_0-1}$. Yet the product has cutoff. Its continuous-time coordinates are independent copies of the factor walk at rate $1/5$. If the factor distance at time $t/5$ is $D$, projection gives the lower bound $D$ on product distance, and coupling gives the upper bound $5D$. The factor’s cutoff implies the product’s cutoff at five times its location. Thus the eigenvalue count alone cannot establish the two endpoint-mass bounds.

# Trying to construct a counterexample by a cover

**Proposition 2.** Let $G\to H$ be a $k$-sheeted cover of finite connected regular graphs. Distances below refer to corresponding starting vertices. Let $\gamma_\perp$ be the spectral gap of the continuous-time generator $I-P_G$ restricted to functions with sum zero on each fiber ($k>1$). For $s,t\geq0$,
$$
D_H(t)\leq D_G(t),\qquad
D_G(t+s)\leq D_H(t)+\tfrac12\sqrt{k-1}\,e^{-\gamma_\perp s}.
$$
For $k=1$ the two walks agree under the covering map. In particular a sequence of covers with uniformly positive gap and $k=N^{o(1)}$ has cutoff if and only if the bases do, in the bounded-degree transitive expander setting.

**Proof.** Projection intertwines the walks and gives the first inequality. At time $t$, let $p$ be the law upstairs, let $h$ be its projection and trim the mass in each fiber proportionally until the retained mass there is $l_y=\min(h(y),1/|H|)$. Denote the resulting submeasure by $l$, and spread its mass uniformly within each fiber to obtain $\bar l$. The discarded mass is $D_H(t)$. The measure $\bar l$ is dominated pointwise by the upstairs uniform law, and this remains true under the walk.

Set $N=k|H|$. Squaring densities in $L^2(\pi_G)$ yields
$$
N\sum_x(l(x)-\bar l(x))^2\leq N(1-1/k)\sum_y l_y^2\leq k-1 .
$$
Indeed the sum of the squared atoms in a fiber is at most their total squared. Functions constant on fibers form an invariant subspace because this is a cover. Self-adjointness makes its orthogonal complement invariant too, and $l-\bar l$ lies in this complement after identifying measures with densities. Its total variation norm after time $s$ is therefore at most $\tfrac12\sqrt{k-1} e^{-\gamma_\perp s}$. The discarded measure and $\pi_G-\bar lP_s$ have equal mass $D_H(t)$ and are nonnegative, so their difference contributes at most $D_H(t)$. This proves the upper bound.

For the final claim, $\log k=o(\log N)$ and $\gamma_\perp\geq\gamma_G$ allow $s=o(\log N)$ for which the error tends to zero. Both profiles have mixing times of order $\log N$ at fixed thresholds, since $\log |H|\sim\log N$ and the base inherits the gap. For fixed $0<u<v<1$ the profile bound gives $t_H(v)\leq t_G(v)\leq t_H(u)+s$ for large $N$. If the bases have cutoff, compare $t_G(\epsilon)$ to $t_H(\epsilon/2)+s$ and $t_G(1-\epsilon)$ to its lower bound $t_H(1-\epsilon)$. If the covers have cutoff, use $t_H(\epsilon)\leq t_G(\epsilon)$ and $t_H(1-\epsilon)\geq t_G(1-\epsilon/2)-s$. In each direction the ratio tends to one. $\square$

**What remains.** To disprove #485 by Proposition 1 requires a transitive expander family satisfying both sums for fixed positive $\alpha,\delta$ along an infinite subsequence. To prove it requires ruling out their coexistence on every such family. The cover estimate handles subpolynomial sheet counts and the product example rules out a purely spectral converse. Neither supplies that last step.

# Sources

- Justin Salez, *Modern aspects of Markov chains: entropy, curvature and the cutoff phenomenon*, Problem 2.3 and Chapter 5 (2025). [Lecture notes](https://arxiv.org/abs/2508.21055)
- Eyal Lubetzky and Yuval Peres, *Cutoff on all Ramanujan graphs*, Geometric and Functional Analysis 26 (2016), 1190–1216. [Published paper](https://doi.org/10.1007/s00039-016-0382-7)
- Justin Salez, *The varentropy criterion is sharp on expanders*, Annales Henri Lebesgue 7 (2024), 239–250. [Published paper](https://doi.org/10.5802/ahl.199)
- Dylan J. Altschuler, *Long-range expanders: construction and cutoff*, Conjecture 1.10 (September 2026). [Preprint](https://arxiv.org/abs/2609.14945)
