---
title: "Testing a possible collision of Markov triples"
subtitle: "Working note on Frobenius’s uniqueness conjecture · ProofAtlas 494"
date: "December 2026"
geometry: margin=1in
fontsize: 11pt
---

# The problem and the test

Suppose $a\le b\le m$ are positive integers satisfying $a^2+b^2+m^2=3mab$. The conjecture asks whether $m$ determines $(a,b)$. Fix one such triple with $m>2$. Put $K=3m$, let $\delta=1$ for odd $m$ and $\delta=2$ for even $m$, and set $M=m/\delta$.

**Collision criterion.** A second triple requires a factorization $M=hg$ into coprime integers $1<h\le g$ such that **both** $h$ and $g$ pass the following test on $d$:
$$
 d^4=X^2+KXY+Y^2\qquad(X,Y\text{ positive coprime integers}).
 \tag{1}
$$
In fact the test on the smaller side $h$, supplemented by an explicit divisibility and normalization check below, is necessary and sufficient for finding a second triple. The norm equation alone is used only as a necessary test. This gives a fixed-$m$ criterion. A uniform exclusion of every second triple is missing.

# Why both fourth powers appear

We use the classical elementary properties that Markov triples are pairwise coprime and have no coordinate divisible by three [1]. For completeness, replacing the largest coordinate $m$ by $3ab-m=(a^2+b^2)/m$ preserves the equation and pairwise gcds. For $b>1$ the quadratic $z^2-3abz+a^2+b^2$ is negative at $z=b$, since $a^2+(2-3a)b^2<0$. Hence this move descends, ending at $(1,1,1)$ or $(1,1,2)$. Divisibility by three would force all coordinates to be multiples of three by the equation modulo three. Every odd prime divisor $p$ of a coordinate admits a square root of $-1$ modulo $p$, by pairwise coprimality and the equation. Thus all odd coordinates are $1\bmod 4$. If $m$ is even, $4\nmid m$ by reducing the equation modulo four, so $M$ is odd.

Set $\lambda=(K+\sqrt{K^2-4})/2$, with conjugate $\bar\lambda=1/\lambda$, and work in $R=\mathbb Z[\lambda]$. For a triple put $\alpha=a\lambda-b$. This has norm $-m^2$ and
$$m<\alpha<m\sqrt\lambda.$$
Indeed $a\lambda-b$ is positive and $\alpha+\bar\alpha=Ka-2b>0$, giving the lower bound. The upper bound is equivalent to $a<b$ after substituting $m^2/\alpha=b-a/\lambda$; equality would give $a=b=1$ and $m\le2$.

Suppose there is another triple $c,d,m$ with $c\le d\le m$ and put $\beta=c\lambda-d$. For $p^e\parallel M$, the ratios $s=b/a$ and $t=d/c$ modulo $p^{2e}$ are roots of $T^2-KT+1$ because the norm is $-m^2$. The two roots $s,K-s$ differ by a unit at $p$: the discriminant is $-4\bmod p$. Factoring the polynomial shows that $t$ equals exactly one of these roots modulo $p^{2e}$. Group the prime powers with $t=s$ into $u$ and those with $t=K-s$ into $v$, so $uv=M$.

Evaluation at the two roots identifies $R/p^{2e}R$ with two copies of $\mathbb Z/p^{2e}\mathbb Z$. The element $\alpha$ vanishes on its own branch and is a unit on the other, and conjugation swaps the branches. Hence $\alpha\bar\beta$ is divisible by $u^2$ in $R$, and $\alpha\beta$ by $v^2$. For even $m$ there is a further factor of four in both products. In that case $a,b,c,d\equiv1\bmod4$ and $K\equiv2\bmod4$; multiplying $(a\lambda-b)(c\lambda-d)$ or $(a\lambda-b)(c(K-\lambda)-d)$ and using $\lambda^2=K\lambda-1$ gives zero modulo four.

Consequently the following two totally positive elements belong to $R$:
$$
 -\frac{\alpha\bar\beta}{\delta^2u^2}=v^2\frac{\alpha}{\beta},
 \qquad
 \frac{\alpha\beta}{\delta^2v^2}=u^2\frac{\alpha\beta}{m^2}.
$$
Their norms are $v^4$ and $u^4$. Their coefficients are coprime: a common prime would divide the norm and hence the indicated odd factor $v$ or $u$. At such a prime the numerator is a unit on one of the two branches, while the denominator is prime to it.

For any totally positive element of norm $d^4$, multiply by a power of the unit $\lambda$ so its first embedding lies in $[d^2,d^2\lambda)$. In this interval the element has the form $X+Y\lambda$ with $X,Y\ge0$: its two embeddings lie in the cone between the rays of $1$ and $\lambda$. The endpoints represent scalar multiples of units. Neither of the displayed elements is on such a ray. Indeed $\alpha/\beta$ lies strictly between $\lambda^{-1/2}$ and $\lambda^{1/2}$ and differs from one, while $\alpha\beta/m^2$ lies strictly between one and $\lambda$. Thus $X,Y>0$ and their norm is (1). This also rules out $u=1$ or $v=1$, since then the corresponding norm would be one.

# Recovering candidates from the smaller factor

For each coprime split as above, enumerate all primitive positive solutions of (1) for $d=h$. Write $\gamma=X+Y\lambda$ and consider both $\gamma$ and $\bar\gamma$. Multiply $\alpha$ by the selected element and divide by $h^2$. Discard the result unless both coefficients in the basis $1,\lambda$ are integers. This operation preserves norm $-m^2$ and keeps the first embedding positive. Multiplication by powers of $\lambda$ and the involution $z\mapsto-\bar z$ then place the first embedding in $[m,m\sqrt\lambda]$: on $\log_\lambda(z/m)$ these operations are integer translation and reflection. Recover the coefficients $a',b'$ from $z=a'\lambda-b'$ and check the original equation, $1\le a'\le b'\le m$, and whether $(a',b')\ne(a,b)$.

Every accepted candidate is an actual second triple by the final checks. Conversely a second triple appears by taking the smaller-side element constructed above. If it arose from $\alpha/\beta$, conjugation inverts the ratio; if it arose from $\alpha\beta/m^2$, conjugation followed by $z\mapsto-\bar z$ recovers $\beta$. The power of the unit used in constructing (1) disappears in normalization. One may enumerate just $X\le Y$, because $Y+X\lambda=\lambda\bar\gamma$. This proves completeness of the test for the specified $m$.

# Two ways to exclude factors

Since $h\mid K$, equation (1) gives $h\mid X^2+Y^2$. Since $(X^2-1)(Y^2-1)\ge0$, it follows that $(XY)^2\ge h-1$. Reduction modulo three gives $3\mid XY$, because $3\nmid h$. Thus in particular
$$h^4\ge 3m\sqrt{h-1}+h.$$
Any collision requires a split satisfying this on the smaller side. Balanced factors can pass.

A second check uses $S=X+Y$ and $P=XY$. Then
$$ S^2\equiv h^4\pmod{3m-2},\qquad
 P=\frac{h^4-S^2}{3m-2},\qquad S^2-4P=(Y-X)^2. $$
Here $0<S<h^2\le M\le m$. Hence each modular root supplies at most one $S$ in range. Keeping only positive $P$ and nonnegative square discriminants of the correct parity recovers all pairs, after the gcd check. Alternatively one may scan $1\le X\le h^2/\sqrt{3m+2}$ and test the discriminant for $Y$. Both versions use exact integer arithmetic.

The root condition does have false positives at actual Markov numbers. For the triple $(5,96557,1441889)$ the split $h=953$, $g=1513$ permits $S=43076$ in range and gives $P=190257$. But $S^2-4P=1854780748$ lies strictly between consecutive squares. This example locates one limitation of arguing from root sizes alone.

# Verification and scope

To test the recovery step on data with a genuine collision, replace the coefficient $K=3m$ by $K=15$ while keeping $m=175$. Then $(26,113)$ and $(41,58)$ both solve $a^2+b^2+m^2=Kab$. The prime factors of $175$ avoid the discriminant of this quadratic order. For $h=7$, the primitive norm solution is $(X,Y)=(5,24)$, and the integrality and normalization test recovers each pair from the other. This is a check on the algebra outside the Markov setting. In the Markov setting the script also compares the two implementations on proper splits of triples generated up to $10^7$.

Principal ideals in quadratic orders have long been used for Markov uniqueness. This note makes no priority claim for the reduction. It supplies neither a second Markov triple nor a proof that the divisibility test always rejects. Finite verification of the original conjecture has already been reported to a much larger bound [4].

1. Ying Zhang, [An elementary proof of uniqueness of Markoff numbers which are prime powers](https://arxiv.org/abs/math/0606283).
2. J. O. Button, [Markoff numbers, principal ideals and continued fraction expansions](https://doi.org/10.1006/jnth.2000.2578), *J. Number Theory* 87 (2001), 77–95.
3. Ying Zhang, [Congruence and uniqueness of certain Markoff numbers](https://doi.org/10.4064/aa128-3-7), *Acta Arithmetica* 128 (2007). This includes results for prime-power forms of $3m-2$ and $3m+2$.
4. [A computational verification of the Markov uniqueness conjecture for $z\le10^{500000}$](https://arxiv.org/abs/2611.01007), 2026.
