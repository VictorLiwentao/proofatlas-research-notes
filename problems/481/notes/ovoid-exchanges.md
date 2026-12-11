---
title: "Covering and perturbing ovoids in even characteristic"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

Let $F=\mathbb F_q$, $q=2^h\ge4$, and fix a nondegenerate alternating form on $F^4$. An ovoid for its symplectic quadrangle meets every totally isotropic projective line once. In this setting these ovoids are projective caps of size $N=q^2+1$. Conversely, every projective ovoid induces a symplectic polarity and can be put in this setting by a projectivity [1]. Comparing several ovoids for **one fixed polarity** is an additional hypothesis on their positions relative to one another.

ProofAtlas #481 asks whether the elliptic quadrics and Suzuki–Tits ovoids exhaust the projective equivalence classes. We investigate three ways of obtaining another ovoid by changing known ones. The arguments establish the following restrictions, whose priority is undetermined.

1. A third ovoid for the fixed polarity has at least $q+1$ points outside the union of any two others.
2. Covering a non-elliptic ovoid by elliptic quadrics for this polarity requires at least $(1-o(1))\sqrt q/2$ quadrics. An explicit bound appears below.
3. In affine norm coordinates on an elliptic quadric, a perturbation of its graph function by values from a translate of a scalar multiple of **any proper subfield** of $F$ can give an ovoid for the fixed polarity only if the perturbation is constant.

### Counting secants

Let $O,O'$ be distinct and take $P\in O'\setminus O$. The $q+1$ isotropic lines through $P$ are tangent to $O$. Each of their contact points is outside $O'$. The remaining $q^2-q$ points of $O$ occur in pairs on secants through $P$: every tangent to $O$ is isotropic [1]. On each such secant at most one point belongs to $O'$, since $P\in O'$ and $O'$ is a cap. Thus
$$|O\cap O'|\le(q^2-q)/2.$$
Applying this twice proves assertion 1.

### Two elliptic quadrics in affine coordinates

Normalize their quadratic forms to have the given polar form. Their difference is the square of a linear form, so distinct quadrics intersect in a plane section, consisting of one point or a conic with $q+1$ points. Choose one common point as $P_\infty$ and its polar plane as the plane at infinity. In a symplectic basis the polar form has paired coordinates $(X_0,Z)$ and $(X,Y)$. With $X_0=1$ either quadric has the form $z=Q(x,y)+c$, where $Q=xy+ax^2+by^2$ is anisotropic: its zeros at infinity would otherwise supply further points in the tangent plane. There is no $Z^2$ term because $P_\infty$ belongs to both quadrics.

Identify the first $(x,y)$-plane with $K=\mathbb F_{q^2}$ so that the first $Q$ is the field norm $N_K$. This binary norm form follows by factoring the anisotropic quadratic over $K$ into conjugate linear factors and absorbing the scalar using norm surjectivity. Write $T:K\to F$ for field trace. The difference between the two affine graph functions is $L(p)^2$ for an affine linear $L:K\to F$. After removing the common points from both quadrics, let $M$ be the bipartite adjacency matrix for orthogonality. Each row and column has degree $d=q+1$: the tangent lines through an outside point meet the opposite ovoid in different points, all outside the intersection. Direct substitution in the polar form gives the cross-edge condition
$$N_K(p-r)=L(r)^2,$$
where $p$ indexes the first graph and $r$ the second. We prove that the singular norm of $M$ on the spaces orthogonal to constants is at most $\lambda=2\sqrt q$.

**One common point.** Here $L$ is a nonzero constant and $M$ is convolution by the norm circle $N_K(v)=c\ne0$. Write $\psi(x)=(-1)^{\operatorname{Tr}_{F/\mathbb F_2}(x)}$. The additive characters $p\mapsto\psi(T(wp))$ diagonalize the convolution. For $w\ne0$ the eigenvalue is
$$-\sum_{s\in F^*}\psi(sc+N_K(w)/s).$$
Indeed insert $q^{-1}\sum_s\psi(s(N_K(v)-c))$ and complete the square by translating $v$ by $\bar w/s$. For $s\ne0$ the sum of $\psi(sN_K(v))$ over $K$ is $-q$, by counting norm fibers. To see the eigenvalue bound directly, substitute $x=sc$ and put $A=cN_K(w)$. On the elliptic curve $y^2+xy=x^3+A^2$, each $x\ne0$ has $1+\psi(x+A/x)$ points above it: divide by $x^2$ and use invariance of the absolute trace under squaring. There is one point above zero and one at infinity. The curve is nonsingular since $A\ne0$. The Hasse bound gives the stated estimate.

**A common conic.** Translate the origins to remove the constant term of the nonconstant $L$, then write $L(r)=T(ar)$ for $a\ne0$. In coordinates $z=ap,w=ar$ the edge condition becomes
$$N_K(z-w)=C\,T(w)^2,\qquad C=N_K(a)\ne0.$$
Both indices run over $K\setminus F$. The second quadratic part, up to scaling, is $N_K(w)+C T(w)^2$ and is anisotropic. The norms of elements of trace one are exactly the $b\in F$ with absolute trace one, by irreducibility of $X^2+X+b$. Hence $C$ has absolute trace zero. Choose $k\in F$ with $k^2+k=C$, so $k\notin\{0,1\}$. Relabel the second copy by $w'=w+kT(w)$, an involution preserving trace. Expanding the norm shows that the condition is now
$$\frac{N_K(z-w')}{T(z)T(w')}=k.$$
This is the finite upper half-plane graph in characteristic two: in a basis $1,\theta$ with $T(\theta)=1$, the imaginary coordinate used by Evans is exactly $T(z)$. Evans proves that for $k\notin\{0,1\}$ the graph is connected and all eigenvalues on the complement of constants have absolute value at most $2\sqrt q$ [2]. Relabeling one side preserves the singular values. This proves the bound in both cases.

### How many quadrics are needed?

Let $O$ be covered by $r$ distinct elliptic quadrics $E_i$ for its polarity, with $O$ different from each. Assign each point to one covering quadric, forming disjoint parts of sizes $a_i$. Take two parts, removing from each the common points of the corresponding quadrics. What remains has no cross-edge: distinct points of $O$ are never orthogonal. For subsets of sizes $u,v$ on sides of size $n$ with no edge, orthogonal projection off the constants and Cauchy–Schwarz give
$$ d uv/n\le\lambda\sqrt{uv},\qquad uv\le (\lambda n/d)^2.$$
Put $b_i=\max(0,a_i-d)$ and $J=2\sqrt q\,q^2/(q+1)$. At most $d$ points were removed per part and $n\le q^2$, so $b_i b_j\le J^2$ for all distinct $i,j$.

We claim
$$r\ge\max\left(3,\frac{q^2+1}{q+1+2\sqrt q\,q^2/(q+1)}\right).$$
The counting argument already gives $r\ge3$, sufficient for $q=4$. For $q\ge8$, $J>3d$. If $r<N/(d+J)$ then $S=\sum b_i\ge N-rd>3N/4$. Order the $b_i$ decreasingly. The intersection bound gives $S/r\le b_1\le N/2<2S/3\le S(1-1/r)$. The quadratic $x(S-x)/(r-1)$ is at least $(S/r)^2$ throughout this interval. Consequently $J^2\ge b_1b_2\ge b_1(S-b_1)/(r-1)\ge(S/r)^2$. This implies $N\le r(d+J)$, a contradiction.

### Perturbations with values in a proper subfield

Work with the graph $z=N_K(p)+h(p)$, augmented by $P_\infty$. Assume it is an ovoid for the fixed polarity. First bound the number $r$ of distinct values of a nonconstant $h$. In the partition into its fibers, two different fibers of relative sizes $u,v$ give an edge-free pair in the norm-circle graph of radius equal to the sum of the two values. Keeping the exact norms of the centered indicators in the preceding spectral argument gives
$$uv\le \rho^2(1-u)(1-v),\qquad \rho=2\sqrt q/(q+1).$$
For the largest relative size $u$, sum over the other fibers, then cancel $1-u>0$. This gives $u\le\rho^2(r-2+u)$. Using $u\ge1/r$ gives $r\ge1+1/\rho$. In particular, if $q=s^e$, $e\ge3$, then $r>s$, since $s^{3/2}/2\ge s-1$ for $s\ge2$. This excludes perturbations with values in a translate of $a\mathbb F_s$.

The remaining case is $q=s^2$. Subtract a constant so that the range of $h$ lies in $a\mathbb F_s$, $a\ne0$. For $t\ne0$ let $f_t(p)=\psi(th(p))$. For each $p$ the affine planes parallel to its tangent plane give
$$\sum_{u\in K}\psi(tN_K(u))f_t(p+u)=-q f_t(p). \tag{1}$$
Indeed the expression $N_K(u)+h(p+u)+h(p)$ takes value zero only at $u=0$; a level plane at value $c\ne0$ meets the graph in $q+1$ points. To verify the latter, the pole of the plane under the fixed polarity is the affine point on the same vertical line as the graph point at $p$, displaced by $c$. It lies outside the ovoid. Each of the $q+1$ isotropic lines through that pole accounts for one distinct ovoid point. The level plane excludes $P_\infty$. Summing the additive character gives (1).

The kernel on the left of (1) has eigenvalue $-q\psi(N_K(w)/t)$ on the character indexed by $w$, by the same completion of the square as above. Therefore
$$\widehat f_t(w)\ne0\quad\Longrightarrow\quad
\operatorname{Tr}_{F/\mathbb F_2}(N_K(w)/t)=0. \tag{2}$$
The orthogonal complement of $a\mathbb F_s$ under absolute trace pairing is $D=a^{-1}\mathbb F_s$: the relative trace $F\to\mathbb F_s$ has kernel $\mathbb F_s$ in this quadratic extension. Thus $f_t$ is unchanged when $t$ varies through $t+D$.

We need one elementary field fact. For any coset $U=t+D$ other than $D$, its elementwise reciprocals span $F$ over $\mathbb F_2$. After scaling, $U$ is the set of elements of relative trace one: $aU$ has fixed nonzero relative trace, by which we divide. For such an element $x$, $1+1/x=x^{s-1}$. As $x$ varies, this runs bijectively over the norm-one subgroup $H$ of $F^*$ with its identity omitted. The span of $1+H$ is the span of the differences of pairs of elements of $H$, and thus is nonzero and stable under multiplication by $H$. The subring generated by $H$ is the whole field $F$, since $|H|=s+1$ exceeds the size of every proper subfield. Hence this span is $F$, proving the fact.

For $t\notin D$, apply (2) throughout its coset. Nondegeneracy of the trace pairing forces $N_K(w)=0$ at every supported frequency, hence $w=0$. It follows that $f_t$ is constant. For $t\in D$ it is identically one by construction. Since the characters for all $t$ distinguish the values of $h$, the perturbation is constant. This proves assertion 3.

### Finite checks

The accompanying Python script checks the conic-case relabeling for every vertex pair and every permissible distance at $q=4,8,16$. It also checks (2) for every frequency of the Suzuki–Tits graph $z=x^6+xy+y^4$ over the eight-element field, and the reciprocal-span calculation on every nonzero quadratic-subfield coset at $q=4,16,64,256$. All calculations use exact field arithmetic. The arguments above apply without these size limits.

### Scope and sources

These restrictions apply equally to a hypothetical third family and to Suzuki–Tits ovoids in a common symplectic model. The conjecture would require a classification of the unrestricted graph functions or a counterexample outside both known families. Neither the existence of a small covering nor a subfield constraint is part of its hypotheses.

1. N. S. N. Sastry and R. P. Shukla, *Ovoidal fibrations in PG(3,q), q even*, introduction for the symplectic interpretation and tangent planes. [Primary source](https://arxiv.org/abs/1704.06024).
2. R. Evans, *Spherical functions for finite upper half planes with characteristic 2*, Finite Fields and Their Applications 1 (1995), 376–394. [Paper](https://mathweb.ucsd.edu/~revans/spherical.pdf) · [DOI](https://doi.org/10.1006/ffta.1995.1028).
3. W. E. Cherowitzo, *Constructing the Tits ovoid from an elliptic quadric*. This is a different construction via a plane representation and oval derivation. [Paper](https://doi.org/10.2140/iig.2008.8.73).
