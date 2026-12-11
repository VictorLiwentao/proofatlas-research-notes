---
title: "A finite quotient obstruction for the three-power relation"
subtitle: "Research note on Remeslennikov’s conjecture · ProofAtlas 487"
date: "December 2026"
geometry: margin=1in
fontsize: 11pt
---

# The question

If a finitely generated residually finite group $G$ has the same profinite completion as the free group $F_n$, for $2\le n<\infty$, must $G$ be free? This is the free-group case of Conjecture 1.2 in Morales [1]. Jaikin-Zapirain, Souza and Zalesskii still describe the absolute question as open in 2026 [2]. The argument below eliminates one family and all its quotients. The general question remains unresolved here.

Write $\widehat G$ for the inverse limit of the finite quotients of $G$. Under the hypotheses of the question it would suffice to construct a discrete epimorphism $G\to F_n$. Such a map induces a surjection of the completions. A surjective endomorphism of a finitely generated profinite group is injective: inverse image permutes its finite set of open normal subgroups of each given index, so its kernel lies in every open normal subgroup. The induced map is therefore an isomorphism, and residual finiteness makes the original kernel trivial. The missing step is constructing the discrete epimorphism.

# A candidate that passes many tests

Let $p,q,r$ be distinct primes and put
$$
 B=\langle a,b,c\mid a^p b^q c^r=1\rangle .
$$
Its abelianization is $\mathbb Z^2$, since $(p,q,r)$ is primitive. Lyndon and Schützenberger [3] imply that in a free group every solution of this equation generates a cyclic subgroup. Hence $B$ has no epimorphism onto $F_2$.

For any finite group $H$ whose order omits at least one of $p,q,r$,
$$
 |\operatorname{Hom}(B,H)|=|H|^2=|\operatorname{Hom}(F_2,H)|.
$$
Indeed, prescribe the other two variables. The remaining power is uniquely specified, and taking that power is a bijection on $H$ because its exponent is coprime to $|H|$. The power map need not be a homomorphism. The same count holds for every finite nilpotent $H$, by applying the count to each Sylow direct factor. For any prescribed size bound, choosing $r$ greater than the bound also gives equality for every target up to that size. These assertions hold unchanged for the residually finite quotient of $B$ obtained by dividing by the intersection of all kernels of maps to finite groups.

# A finite quotient missing from the entire family of quotients of B

**Proposition.** For each triple $p,q,r$ there is a finite two-generated metabelian group $D$ onto which $B$ does not surject. Consequently no quotient of $B$ has profinite completion isomorphic to $\widehat F_n$ for any $n\ge2$.

The distinction between a count and a missing quotient matters here. A surplus of maps from $B$ to a finite target might disappear after adding more relations. A missing quotient stays missing.

**Construction.** Set $m=pqr$, choose a prime $\ell\nmid m$, and choose a finite field $k$ of characteristic $\ell$ containing primitive $p$-th, $q$-th and $r$-th roots of unity. For instance one may take $|k|=\ell^{\varphi(m)}$. Let
$$
 R=k[X,Y]/(X,Y)^2,\qquad J=(X,Y)R,\qquad M=m\ell.
$$
Here $J$ is a two-dimensional $k$-vector space and $J^2=0$. Use the finite affine group $T=R\rtimes R^\times$, with product $(v,s)(w,t)=(v+sw,st)$. It is metabelian since both its translation subgroup and its scalar quotient are abelian.

Let $F=F(x,y)$ and $E=F^{\rm ab}/M F^{\rm ab}\cong (\mathbb Z/M)^2$. Define $D$ as the image of the diagonal map
$$
 F\longrightarrow E\times\prod_{h\in\operatorname{Hom}(F,T)} T
$$
using the canonical projection to $E$ and all the maps $h$ on the other factors. This finite, two-generated metabelian group projects onto $E$. Every map $F\to T$ factors through $D$. These are the only properties of the construction used below.

**Proof.** Suppose $B$ surjects onto $D$. The composite $B\to D\to E$ induces an isomorphism $B^{\rm ab}/M B^{\rm ab}\simeq E$ by surjectivity and equality of the finite orders. We may thus prescribe characters of $E$ on the three marked elements $a,b,c$ by imposing their single additive relation and exponent $M$.

Write $p_1=p,p_2=q,p_3=r$, and use subscripts $1,2,3$ for $a,b,c$. Choose $\lambda_i\in k^\times$ of order exactly $p_i$. Set
$$
 L_1=X,\quad L_2=Y,\quad L_3=-(pX+qY)/r.
$$
The three vectors in $J$ have exactly one linear dependence up to scale, with coefficients $(p,q,r)$. The assignments $s_i=\lambda_i(1+L_i)$ define a character $E\to R^\times$. In fact $s_i^M=1$ and $\prod_i s_i^{p_i}=1$, by $J^2=0$ and $\sum_i p_i L_i=0$.

Pull this scalar character back to $F$ via $D$. Let $\mu_x,\mu_y\in k^\times$ be its values on $x,y$ reduced modulo $J$. Choose $(t_x,t_y)\in k^2$ outside the one-dimensional span of $(\mu_x-1,\mu_y-1)$. The latter vector is nonzero since the reduced character has a nontrivial value on $a$. Since $F$ is free, we can send its two generators to affine maps with the prescribed scalars and with translation parts $t_x,t_y$ in $k\subset R$. The resulting map $F\to T$ factors through $D$. Its scalar part on $D$ is precisely the prescribed character, since the two scalar maps agree after pullback along $F\twoheadrightarrow D$.

Write $(v_i,s_i)$ for the images in $T$ of $a,b,c$, and $z_i=v_i\bmod J$. Since $s_i-1$ is a unit, the translation part of the $p_i$-th power is
$$
 v_i\frac{s_i^{p_i}-1}{s_i-1}=\frac{p_i z_i}{\lambda_i-1}L_i\in J .
$$
The scalar parts of these powers are $1$ modulo $J$ and hence act trivially on $J$. Taking the translation part of the defining relation now gives
$$
 \sum_i p_i\frac{z_i}{\lambda_i-1} L_i=0.
$$
Uniqueness of the linear dependence implies $z_i=t(\lambda_i-1)$ for one common $t\in k$. After reduction to the affine group over $k$, all three marked elements therefore fix the same point $-t$. They generate the image of $D$, so the images of $x,y$ also fix $-t$. This would give $(t_x,t_y)=t(\mu_x-1,\mu_y-1)$, contrary to their choice.

Thus $D$ is a quotient of $F_2$ and is missing from $B$. It is a quotient of every $F_n$ for $n\ge2$. Any profinite completion isomorphic to $\widehat F_n$ admits a continuous surjection onto $D$ which restricts to a surjection on the dense discrete group. This proves the proposition.

# A smaller witness for distinguishing the groups themselves

There is a simpler calculation if the goal is only to distinguish $B$ from $F_2$. Let $Q=|k|$ and take $H=(k,+)\rtimes C_m$ with $C_m$ acting as the subgroup of $k^\times$ of order $m$. Then
$$
 |\operatorname{Hom}(B,H)|=|H|^2+
 (p-1)(q-1)(r-1)(Q^3-Q^2).
$$
In the cyclic quotient there are $m^2$ solutions because the three exponents have gcd one. Each lift imposes one scalar linear equation in three translations. It has $Q^2$ solutions unless all three coefficients vanish. The coefficient coming from an exponent $d$ with scalar $s$ is a nonzero factor times $1+s+\cdots+s^{d-1}$. This vanishes exactly when $s$ is a nontrivial $d$-th root of unity. All three coefficients vanish for exactly $(p-1)(q-1)(r-1)$ scalar triples, each of which lifts in $Q^3$ ways. For $(2,3,5)$ and $k=\mathbb F_{31}$ the count is 1,095,540 against 864,900 for $F_2$. The accompanying Python script independently enumerates the power distributions and checks the count.

# Returning to arbitrary relators

A reduction isolates the compatibility that the three-power candidates lack. Fix $n\ge2$. A counterexample of rank $n$ exists **if and only if** there are a fixed finite generating set of size $d$ and an increasing sequence of finite relator sets $S_j\subset F_d$ with both properties below. Put $P_j=F_d/\langle\!\langle S_j\rangle\!\rangle$.

1. $P_1$ admits no epimorphism onto $F_n$.
2. For each $j$, every finite group of order at most $j$ is a quotient of $P_j$ exactly when it is a quotient of $F_n$.

**Forward direction.** Present a counterexample as $G=F_d/\langle\!\langle S\rangle\!\rangle$. It has no epimorphism onto $F_n$ by the reduction in the first section. A finite subset of $S$ already cuts out all its solutions in $F_n^d$. Here is a direct reason for this last fact. Embed $F_n$ in $\mathrm{SL}_2(\mathbb Z)$ using the classical free subgroup generated by the upper and lower unipotents with off-diagonal entry 2, and the fact that $F_2$ contains $F_n$. In $d$ generic determinant-one matrices, the entries of $w-I$ for $w\in S$ are integer polynomials, since inverses are adjugates. The coordinate ring is Noetherian, so the ideal generated by those entries is generated by entries from a finite subset of the original words. For tuples in $F_n^d$, satisfaction of those finitely many words forces satisfaction of them all. Include that subset in $S_1$.

At stage $j$ there are finitely many maps from $F_d$ into representatives of the groups of order at most $j$. For every such map failing a relation in $S$, add one failed relation; retain all earlier relations. Now exactly the same maps into these targets descend from $P_j$ as from $G$. In particular the required finite quotient sets agree.

**Reverse direction.** Take $P=F_d/\langle\!\langle\bigcup_j S_j\rangle\!\rangle$. If a finite $H$ is a quotient of $F_n$, for all sufficiently large $j$ there is a surjection $F_d\to H$ annihilating $S_j$. These maps form nested nonempty subsets of the finite set of epimorphisms $F_d\to H$, so one annihilates the union. If $H$ is not a quotient of $F_n$, a sufficiently large stage already excludes it. Dividing $P$ by its finite residual preserves exactly these finite quotients and preserves the absence of an epimorphism to $F_n$.

For completeness, having the same finite quotients implies isomorphic completions for finitely generated groups. For either completion take its nested characteristic open subgroups obtained by intersecting all open normal subgroups of index at most $j$. From the other completion there is a nonempty finite set of continuous surjections to each quotient in this tower. The finite branching tree of compatible finite strings has arbitrarily long branches, by projecting a surjection from any higher level. An infinite branch gives a surjection to the inverse limit by compactness. The two resulting surjections in opposite directions are isomorphisms by Hopficity. Thus the residually finite quotient just constructed would be a counterexample.

The requirement of increasing relator sets is essential to this proof. Choosing a different prime $r$ at every stage gives good bounded tests, but offers no such compatible sequence. In particular the proposition shows that starting any proposed sequence with the three-power relation on the three generators already makes the second requirement impossible at sufficiently large $j$.

# Scope of the obstruction

The decisive step uses three prescribed finite-order scalar values and a unique dependence among their first-order variations. The hypotheses of #487 supply no marked relation of this type. More generally, even all finite *solvable* tests cannot recognize a free group among finitely generated residually finite groups. For example $F_2\times A_5$ has exactly the same maps to each finite solvable group as $F_2$, since $A_5$ is perfect. It is nonfree and residually finite; its $A_5$ factor is detected by nonsolvable targets. This does not give a counterexample to #487.

The proposition provides an explicit obstruction within a candidate family. No claim of publication priority or of a resolution of the general conjecture is made.

# Sources

1. Ismael Morales, [On the profinite rigidity of free and surface groups](https://doi.org/10.1007/s00208-023-02785-6), *Mathematische Annalen* 390 (2024), 1507–1540. Conjecture 1.2 and Corollary D distinguish the absolute question from its solution within an abelian hierarchy.
2. Andrei Jaikin-Zapirain, Henrique Souza and Pavel Zalesskii, [Profinite detection of free products and free factors](https://arxiv.org/abs/2603.16674), 2026. Their Theorem 1.1 assumes subgroup separability and a specific graph-of-groups decomposition.
3. R. C. Lyndon and M. P. Schützenberger, [The equation $a^M=b^Nc^P$ in a free group](https://doi.org/10.1307/mmj/1028998766), *Michigan Mathematical Journal* 9 (1962), 289–298.
4. [ProofAtlas Top 500](https://www.proofatlas.ai/open-problems/), entry 487 in the December 5, 2026 snapshot.
