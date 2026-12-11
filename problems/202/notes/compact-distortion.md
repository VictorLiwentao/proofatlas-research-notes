---
title: "Compact distortions of a Hilbert metric in the rotation problem"
subtitle: "Research note on ProofAtlas 202"
date: "December 11, 2026"
geometry: margin=1in
fontsize: 11pt
---

# The question

Must every infinite-dimensional separable real Banach space whose surjective linear isometries act transitively on its unit sphere be linearly isometric to Hilbert space? This is the Banach–Mazur rotation problem. Even the hypothesis that there exists an equivalent Hilbert norm adds information not present in the question. For the distinction between transitivity, almost transitivity and microtransitivity, see [Cabello Sánchez, Ferenczi and Randrianantoanina](https://arxiv.org/abs/2012.08344).

The main deduction here treats a space with an equivalent Hilbert norm. Think of the reference metric as an instrument for measuring distortions: after discarding a finite-dimensional part, how far can an isometry of the given Banach norm change the reference inner product? A bound tending uniformly to zero suffices, with no prescribed decay rate. We also prove a condition under which uniformity follows from group topology. The conclusions below are restricted results; priority for their particular formulations has not been established. Miglioli proves related fixed-point and rotation theorems with Schatten bounds. [Miglioli, Theorems 3.4, 3.7 and 3.17](https://arxiv.org/abs/2002.08922)

# An orbit criterion

Let $H$ be a separable real Hilbert space. Let $G$ be a group of invertible operators with $M=\sup_{g\in G}\|g\|<\infty$. This also bounds all the inverses. All operator norms, adjoints and orthogonality here use the reference Hilbert metric. Put $D_g=g^*g-I$, and $s_j(T)=\inf\{\|T-R\|:\operatorname{rank}R<j\}$. Write WOT for convergence of all matrix coefficients.

**Proposition.** The following are equivalent.

1. There exists a positive boundedly invertible $A$ with $A-I$ compact such that $g^*Ag=A$ for every $g$.
2. The weak operator closure of $\{D_g:g\in G\}$ consists of compact operators.
3. $\lim_{j\to\infty}\sup_{g\in G}s_j(D_g)=0$.

Consequently if $G$ acts almost transitively on the unit sphere of an equivalent Banach norm $N$, any of these conditions gives $N(x)^2=c\langle Ax,x\rangle$ for a constant $c>0$.

**Proof.** From (1), $D_g=(A-I)-g^*(A-I)g$. Replacing $A-I$ by one rank-$r$ approximation of error $\eta$ approximates every $D_g$ by an operator of rank at most $2r$ and error at most $(1+M^2)\eta$. This proves (3).

For (3) implies (2), at a specified accuracy write each $D_g$ as a uniformly bounded operator of rank at most $r$ plus an error of norm at most $\eta$, with common $r$. Both bounded families have WOT cluster points along a subnet of any convergent net. Rank at most $r$ is WOT closed, as seen by testing all $(r+1)$-rowed minors of matrix coefficients. The norm ball of radius $\eta$ is WOT closed as well. Thus every WOT limit is within $\eta$ of rank at most $r$. Taking arbitrary accuracies gives compactness.

For (2) implies (1), let $Q$ be the WOT closure of $\{g^*g:g\in G\}$. This is compact by boundedness, is invariant under congruences, and lies between $M^{-2}I$ and $M^2 I$ in operator order. By hypothesis $Q\subset I+\mathcal K(H)$, which is separable for the operator norm. Select a minimal nonempty WOT-compact invariant subset $P\subset Q$ by the nested compact set property and Zorn's lemma.

For every $\varepsilon>0$, countably many norm-closed balls of radius $\varepsilon$ cover $P$. Their intersections with $P$ are WOT closed. By the Baire theorem some such intersection contains a nonempty relatively WOT-open set $U$ of norm diameter at most $2\varepsilon$. Every orbit in $P$ is WOT dense by minimality; the translates of $U$ cover $P$ and a finite number suffice. A congruence is $M^2$-Lipschitz in norm, so $P$ is norm totally bounded. It is also norm closed, and hence norm compact.

Use the equivalent invariant distance $d(A,B)=\sup_{g\in G}\|g^*(A-B)g\|$ on $P$. The group of surjective isometries of a compact metric space is compact in the uniform topology (equicontinuity plus compactness, applied also to inverses). Average any orbit point against Haar probability on the closure of the congruence action in this group. The orbit map into $P$ is norm continuous, so the operator-valued integral exists in norm. It is fixed under every original congruence, stays between the same positive bounds, and differs from $I$ by a compact operator since $\mathcal K(H)$ is norm closed. This gives (1).

Finally $x\mapsto\langle Ax,x\rangle$ is continuous and invariant, so it is constant on the $N$-unit sphere if that sphere has a dense orbit. Homogeneity gives the assertion.

# Two ways to use the criterion

**Sandwich by two ellipsoids.** Suppose, in reference coordinates, that for a positive compact operator $K$,
$$ |x|^2\le N(x)^2\le |x|^2+\langle Kx,x\rangle . $$
Every $N$-isometry satisfies $-g^*Kg\le D_g\le K$. At a WOT cluster point $D$ pass to a further subnet on which $g^*Kg$ converges to $L$. This limit is positive compact: approximating $K$ by finite-rank operators approximates all its congruences uniformly with bounded rank, as in the proposition. Therefore $-L\le D\le K$. To see directly that $D$ is compact, choose a finite-rank orthogonal projection $P$ with both compressions of $L$ and $K$ to $I-P$ small in norm. The order bounds imply the same for the compression of the self-adjoint $D$. The rest of $D$ has finite rank. This proves (2), and almost transitivity now gives an inner-product norm. An arbitrary positive coercive lower ellipsoid can first be made the reference metric by a change of coordinates.

**From individual compactness to uniform approximation.** Suppose $G$ is a Polish group in the strong operator topology, for example the full isometry group of an equivalent separable Banach norm. Suppose every $D_g$ is compact. Then for every $\varepsilon>0$ there is an identity neighborhood $U$ with $\|D_u\|<\varepsilon$ for $u\in U$. Indeed the map $g\mapsto D_g$ is Borel into the norm-separable space of self-adjoint compact operators. Distances to fixed operators are Borel by taking suprema of absolute matrix coefficients on a countable dense subset of the unit ball. Cover its range by countably many balls of diameter less than $\varepsilon/M^2$. Some preimage $B$ is nonmeagre. By the Baire category group theorem of Pettis, $BB^{-1}$ contains an identity neighborhood. For $g,h\in B$,
$$ D_{gh^{-1}}=(h^{-1})^*(D_g-D_h)h^{-1}, $$
which proves the assertion.

Assume in addition that for every identity neighborhood $U$ there is a finite set $F\subset G$ with $G=UFU$ (Roelcke precompactness). If $g=u f v$ in such a cover, then
$$ D_g=v^*f^*D_u f v+v^*D_fv+D_v. $$
The first and last terms together have norm at most $(M^4+1)\varepsilon$. The middle terms have uniformly good finite-rank approximations since $F$ is finite, all $D_f$ are compact, and $\|v\|\le M$. Arbitrarily small $\varepsilon$ proves (3). This additional group hypothesis thus converts individual compactness into the required uniformity.

**Check on the decay rate.** On $\ell_2\oplus\ell_2$, let $A$ have eigenvalues $1+1/\log(j+1)$ on the first summand and one on the second. The conjugate orthogonal group $A^{-1/2}O(H)A^{1/2}$ preserves $A$. Conjugating the unitary that swaps the two summands gives a group member whose distortion has eigenvalues $d_j$ and $-d_j/(1+d_j)$, where $d_j=1/\log(j+1)$. These do not belong to any finite Schatten class. The example tests the difference between the hypotheses for a fixed reference metric; the preserved norm itself is Hilbertian.

# A test before a reference Hilbert norm is available

The same compactness argument can be phrased on the original Banach space. Let $X$ be separable, let $G$ act almost transitively by surjective linear isometries, and let $b$ be a bounded positive symmetric bilinear form on $X$. It is allowed to be degenerate. Take $Q$ to be the closure, under pointwise convergence on pairs, of the forms $b(g\cdot,g\cdot)$. This closure is compact: it is a closed subset of a product of bounded real intervals, and pointwise limits retain the uniform bound and bilinearity.

Suppose $Q$ is separable for the norm of bilinear forms, and there are finitely many vectors $x_1,\ldots,x_r$ with
$$ \inf_{g\in G}\sum_i b(gx_i,gx_i)>0. $$
Then $X$ is isometrically Hilbert. Indeed the Baire and minimal-set argument above applies with Lipschitz constant one, since congruences by isometries preserve the bilinear-form norm. The resulting average is an invariant bounded positive form. The displayed lower bound passes first to the pointwise closure and then to the average, so the average is nonzero. Its quadratic form is a positive constant on the unit sphere by almost transitivity, hence recovers the norm on the whole space. There is no completeness issue since the original norm is complete.

This finite test is equivalent to exclusion of the zero form from $Q$. To see the reverse implication, a basic neighborhood of zero disjoint from the orbit tests finitely many matrix coefficients; positivity gives $|b_g(u,v)|^2\le b_g(u,u)b_g(v,v)$, so the sum of the finitely many corresponding diagonal tests is bounded away from zero. The test identifies precisely how this approach can fail on a putative counterexample: every such positive form has either zero among its pointwise orbit limits or a closure that is nonseparable in bilinear-form norm.

# The gap in the rotation problem

An arbitrary equivalent Hilbert metric on a Hilbert space need not have compact distortions. For example take the norm to be the ordinary Hilbert norm, and use a reference inner product with weights one and two on two infinite-dimensional summands. Swapping them is an isometry of the given norm and changes the reference metric on an infinite-dimensional subspace by a fixed factor. Transitivity therefore cannot impose compactness for an arbitrarily fixed metric. The missing step is to construct an appropriate metric from the given norm and its group, or find a transitive non-Hilbert space. In particular these arguments do not prove that a space satisfying only the original hypotheses even admits an equivalent Hilbert norm.
