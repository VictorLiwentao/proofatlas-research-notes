---
title: "Projective lines and collision orders in the planar central-configuration problem"
subtitle: "Research notes on ProofAtlas 323"
date: "December 11, 2026"
geometry: margin=1in
fontsize: 11pt
---

# The problem and two obstructions

Smale's sixth problem asks whether fixed strictly positive masses admit only finitely many planar Newtonian central configurations, up to the usual similarities. Write $V=\{z\in\mathbb C^n:\sum m_i z_i=0\}$. Translation is removed by centering and complex projectivization removes rotations and positive dilations. Reflection only adds a finite identification. Work off the collision hyperplanes in $\mathbb P(V)$. The central configurations are the critical points of the normalized potential
$$ U([z])=\Big(\sum_i m_i |z_i|^2\Big)^{1/2}
              \sum_{i<j}\frac{m_i m_j}{|z_i-z_j|}. $$
This follows by restricting the ordinary potential to the mass unit sphere and applying Lagrange multipliers there.

We prove two necessary restrictions on an infinite family. First, **each complex projective line of planar shapes contains only finitely many central configurations**, for every $n$ and all positive masses. Second, **the compactified algebraic continuation of a family must have a triple collision on at least one of its two complex coordinate projections**. A divisor inequality below counts the multiplicities that must occur at such points. These are obstructions to constructions of infinite families. They do not decide the unrestricted finiteness question.

The use of algebraic continuations and orders at singular configurations belongs to existing work on this problem. The four-body theorem is due to Hampton and Moeckel; Albouy and Kaloshin developed the algebraic-curve method for five bodies. Recent five-body preprints are specific to that body count. Priority for the particular statements in this note has not been established. [Smale](https://doi.org/10.1007/BF03025291) · [Hampton–Moeckel](https://doi.org/10.1007/s00222-005-0461-0) · [Albouy–Kaloshin](https://doi.org/10.4007/annals.2012.176.1.10) · [Chen–Tong](https://arxiv.org/abs/2610.16107)

# A spherical potential with finitely many stationary points

**Lemma.** On the unit two-sphere, the sum of inverse Euclidean chord lengths to at least three distinct point sources, with positive strengths, has only finitely many critical points off the sources.

**Proof.** In a stereographic chart the potential, up to constant factors absorbed into positive coefficients, is
$$ U=\sqrt{1+zw}\sum_i \frac{c_i}{\sqrt{(z-a_i)(w-\bar a_i)}} ,\qquad w=\bar z $$
on the real sphere. Start with a chart in which all sources are finite and nonzero. The set of stationary points is semialgebraic. If it were infinite it would contain a nonconstant real algebraic arc (by Nash cell decomposition). Complexify the arc, normalize its projective algebraic curve, and pass to a finite cover to take the square roots used on the arc. The functions $z,w$ extend meromorphically and both are nonconstant, since they are conjugate on the arc. The two complex derivative identities extend from that arc. The curve is not contained in $1+zw=0$.

After clearing the common factor in $\partial_z U$, the first identity is
$$ \sum_i \frac{c_i(1+a_i w)}
 {(z-a_i)\sqrt{(z-a_i)(w-\bar a_i)}}=0 . $$
The second interchanges $z$ and $w$ and conjugates the source coordinates. All orders below are orders in a local uniformizer. Charts at the finitely many points over sources can be chosen by rotating the sphere so coordinates under examination are finite and sources are nonzero. The matching condition $1+zw=0$ is invariant under the induced coordinate transformations.

Take a point on the curve over $z=a_i$. If $w$ is not a conjugate source, only the $i$ term diverges in the *second* identity, since $1+a_i\bar a_i\ne0$. This is impossible. If $w=\bar a_i$, only the same term is singular in the first identity and its numerator is nonzero. Suppose therefore that $w=\bar a_j$ for $j\ne i$, and let $u,v>0$ be the vanishing orders at those two sources. If $1+a_i\bar a_j\ne0$, the divergent orders in the first identity are $-3u/2$ and $-v/2$. In the second they are $-u/2$ and $-3v/2$. Cancellation would require both $3u=v$ and $u=3v$, an impossibility. Hence $1+a_i\bar a_j=0$. The first numerator for $i$ now vanishes to order $v$, while that for $j$ remains nonzero. Cancellation requires $v-3u/2=-v/2$, or $u=v$.

In particular, every source must have an antipodal source since the meromorphic $z$ map is surjective. Define $h=-1/w$ in the original chart. For each $a_i$, the fibers of $z$ and $h$ over $a_i$ agree, including multiplicities. The forward inclusion and multiplicities were just proved. The reverse follows by applying the same argument to $w$ at the conjugate of the antipodal source. For distinct source values $a,b$ the meromorphic function
$$ \frac{(z-a)/(z-b)}{(h-a)/(h-b)} $$
has zero divisor and pole divisor both empty. It is constant on the connected compact curve. Over a third source value it equals one, so $z=h$ identically. This would force $1+z\bar z=0$ on the physical arc. The contradiction proves the lemma.

Three distinct sources matter: two equal antipodal sources have a whole equator of stationary points.

**Application to planar shapes.** Take an orthonormal mass-coordinate basis of a two-dimensional complex subspace of $V$. In homogeneous coordinates $[s:t]$ every difference of positions is a linear form $L_{ij}(s,t)$. If any is identically zero there are no collision-free configurations on the line. Otherwise the term $\sqrt{|s|^2+|t|^2}/|L_{ij}|$ is a positive constant divided by chordal distance on the projective sphere to the zero of $L_{ij}$. Combine coincident sources by adding their positive strengths.

There are at least three distinct sources. The restrictions of all coordinate differences span the two-dimensional dual: a vector killed by all of them represents a common translation and, by centering, is zero. Thus the restrictions of the individual position coordinates do not all lie in one affine line of the dual. Three affinely noncollinear such coordinates have three pairwise nonproportional differences. The lemma applies to the restricted potential. Every critical point of the full potential lying on this line is a critical point of its restriction. This proves the first obstruction. In particular two fixed centered planar clusters cannot furnish a continuum merely by varying their relative complex scale and rotation.

# A divisor count for arbitrary algebraic families

Suppose there is a nonconstant arc of central shapes. As above choose a compact normalized algebraic curve $C$ by complexifying a Nash arc, including a finite cover for the algebraic roots as needed. Let $z,w:C\to\mathbb P(V)$ be its position and conjugate-position maps (the real masses identify the conjugate space). The projective maps on a smooth complete curve have no indeterminacy. Put $d_z=\deg z^*\mathcal O(1)$ and similarly $d_w$. Both are positive. For each edge $e=ij$ let $L_e(z)=z_i-z_j$, $c_e=m_i m_j$, and let $K=\sum_i m_i z_i w_i$. As sections on $C$, their degrees are respectively $d_z$ for $L_e(z)$, $d_w$ for $L_e(w)$ and $d_z+d_w$ for $K$. None vanishes identically, as seen on the real arc. Compute orders using holomorphic nonvanishing local frames for the line bundles. At a point $p$ write
$$ u_e=\operatorname{ord}_p L_e(z),\quad v_e=\operatorname{ord}_p L_e(w),\quad k=\operatorname{ord}_p K. $$

The normalized potential takes a common value $U_0>0$ on the arc since every point is critical. Differentiating in the full position space and continuing algebraically gives the covector identity on $V$
$$ U_0 K_z=\sum_e c_e\frac{K^{3/2}}{L_e(z)\sqrt{L_e(z)L_e(w)}}\,dL_e , $$
and its counterpart with $z,w$ interchanged. Here $K_z$ is the linear functional with coefficients $m_i w_i$, restricted to $V$. These identities follow from stationarity of the degree-zero normalized potential in local projective coordinates and its homogeneity in the lifts. They are identities of local branches; local changes of frame multiply by common nonzero factors. In the first identity, the order of the scalar coefficient at $e$ is $(3k-3u_e-v_e)/2$, and in the second it is $(3k-u_e-3v_e)/2$. Both left sides are regular at $p$.

Call $p$ good if neither projection has three coincident bodies there. The edges of positive $u_e$ form a matching, as do the edges of positive $v_e$. We claim
$$ \max_e\{3u_e+v_e,\ u_e+3v_e\}\le 3k\qquad(p\text{ good}). $$
If the maximum $H$ exceeded $3k$, interchange the two sides so the first expression attains it. In the first identity the leading coefficients of the most singular terms would give a nontrivial dependence among the $dL_e$ on edges with $3u_e+v_e=H$. Any dependent set of these difference covectors contains a graph cycle. Indeed oriented incidence vectors on a forest are independent by deleting leaves. Restricting to $V$ adds no dependencies because their coordinate sums are zero, whereas the annihilator of $V$ is spanned by the positive mass vector.

In the union of two matchings every cycle alternates between edges belonging only to the first and only to the second; shared edges are isolated components. A second-only edge on this cycle has $u_e=0$ and $v_e=H$, so $u_e+3v_e=3H>H$. This contradicts the choice of $H$.

In particular $u_e,v_e\le k$ at every good point, and at most $2\lfloor n/2\rfloor$ of these orders are positive there. Write $N=\binom n2$. Taking degrees of the sections gives
$$ \sum_{p\ \mathrm{not\ good}}\sum_e(u_e+v_e)
 \ \ge\ \big(N-2\lfloor n/2\rfloor\big)(d_z+d_w). $$
The right side is positive for $n\ge3$. A family thus necessarily reaches a complex projective triple collision. As a check, for three centered bodies a triple coincidence would be the zero vector, which does not define a shape, so the inequality excludes an infinite family outright in that classical case.

# One-sided triple collisions

A further restriction is available when $z$ has collisions at $p$ but $w$ has none. Then $k=0$. Indeed if $k>0$, in the $w$-derivative identity all edges joining distinct $z$ clusters contribute zero in the limit. The remaining edge covectors span the within-cluster differences. Hence the limiting covector $K_w$, whose coefficients are $m_i z_i(p)$, belongs to this span on $V$. The same holds in the entire coordinate space, since both sides have sum zero. Its sum on each cluster vanishes. The $z_i(p)$ are constant on a cluster and its total mass is positive, so all $z_i(p)$ would be zero.

Suppose also that every colliding cluster on the $z$ side has size at most three. Let $u=\max_e u_e>0$. Since $k=v_e=0$, in both derivative identities the most singular terms are precisely those with $u_e=u$. Their edge covectors must cancel separately in each connected component. In any nonempty component every participating edge must belong to a cycle (a bridge cannot carry a nonzero circulation). As components have at most three vertices, there must be a triangle $ij,jk,ki$ on which all three edges attain $u$.

Orient this triangle cyclically and write $Z_e$ for the leading coefficient of $L_e(z)$ and $W_e=L_e(w)(p)\ne0$. In the first leading relation the coefficients $c_e/(Z_e\sqrt{Z_eW_e})$ must be the same around the triangle, and in the second so must $c_e/(W_e\sqrt{Z_eW_e})$. The chosen branch of the square root for each edge is the same in the two identities. Their ratios show $Z_e/W_e$ is constant on the triangle. It follows that the three $W_e$, up to a common complex scale, are fourth roots of unity times $\sqrt{c_e}$. Their sum is zero. With only three nonzero terms this forces all three onto one of the real or imaginary axes, and one length is the sum of the other two. Dividing by $\sqrt{m_i m_j m_k}$ gives, after permutation,
$$ 1/\sqrt{m_i}=1/\sqrt{m_j}+1/\sqrt{m_k}. $$
The same restriction holds with the projections swapped. In particular for equal positive masses a one-sided collision must involve at least four bodies on its colliding side.

# What remains

The divisor count permits triple collisions, and the local mass relation does not treat simultaneous higher-order clusters in the two projections. A nonlinear family can meet precisely those strata. No exclusion of all such families, or example whose physical members form a continuum for fixed positive masses, is established here. The triple collisions in the argument occur on a complex algebraic continuation; the original real configurations are collision-free.
