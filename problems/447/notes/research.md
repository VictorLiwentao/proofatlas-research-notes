---
title: "Fan itineraries in obtuse triangular billiards"
subtitle: "Working note on ProofAtlas 447"
date: "December 2026"
geometry: margin=1in
fontsize: 11pt
---

# Question and construction

Does every triangle admit a periodic specular billiard path that avoids the vertices? Fagnano’s orthic triangle works in acute triangles. Tokarsky and collaborators give a computer-assisted proof for obtuse angles up to $112.3^\circ$ [1]. Hooper and Schwartz prove existence in a neighborhood of every isosceles triangle [2]. Here we test a particular construction in the obtuse domain. We establish its precise range, find an obstruction to concatenating these paths, and certify a different itinerary where the construction fails. The existence question for all triangles remains unresolved here.

Put $A=0,B=1$ in the complex plane and let the third vertex be $C=a+ih$, with acute base angles $\alpha,\beta$ and $\alpha+\beta<\pi/2$. Write $l=|AC|$, $r=|BC|$. Label $AB,AC,BC$ by $0,1,2$ respectively. For integers $p,q\ge1$ consider the cyclic word
$$ W(p,q)=(10)^p(20)^{q-1}2. $$
It runs around the left tip and then the right tip. The transition from the last bounce to the first goes directly from side 2 to side 1. An itinerary is valid only for strictly interior, transverse crossings.

**One-block criterion.** Put $u=p\alpha$, $v=q\beta$. The word $W(p,q)$ gives a periodic orbit if and only if $u,v<\pi/2$ and
$$
 1+\cot u\cot v>\cot\alpha\cot v+\cot\beta\cot u. \tag{1}
$$
To test the entire family it suffices to use the largest integers $p,q$ with $p\alpha,q\beta<\pi/2$.

**Proof.** In the unfolding, the left two-reflection factor is rotation about 0 by $2\alpha$, and the right one rotation about 1 by $-2\beta$. The full odd word acts by
$$ g(z)=e^{2i(u-v)}\bar z+2i\sin v\,e^{i(2u-v)}. $$
The left fan crosses rays at angles $j\alpha$, $1\le j\le2p$; the right fan starts at their common base and sweeps rays about $e^{2iu}$ through angles $-j\beta$, $0\le j\le2q-1$. A line avoiding the pivot sweeps strictly less than $\pi$ about it. Thus $(2p-1)\alpha,(2q-1)\beta<\pi$ and $0<u,v<\pi$.

An invariant directed line is the glide axis, oriented along $-e^{i(u-v)}$ since the displacement along $e^{i(u-v)}$ is $-2\sin u\sin v$. Its height in the frame rotated by $-(u-v)$ is $y=\cos u\sin v$. Progress through the left fan increases the polar angle about 0 and requires $y>0$. Progress through the right fan decreases the polar angle about $e^{2iu}$ and requires $\sin(u+v)-y=\sin u\cos v>0$. Hence both $u,v<\pi/2$.

At left ray $j$ the radial distance is $y/\sin(j\alpha-u+v)$. At right ray $j$ it is $\sin u\cos v/\sin(u+v-j\beta)$. Odd rays on each side have lengths $l,r$ respectively; even rays have length one. On the left the first odd sine is the smaller of the two endpoint odd sines: their difference is $2\cos v\sin(u-\alpha)\ge0$. On the right the last odd sine is the smaller, by the corresponding identity with $u,v$ interchanged. Once these two outermost roof crossings are strictly interior, the endpoint angles there are positive (they lie between $-\pi/2$ and $\pi/2$), and all intervening ray-angle differences lie in $(0,\pi)$. Concavity of sine deals with intermediate rays. For even rays use that $l,r<1$ and the common base crossing is interior, since $\sin(u+v)=\cos u\sin v+\sin u\cos v$.

The two remaining inequalities are
$$ l\sin(v-u+\alpha)>\cos u\sin v,\qquad
 r\sin(u-v+\beta)>\sin u\cos v. $$
Using $l=\sin\beta/\sin(\alpha+\beta)$ and $r=\sin\alpha/\sin(\alpha+\beta)$, each simplifies to (1). These inequalities also ensure the segment at the cyclic junction crosses from the right roof to the left: its line is below the tip and above both endpoints in transverse projection. The other crossings occur in the stated angular order within the fans. Thus the inequalities suffice. Finally the left-minus-right expression in (1) is nonincreasing in $\cot u$ and $\cot v$, since $\cot u\le\cot\alpha$ and $\cot v\le\cot\beta$. This proves the maximum-index test.

For example, if $0<\pi/2-p\alpha,\pi/2-q\beta\le\min(\alpha,\beta)/4$, the right side of (1) is at most $1/2$ by convexity of tangent on the first quadrant. This gives whole open regions even for arbitrarily flat triangles. It leaves other open regions uncovered.

# Can longer concatenations repair the construction?

Use a section consisting of directed lines that cross from the right roof to the left. Represent a line by its direction $-e^{it}$ and its height $y=\operatorname{Im}(e^{-it}z)$. It belongs to this section precisely when
$$ -\beta<t<\alpha,\qquad \max(0,-\sin t)<y<h\cos t-a\sin t. \tag{2}$$
Indeed both base endpoints must project below the line and the apex above it. For a block $W(p,q)$ write $w=2p\alpha-t$. The state in the next local triangle is
$$ t'=w-2q\beta,\qquad y'=\sin w-\sin t'-y. \tag{3}$$
The formula for $y'$ follows by applying the inverse of the glide isometry above to the line. The angular lift in (3) is the one obtained by following successive rays of the fans without a complete turn.

Besides (2) for both states, a valid block must satisfy
$$
 0<w<\pi,\qquad 0<y<\sin w,\qquad
 a\sin w+h\cos w< y <a\sin w-h\cos w. \tag{4}
$$
The middle bounds give the shared base crossing. The last two bounds place the last left roof and the first right roof crossings strictly inside those sides, using $l\cos\alpha=a$, $r\cos\beta=1-a$ and $l\sin\alpha=r\sin\beta=h$. As above, the intervening rays stay inside by concavity. For the exclusion below only necessity is used.

**Exact exclusion.** For $C=(4/9,1/9)$, no periodic orbit can have an itinerary which is a concatenation of these blocks. In fact two consecutive blocks cannot take a trajectory from this section back into it twice.

Here $\tan\alpha=1/4$ and $\tan\beta=1/5$. The angular sweep bounds give $p\le6$ and $q\le8$: use $\arctan x>x-x^3/3$ and $\pi<22/7$ to check $13\alpha>\pi$, $17\beta>\pi$. The following finite half-plane certificate uses exact rational arithmetic. Let $x=\tan t_0$, $z=y_0/\cos t_0$. The closed starting region is the triangle with vertices $(0,0),(1/4,0),(-1/5,1/5)$. Track $c=\cos t/\cos t_0$, $s=\sin t/\cos t_0$ and $Y=y/\cos t_0$ as affine functions of $(x,z)$, initially $(1,x,z)$. Equation (3) updates them by rational linear combinations because sines and cosines of $2\alpha,2\beta$ are rational. Intersect the starting polygon with the closed half-planes from (2)–(4) at each step. The file *escape.py* gives the clipping arithmetic and the entire finite enumeration. Even using closed inequalities, only $(6,7)$ and $(6,8)$ survive the first step; none of their 96 possible extensions survive the second. The calculation uses a relaxation of the angular conditions, which makes the exclusion sufficient. The same exclusion persists under small perturbations: the index bounds are strict, the constraints are continuous, and any sequence of feasible initial states for triangles approaching this one would have a convergent subsequence with one fixed pair of blocks and a feasible state for the closed limiting test.

# An orbit outside the construction

The same triangle has the following word of length 100. The line breaks occur at successive roof-to-roof transitions. Read the four lines cyclically as a single word.

```
1010101010102020202020202
1010101010101
2020202020202010101010101
2020202020202010101010102020202020202
```

![The 100-bounce path in the triangle with base one and altitude $1/9$. The four direct crossings between the two roofs are orange.](orbit-diagram.pdf)

The exact certificate in *orbit.py* reflects the triangle along these sides. The net isometry is translation by a nonzero rational vector $D$. For every unfolded seam $[v,w]$, project both endpoints by $z\mapsto\det(D,z)$. The open intervals between the endpoint projections have a common interior point. Taking the midpoint of their intersection gives strictly interior crossings, and their projections along $D$ occur in the required order before the next period. All comparisons, including the last-to-first comparison, are rational. Each side occurs equally often in odd and even positions, so the linear part of the isometry stays the identity under perturbation [2]. The strict crossing inequalities and nonzero translation persist. Thus an open neighborhood of this example has a periodic orbit even though the all-block construction fails there. Priority for this orbit or its neighborhood has not been established.

The 100-bounce path makes direct roof crossings in both directions. No argument here guarantees such an itinerary for every obtuse triangle. The auxiliary file *check.py* compares the fan formulas to direct unfolding numerically; the two certificates above are independent of those floating-point checks.

# References

1. [One Hundred and Twelve Point Three Degree Theorem](https://arxiv.org/abs/1808.06667).
2. W. P. Hooper and R. E. Schwartz, [Billiards in nearly isosceles triangles](https://arxiv.org/abs/0807.3498), in particular §2 on stable words and unfolded fans.
3. R. E. Schwartz, [Obtuse triangular billiards II. One hundred degrees worth of periodic trajectories](https://doi.org/10.1080/10586458.2009.10128891).
