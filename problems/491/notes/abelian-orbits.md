---
title: "Borsuk partitions of abelian isometry orbits in four dimensions"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

**Theorem.** Let $X$ be a bounded orbit of an abelian group of Euclidean isometries of $\mathbb R^4$, with positive diameter. Unless $X$ is the vertex set of a regular 4-simplex, it is the union of at most four sets of strictly smaller diameter. The regular 4-simplex requires five.

ProofAtlas #491 asks for a five-set partition for every set of diameter one in $\mathbb R^4$. There is a reason to test abelian symmetry. In the high-dimensional cut-vector construction, the vectors $(u_i u_j)_{i<j}$ for sign vectors $u$ form an abelian orbit under coordinate sign changes induced by $u$. Two cut vectors have squared distance $4h(n-h)$ when their defining sign vectors differ in $h$ of $n$ positions. The middle-distance obstruction used by Kahn and Kalai therefore occurs in a much larger abelian orbit. The theorem rules out this sort of orbit counterexample in dimension four. Its priority has not been established.

### Geometry of an orbit

The group fixes the center of the smallest closed ball containing its orbit. Translate that center to zero and take the closure of the group in the orthogonal group. This gives a compact abelian group $G$ whose orbit is the closure of $X$. A partition of this compact orbit with a strict diameter reduction restricts to one of $X$, since $X$ and its closure have the same diameter. If the closure is finite, density gives equality. It therefore suffices to treat compact orbits.

Simultaneous unitary diagonalization gives real sign coordinates (characters with values $\pm1$) and rotation planes (a character $\chi$ acting by multiplication on $\mathbb C$). Trivial coordinates are constant and can be removed. Remove also coordinates in which the base point is zero. Write $v$ for the resulting base point. All points have the same squared norm $R^2$. Write $F(g)=\langle v,gv\rangle$ and $m=\min_G F$. The mean of $F$ under Haar probability is zero, and $F(1)=R^2>0$, so $m<0$. Squared diameter is $2(R^2-m)$. In a finite orbit a proper coloring of the diameter graph suffices. For an infinite orbit the arguments below give a uniform strict decrease.

### Two rotation planes

Write $F=a\operatorname{Re}\chi+b\operatorname{Re}\psi$ with $a\ge b>0$ the squared radii. If $m<-b$, partition the first circle into four quarter-arcs. Two points in one part have inner product at least $-b$. This gives the required uniform gap. In a finite orbit the same argument works for $m=-b$ by taking half-open arcs, because every within-part angular separation is strictly less than $\pi/2$.

If the order of $\chi$ is at most four, color by its value. Points of the same color have inner product at least $a-b\ge0$. Hence assume its order is at least five or is infinite. If $\psi=\chi^{\pm1}$ the orbit is a circle or a regular polygon in a plane. Three arcs of width $2\pi/3$ suffice on a circle, and the diameter graph of a regular polygon has maximum degree at most two.

**The doubled-character case.** Suppose one character is the square or inverse square of the other. Parametrize by the latter (undoubled) phase $e^{i\theta}$. Now
$$F=A\cos\theta+B\cos(2\theta)=2B x^2+A x-B,\qquad x=\cos\theta,$$
where $A,B>0$. In a finite orbit a given level of this nonconstant quadratic has at most two $x$-values, each yielding at most two phases. Each vertex consequently has at most four neighbors at diameter. By Brooks' theorem its diameter graph is four-colorable unless a component is $K_5$. Five equidistant points in $\mathbb R^4$ form a regular simplex. Moreover no additional point on the same sphere can be within their common edge length of all five. Indeed their circumcenter is the center of this sphere, and their mutual inner products are $-R^2/4$. The inequalities $\langle y,v_i\rangle\ge -R^2/4$ describe the simplex (the barycentric coordinates are $(1+4\langle y,v_i\rangle/R^2)/5$). Its only points on the circumsphere are its vertices, by strict convexity. Thus this exception forces the entire orbit to be the simplex. If the undoubled character has infinite image, compactness makes that image the circle. For small $x<0$ the displayed quadratic is strictly less than $-B$, hence less than $-\min(A,B)$. Four quarter-arcs in the larger-radius plane work.

**The order-three case.** Suppose $\psi$ has order three. If it is nontrivial on $\ker\chi$, all three of its values are available over every first phase. Choose a first phase with real part at most $-1/2$ and a second phase with real part $-1/2$. If $\psi$ factors through $\chi$, the first image is finite: there is no continuous surjection from the circle to a group of order three. Its order $k$ is a multiple of three and $k\ge6$. Choose an integer $j$ within one of $k/2$ which is not a multiple of three. Then $\cos(2\pi j/k)\le-1/2$, and either nontrivial cube root gives real part $-1/2$. In both cases $m\le-(a+b)/2\le-b$. If $\chi$ has infinite image the first construction can use first phase $-1$, giving strict inequality. Otherwise both characters have finite image, so the finite-orbit endpoint argument applies.

**All remaining cases.** For a Haar-uniform $g$, orthogonality of characters gives
$$\mathbb E F=0,\qquad \mathbb E F^2=(a^2+b^2)/2=:\sigma^2,\qquad \mathbb E F^3=0.$$
Indeed a product of three factors chosen from $\chi^{\pm1},\psi^{\pm1}$ can be the trivial character only if one character is trivial, one has order three, or one is a square or inverse square of the other. Each possibility has already been dealt with or excluded. If $F\ge-\sigma$ everywhere, the nonnegative function $(F+\sigma)(F-\sigma)^2$ would have zero mean by these moment identities. It is positive at the identity since $a+b>\sigma$, hence positive on a nonempty open set, which has positive Haar measure. This contradiction gives $m<-\sigma\le-b$.

### Sign coordinates

If every coordinate is a sign, fix the values of the two signs with largest squared radii (or all signs if fewer). This gives at most four parts. The two largest weights account for at least half the total, so within-part inner products are nonnegative.

It remains to handle one rotation plane of squared radius $a$ and at most two sign coordinates of total squared radius $B$. Write $k$ for the order of the rotation character, possibly infinite. With no sign coordinates the orbit is planar and the circle or polygon argument applies. For finite odd $k$ the image is the direct product of the rotation and sign images: taking the $(k+1)$st power preserves each rotation value and kills all signs. For infinite $k$ the kernel of the sign map likewise projects onto the entire circle, since squaring kills all signs and is onto on the circle. In either product, a pair at maximal squared distance must maximize the rotational contribution, because the two contributions vary independently. Color by a three-part partition of the rotation factor with strictly smaller diameter in that factor.

If $k=4$, color by the rotation value when $a\ge B$, and by the sign values otherwise. In either case the within-part inner product is nonnegative. The remaining possibility is even $k\ge6$. Above a first phase $e^{2\pi i j/k}$ with $j$ odd, the average of every sign over that fiber is nonpositive. A sign which is nontrivial on the kernel averages to zero, and a nontrivial sign factoring through the rotation is the parity character and takes value $-1$. Choose odd $j$ within one of $k/2$. Its cosine is at most $-1/2$, so $m\le-a/2$. If $B>a/2$, color by the sign vector, giving within-part inner product at least $B-a>-a/2$. If $B\le a/2$, four half-open quarter-arcs give within-part inner product strictly greater than $-B\ge-a/2$ in this finite orbit. This completes the proof.

### Sharpness and scope

For a primitive fifth root $\zeta$, the orbit $(\zeta^j,\zeta^{2j})$ for $0\le j<5$ attains the exception. Every nonzero difference of indices gives inner product $-1/2$, so all ten squared distances equal five. Any part containing two vertices has full diameter.

The conclusion also applies to a subset of an orbit whenever the subset retains the orbit's diameter, by restriction of the partition. For a proper subset of the exceptional five-point orbit, singleton parts suffice.

As a finite check, the accompanying Python script took all subgroups of the $8$ by $8$, $10$ by $10$, and $12$ by $12$ phase grids, omitting the trivial orbit. It used squared-radius ratios $a/b$ with coprime numerator and denominator between one and four. For each of the 1,804 configurations, it computed the diameter graph by exact comparisons in a real quadratic field and checked four-colorability directly. The two instances requiring five were regular simplices. This check samples the two-plane case; the proof above covers arbitrary radii, sign coordinates and infinite orbits.

An arbitrary diameter-one set need not even lie on a sphere, whereas every bounded isometry orbit does. And extending a set by a group action can increase its diameter, so a smaller-diameter partition for the extension does not in general restrict to one for the original diameter. The argument provides no reduction of the unrestricted problem to orbits.

### References

* R. L. Brooks, *On colouring the nodes of a network*, Proceedings of the Cambridge Philosophical Society 37 (1941), 194–197. [Article](https://doi.org/10.1017/S030500410002168X).
* J. Wang and F. Xue, *Borsuk's partition problem in four-dimensional $\ell_p$ space*. [Paper](https://arxiv.org/abs/2206.15277).

* J. Kahn and G. Kalai, *A counterexample to Borsuk's conjecture*, Bulletin of the American Mathematical Society 29 (1993), 60–62. [Article](https://doi.org/10.1090/S0273-0979-1993-00398-7).
