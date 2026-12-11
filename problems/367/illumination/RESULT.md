# Can Cartesian products settle the real illumination conjecture?

For any fixed real convex body \(K\), the exponential growth rate of the number of directions needed to illuminate its Cartesian powers equals its *fractional* illumination number. Combined with Gorodzha’s strict fractional bound, this has a consequence for a natural strategy for the full conjecture. Even if a nonparallelotope violated the one-copy bound, all of its sufficiently high powers would satisfy the bound strictly. In contrast, padding the same one-copy counterexample by intervals would preserve its violation in every higher dimension. Neither statement determines whether a one-copy counterexample exists.

## Target and sources

A direction \(u\) illuminates \(x\in\partial K\) if \(x+t u\in\operatorname{int}K\) for some \(t>0\). Let \(I(K)\) be the least number of directions illuminating the boundary. The real Hadwiger–Boltyanski illumination conjecture asks for \(I(K)\le2^d\) for every \(d\)-dimensional convex body. The usual stronger formulation singles out parallelotopes for equality. Equivalently one can cover \(K\) by smaller positive homothets. Levi’s planar covering theorem and Livshyts–Tikhomirov’s result near the cube are established cases. [Levi](https://doi.org/10.1007/BF01900507) · [Livshyts–Tikhomirov](https://arxiv.org/abs/1710.05070)

Gorodzha’s September 2026 preprint proves \(I_f(K)\le2^d\), with equality precisely for parallelotopes, and gives the general integral upper bound \(2^d(d\log d+d\log\log d+O(d))\). It leaves the sharp general integral bound open. Schejter’s December 2026 counterexamples concern the distinct, more stringent bound for *complex* bodies. That paper’s product inequalities, drawing also on Artstein-Avidan and Raz, overlap the lower-bound argument below. No novelty claim is made. [Gorodzha](https://arxiv.org/abs/2609.23913) · [Schejter, §3](https://arxiv.org/abs/2612.09159)

## Covering-number background

The exponent is a consequence of fractional covering and standard rounding. For a finite set system, the fractional covering number multiplies for Cartesian products by primal and dual linear programming. Lovász–Stein rounding incurs only a logarithmic factor in the size of the largest edge. In an \(m\)-fold product of a fixed finite system this factor is at most linear in \(m\), so the integral and fractional exponential rates agree. Naszódi introduced fractional illumination and separately developed finite approximation and Lovász–Stein rounding for geometric covers. Artstein-Avidan and Raz study product bounds for weighted covering numbers. The proof below gives the open-incidence, compact-boundary version directly using random rounding. [Lovász](https://doi.org/10.1016/0012-365X%2875%2990058-8) · [Naszódi, fractional illumination](https://doi.org/10.55016/ojs/cdm.v4i2.62022) · [Naszódi, geometric rounding](https://arxiv.org/abs/1404.1691) · [Artstein-Avidan–Raz](https://doi.org/10.1016/j.aim.2011.02.009)

## Exact exponential rate of powers

Write \(O_x\subset S^{d-1}\) for the directions illuminating \(x\). The fractional number \(I_f(K)\) is the infimum of \(\mu(S^{d-1})\) over finite nonnegative Borel measures with \(\mu(O_x)\ge1\) for every boundary point.

**Theorem.** For any full-dimensional compact convex body in positive dimension,
\[
 \lim_{m\to\infty} I(K^m)^{1/m}=I_f(K).
\]

**Lower bound.** Fix any illumination of \(K^m\), \(m\ge2\). For each fixed \(x\in\partial K\), look at the directions whose last coordinate block illuminates \(x\). Their first \(m-1\) blocks, after discarding zero vectors, illuminate \(K^{m-1}\). Indeed, test each \((z,x)\) with \(z\in\partial(K^{m-1})\). Thus at least \(I(K^{m-1})\) members illuminate \(x\) in the last coordinate. Give every nonzero last coordinate, normalized to unit length, a mass of \(1/I(K^{m-1})\), with multiplicities. This fractional illumination of \(K\) proves \(I(K^m)\ge I_f(K)I(K^{m-1})\). Also \(I(K)\ge I_f(K)\).

**Upper bound including infinite boundaries.** Choose a feasible measure of total mass \(T\) and \(0<\eta<1\). For each \(x\), pick a compact \(F_x\subset O_x\) of measure at least \(1-\eta\), by inner regularity. Illumination is an open relation in \(\partial K\times S^{d-1}\), as one fixed positive step into the interior remains valid for all sufficiently close points and directions. Compactness of \(F_x\) gives a boundary neighborhood \(U_x\) with \(F_x\subset O_z\) for every \(z\in U_x\). Finitely many such \(U_i\) cover \(\partial K\), say \(N\) of them.

Sample \(m\) coordinates independently from \(\mu/T\) to make a single direction on the product, up to normalization. A given product neighborhood \(U_{i_1}\times\cdots\times U_{i_m}\) is illuminated throughout whenever the sampled coordinates lie in the corresponding \(F_{i_j}\). Each point can use a common small step because only finitely many coordinates are involved and moving a smaller positive distance toward an interior point stays interior. The chance of success for this whole neighborhood is at least \(p=((1-\eta)/T)^m\).

With \(L=\lceil(m\log N+1)/p\rceil\) independent directions, the union bound gives probability at most \(N^m e^{-pL}<1\) of missing any of these \(N^m\) neighborhoods. Covering \((\partial K)^m\) covers the whole boundary of \(K^m\): retain the boundary coordinates of a point, temporarily replace its interior coordinates by arbitrary boundary points, and take a sufficiently small step in the resulting illuminating direction. Therefore \(\limsup I(K^m)^{1/m}\le T/(1-\eta)\). Taking \(\eta\) to zero and \(T\) down to the fractional infimum proves the theorem.

**Two different products.** If \(K\) is not a parallelotope, the theorem and \(I_f(K)<2^d\) give \(I(K^m)<2^{dm}\) for all sufficiently large \(m\) depending on \(K\). Parallelotopes attain the bound in every power. By comparison, \(I(K\times[-1,1]^r)=2^r I(K)\) exactly. Each cube vertex requires its own strict sign pattern in the last \(r\) coordinates, and the directions of that sign pattern must illuminate an entire copy of \(K\). Taking all combinations of a minimum illumination of \(K\) and the \(2^r\) cube signs attains the lower bound. Thus interval padding preserves the one-copy ratio to the conjectural bound, whereas power amplification converges to the fractional rate.

## Finite example of the loss in product amplification

Let \(P\) be a regular pentagon. A direction illuminates at most two vertices and can illuminate any specified consecutive pair. This follows from the five equally spaced inward radial directions and the open illumination cone of angular width \(3\pi/5\) at each vertex. Thus \(I(P)=3\) and \(I_f(P)=5/2\) by counting and by the uniform half-weight on the five consecutive pairs. For a polytope it suffices to illuminate all vertices: a direction entering at a vertex of the minimal face containing a point satisfies the strict inward inequalities for every facet active at that point.

On \(P\times P\), the efficient illumination sets on the \(25\) product vertices are the translates of a \(2\)-by-\(2\) box on \((\mathbb Z/5\mathbb Z)^2\). Each row needs three boxes, and each box meets two rows. Hence eight boxes are necessary. Eight suffice: for the five starting row indices \(0,1,2,3,4\), take starting column indices respectively \(\{0,1\},\{3\},\{0,2\},\{4\},\{1,3\}\). The footprints in every row cover all five columns. Thus \(I(P\times P)=8<9=I(P)^2\). The general power theorem identifies the limiting growth base as \(5/2\), even below \(\sqrt8\).

## A threshold in every product dimension

Let \(P_q\) be the regular \((2q+1)\)-gon. One direction illuminates a cyclic interval of at most \(q\) vertices, and every interval of \(q\) vertices is attainable. This follows by comparing the interior angle \(\pi-2\pi/(2q+1)\) with the angular spacing \(2\pi/(2q+1)\). Uniform counting gives \(I_f(P_q)=(2q+1)/q\), while \(I(P_q)=3\). For every integer \(m\ge1\),
\[
 I(P_q^m)=2^{m+1}-1 \quad\Longleftrightarrow\quad q\ge2^m-1 .
\]
If \(q<2^m-1\), the number is larger. The following derivation uses the explicit torus covering theorem of Rotem, Schejter and Slomka. [Proposition 2.7](https://arxiv.org/abs/2410.12021)

For the lower bound, set \(a_m=I(P_q^m)\). Slicing as above gives \(a_m\ge\lceil(2+1/q)a_{m-1}\rceil\). Since \(a_1=3\), induction gives \(a_m\ge2^{m+1}-1\). If \(q<2^m-1\), the last rounding step adds at least two to \(2a_{m-1}\).

For the upper bound fix \(q_0=2^m-1\) and \(L=2q_0+1\). In their proof of Proposition 2.7 the authors construct a cover of the continuous unit \(m\)-torus by \(L\) translates of \((0,1/2)^m\) whose starting points have all coordinates in \(L^{-1}\mathbb Z/\mathbb Z\). Restrict this cover to the \(L\)-grid. In each coordinate a translate contains exactly \(q_0\) consecutive grid vertices, so this is a cover of \((\mathbb Z/L)^m\) by \(L\) boxes of side \(q_0\) in vertex counts.

Now take \(N=2q+1\) with \(q\ge q_0\). Partition the cyclic set of \(N\) vertices into \(L\) consecutive blocks with boundaries \(\lfloor jN/L\rfloor\). Every \(q_0\) consecutive blocks have total size at most \(\lceil q_0N/L\rceil\le q\). Lift every grid box by replacing its indices with their blocks. These \(L\) lifted boxes cover the product vertex set and each lies in the footprint of one product direction. This gives the upper bound for every \(q\ge q_0\).

The remaining problem is the sharp **one-copy** bound. The asymptotic result does not supply the required rounding in a single body, or a body violating it.
