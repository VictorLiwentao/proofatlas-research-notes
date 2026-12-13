# Rational distances between two planar sets

**Wentao Li and ChatGPT (OpenAI)** · Research draft · December 13, 2026

[Arithmetic input and verification](verification.md) · [Exact checks](check.js) · [Earlier work on the problem](../README.md)

## Abstract

Let $A$ and $B$ be two sets of points in the real plane. Suppose every distance from $A$ to $B$ is rational. We impose no distance condition within either set. Assuming weak Bombieri–Lang over number fields, we show that once both sets are sufficiently large, the same line contains all but four points of each set, or the same circle contains all but three points of each set. The bounds are sharp. The main geometric step, independent of Bombieri–Lang, classifies the nonconstant projections of low-genus curves on the distance cover of eight landmarks. The arithmetic argument allows landmarks with arbitrary real coordinates. We also give a short direct deduction of the negative answer to the Erdős–Ulam problem from the truncated height inequality in OpenAI’s December 11 preprint.

## 1. Results and arithmetic input

Write $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$. A generalized circle is either a Euclidean circle or a Euclidean line completed by $\infty$. Its reflection $\iota_\Gamma$ is circle inversion or ordinary reflection, respectively.

**Arithmetic input (BL).** On a smooth geometrically integral projective variety of general type and positive dimension over a number field $K$, the $K$-points are not Zariski dense.

We isolate this input because of its recent history. Theorem C(i) of [OpenAI’s preprint][OAI] states a stronger assertion. Theorem A there also suffices, with empty boundary. We use those statements as external results. The logical dependence on them is explicit throughout. The geometry in Sections 3–4, Corollary 8 below and the examples in Section 8 are independent of both statements.

**Theorem 1 (two sets, assuming BL).** There is an absolute integer $N$ such that if $A,B\subset\mathbb R^2$ have at least $N$ elements each and

$$
                 |a-b|\in\mathbb Q\qquad(a\in A,\ b\in B),
$$

then there is a single generalized circle $\Gamma$ such that for each $S=A,B$ the set

$$
               (S\cup\{\infty\})\setminus\Gamma
$$

is contained in at most two two-element orbits of $\iota_\Gamma$. In particular, each set has at most four points off a common line, or at most three off a common Euclidean circle. Neither the disjointness nor the finiteness of the two sets is required. With Theorem A of [OpenAI][OAI] as input one can compute a valid $N$ by a terminating search. We give no numerical estimate for it.

The two exceptional orbits may differ between the sets. For a Euclidean circle one of them must be the orbit consisting of its center and $\infty$. This explains the difference of one in the two bounds.

**Theorem 2 (eight landmarks, assuming BL).** Let $P$ consist of eight distinct real points, including a noncollinear triple. Call $\Gamma$ admissible if $(P\cup\{\infty\})\setminus\Gamma$ is contained in at most two two-element orbits of $\iota_\Gamma$. There is an absolute $M$ such that all but at most $M$ points of

$$
        L(P)=\{x\in\mathbb R^2:\ |x-p|\in\mathbb Q\text{ for every }p\in P\}
$$

lie in the union of the admissible generalized circles. There are at most $\binom83=56$ such circles. In particular, if no four landmarks are collinear and no five are concyclic, then $|L(P)|\le M$.

The hypotheses allow irrational distances between landmarks and between points of $L(P)$. In Section 6 we recover rational coordinates for the equations from the cross-distances alone.

**Corollary 3 (Erdős–Ulam, assuming BL).** No everywhere dense planar set has all mutual distances rational.

Indeed, take $A=B$ in Theorem 1. A generalized circle and finitely many points cannot be dense. Section 2 gives an alternative proof needing only four fixed landmarks and no uniformity theorem.

### Prior work

[Tao][Tao] and [Shaffaf][Sh] gave earlier deductions of the negative answer from Bombieri–Lang. [Ascher, Braune and Turchet][ABT] (Theorem 1.1) obtained the uniform one-set bound with four line exceptions or three circle exceptions under Lang’s conjecture. [Solymosi and de Zeeuw][SdZ] proved strong restrictions on infinite rational-distance sets meeting an algebraic curve infinitely often. [Corvaja, Turchet and Zannier][CTZ] studied points at rational distance from prescribed centers. A [recent online manuscript][Four] studies bounded-degree low-genus families for four centers under a uniform arithmetic assertion. The [verification notes](verification.md) record additional contemporary claims.

Our question here is what can be forced from the **cross-distances alone**. The union of two sets satisfying our hypothesis need not be a rational-distance set. The proof uses an eight-landmark classification to control this distinction. We claim no priority for Corollary 3.

## 2. A direct four-landmark argument

This section uses [Theorem A of the December 11 preprint][OAI-A]. It can be skipped in the proof of Theorems 1 and 2.

Suppose $S$ is dense with all distances rational. By a similarity of rational scale put two members at $0,1$. For $z=s+it\in S$ we have $s=(|z|^2+1-|z-1|^2)/2\in\mathbb Q$ and $t^2\in\mathbb Q$. Fix $s_0+it_0\in S$ off the real axis. Expanding the square of the distance to this point gives $tt_0\in\mathbb Q$. Thus every point belongs to the same imaginary quadratic field $K=\mathbb Q(it_0)$.

Choose four distinct landmarks $a_1,\ldots,a_4\in S$. On $X=\mathbb P^1_K\times\mathbb P^1_K$ use the reduced divisor $D$ of the five vertical fibers marked by the $a_j$ and $\infty$, and the five horizontal fibers marked by the $\bar a_j$ and $\infty$. This is a simple normal crossings divisor. Write $H=h(x)+h(y)$ for the sum of absolute logarithmic heights. At $(x,y)=(z,\bar z)$ outside $D$ we have

$$
                (x-a_j)(y-\bar a_j)=|z-a_j|^2\in K^{\times 2}.
$$

Exclude finitely many primes so all marks in each ruling are distinct upon reduction and the finite marks are integral. At every remaining prime the total order of contact with $D$ is either zero or at least two. Indeed, a single simple contact with a finite fiber gives odd valuation in the corresponding product. A single simple contact with an infinite fiber gives valuation $-1$ in each product. Both are impossible. Thus the count that charges each prime once satisfies

$$
 N^{(1)}(D,(x,y))\le \tfrac12 h_D(x,y)+O(1)=\tfrac52 H+O(1).
$$

Here the ordinary finite-place count is bounded above by the height up to a constant, by the usual local height decomposition for effective divisors. We have $K_X+D$ of bidegree $(3,3)$. Apply Theorem A over the **fixed** field $K$, with degree bound one, ample bundle $\mathcal O(1,1)$ and $\epsilon=1/4$. The discriminant term is constant. Off a proper closed set we obtain

$$
                   3H\le \tfrac52 H+\tfrac14 H+O(1).
$$

The remaining points have bounded height and are finite by Northcott. The set of pairs $(z,\bar z)$ with $z\in S$ is Zariski dense, since the change from $(s,t)$ to $(s+it,s-it)$ is complex linear and invertible and $S$ is Euclidean dense. This is a contradiction. All exceptional loci and constants in this argument may depend on the four chosen landmarks.

## 3. The eight-landmark surface

We work over $\mathbb C$. For eight finite landmarks put $a_i=p_i$ in complex coordinates and $b_i=\bar a_i$. We first allow arbitrary lists of pairwise distinct $a_i$ and pairwise distinct $b_i$. Consider the affine surface

$$
       W:\qquad w_i^2=(x-a_i)(y-b_i),\qquad 1\le i\le8.
$$

The real plane will be the locus $y=\bar x$ in the base. Set $a_9=b_9=\infty$.

**Lemma 4.** The surface $W$ is geometrically integral and of general type.

**Proof.** The eight square classes are independent by the valuations on $x=a_i$. The coordinate algebra is free over $\mathbb C[x,y]$ on the squarefree monomials in the $w_i$, and its generic fiber is a field. This proves integrality.

Let $C_a$ be the smooth projective curve obtained by adjoining all $\sqrt{x-a_i}$ to $\mathbb C(x)$, and define $C_b$ similarly. Each cover has group $G=(\mathbb Z/2)^8$, with inertia of order two over each of the nine marks. The eight finite inertia generators are the coordinate vectors, and the generator at infinity is their sum. This follows by taking local square classes at each mark. Riemann–Hurwitz gives $2g(C_a)-2=256(-2+9/2)>0$, and likewise for $C_b$.

The products of corresponding roots generate the diagonal $G$-invariant field in $\mathbb C(C_a\times C_b)$ by degree comparison. Thus $W$ is birational to $(C_a\times C_b)/G$. Each nontrivial stabilizer on the product has order two and acts by $(-1,-1)$ in local parameters. The fixed points are isolated. The quotient therefore has only ordinary double points of type $A_1$. Its canonical divisor pulls back to the ample canonical divisor of the product, since the quotient is étale in codimension one. The minimal resolution of an $A_1$ point is crepant, so the resolved canonical divisor is big. $\square$

## 4. Classifying all low-genus projections

**Theorem 5 (geometric classification).** Let $Y$ be an irreducible curve in $W$ of geometric genus at most one, and suppose both base coordinates vary on $Y$. Its projected image has closure in $\mathbb P^1\times\mathbb P^1$ equal to the graph of a Möbius transformation $M$. On the parameter line of the graph consider the two lists of nine marks

$$
        (a_i)_{i=1}^9,\qquad (M^{-1}(b_i))_{i=1}^9.
$$

Delete from both lists all indices at which the two entries agree. The union of the remaining entries has at most four distinct points. Conversely, every such graph has only genus-zero or genus-one components above it. In the real configuration $b_i=\bar a_i$ the graph meets the real plane precisely in an admissible generalized circle, with the point at infinity omitted if appropriate.

**Proof.** Let $C$ be the normalization of the projected curve and let its genus be $g$. The normalization of the projective completion of $Y$ maps finitely onto $C$, so $g\le1$. Let the degrees of $x,y$ on $C$ be $d,e$, interchanging the factors if necessary so that $d\ge e\ge1$.

At $p\in C$, assign a vector $\alpha(p)\in\mathbb F_2^8$ to the $x$-map. Assign the $i$th coordinate vector above $a_i$ for $i\le8$, and the all-ones vector above infinity, in both cases multiplied by the local degree modulo two. Assign zero elsewhere. Define $\beta(p)$ from $y$ in the same way. The vector $\alpha(p)+\beta(p)$ records the eight valuations of the radicands modulo two. The nine nonzero labels are distinct.

Write $r$ for the number of points with $\alpha(p)\ne\beta(p)$. The function field extension from $C$ to $Y$ is obtained by adjoining the eight square roots, including any dependencies among them. Every nontrivial local extension has ramification index two, since a complex Laurent series is a square exactly when its order is even. Riemann–Hurwitz for the resulting cover of degree $h$ gives

$$
        2g(Y)-2=h(2g-2+r/2),\qquad r\le4-4g.                 \tag{1}
$$

For each index $i$ let $k_i$ count branches on $C$ above $(a_i,b_i)$ where both local degrees are odd. Put $k=\sum k_i$. In a fiber of $x$, a point of local degree $j$ contributes $j\bmod 2$ to the count of odd branches. Its loss from $j$ is at most $2(j-1)$. Hence over all nine fibers the number of odd branches is at least

$$
               9d-2(2d+2g-2)=5d+4-4g.
$$

At most $r$ of them can fail to match an odd branch with the same label for $y$. Thus (1) implies

$$
                           k\ge5d.                         \tag{2}
$$

Each paired point on the projected curve has multiplicity at least $k_i$. Its arithmetic genus is $(d-1)(e-1)$. Blowing up a point of multiplicity $m$ decreases arithmetic genus by $\binom m2$. Applying this to the nine distinct paired points gives

$$
       \sum_{i=1}^9 k_i(k_i-1)
          \le 2(d-1)(e-1)-2g \le 2(d-1)^2.                 \tag{3}
$$

If $d\ge3$, Cauchy–Schwarz and (2) bound the left side below by $25d^2/9-5d$. Its excess over $2(d-1)^2$ is $7d^2/9-d-2$, positive at $3$ and increasing thereafter.

If $d=2$, each $k_i$ is at most two, and (3) permits at most one value two. To reach $k\ge10$ one needs exactly one two and eight ones. Every fiber with $k_i=1$ has another odd branch for $x$ because its total degree is two. That other branch must be a mismatch. The eight mismatches contradict $r\le4$. This is where the parity count is needed in addition to the genus bound.

We conclude that $d=e=1$. Both maps identify $C$ with a line, giving $y=M(x)$. At an index where the entries agree the two labels cancel. At a shared location with different indices they do not cancel. The branch count $r$ is therefore exactly the size of the union specified in the statement. Equation (1) gives the converse too, with $g=0$.

For real landmarks, at least five of the nine indices agree. The antiholomorphic Möbius transformation $z\mapsto\overline{M(z)}$ fixes all those points. Conjugating three of them to $0,1,\infty$ identifies the transformation with conjugation. Its fixed set is a generalized circle $\Gamma$ and the transformation is $\iota_\Gamma$. In particular $M^{-1}(b_i)=\iota_\Gamma(a_i)$. The union of unmatched entries is the union of the two-element reflection orbits meeting the marked set. The bound four is equivalent to admissibility. $\square$

If one base coordinate is constant, the projection meets the real plane in at most one point. Both coordinates cannot be constant on a curve, since the projection is finite. This accounts for the projections outside the hypotheses of Theorem 5.

## 5. What uniformity is needed

We give details of the arithmetic step to specify where the constants are uniform. All families in this section have fixed finite presentations over number fields.

**Lemma 6 (uniform equations, assuming BL).** For a finite-type algebraic family of affine geometrically integral varieties of positive dimension and general type, with a fixed affine embedding in each fiber, there is a uniform bound on the degree of a polynomial vanishing on all rational points of each rational fiber but not identically on the fiber. Coefficients of the polynomial may be algebraic. Here it suffices that the fibers in question are parametrized by a constructible set of coefficient tuples over $\overline{\mathbb Q}$ with these geometric properties. The same conclusion holds for points over any one fixed number field.

**Proof.** Decompose the parameter locus into irreducible locally closed pieces over a finite extension of the chosen number field. We can enlarge the fixed field to include their fields of definition. Work on one piece and shrink to a dense open. By projective closure, resolution of the generic fiber and spreading out, we may work birationally with a family having smooth projective general fiber of general type. For the uses below the general-type property at the geometric generic point follows directly from Lemma 4 or from fixed genus. We use the component dominating the base in every fibered power.

[Abramovich’s fibered power theorem][Abr] gives a positive integer $s$ and a dominant rational map from this $s$-fold fibered power to a positive-dimensional variety of general type. Use a smooth projective model of the target. These data can be taken over a finite extension of the fixed field. Indeed one may work over $\overline{\mathbb Q}$, or descend a projective model, a dominance witness and a pluricanonical map of full image dimension by specialization. Pull the map back to the original affine fibered power. By BL all tuples of rational points in individual rational fibers lie in one proper closed subset of the power, including the indeterminacy locus.

On an affine parameter chart choose an equation for that subset which does not vanish on the generic power. It remains nonzero on the power of every fiber over a smaller dense open. This last assertion follows by projecting the open set of nonvanishing and using constructibility. After specialization, the equation has bounded degree in each block of variables.

If $T$ is the rational point set in a fiber $V$, a polynomial vanishing on $T^s$ but not on $V^s$ gives a polynomial of no larger degree in one block vanishing on $T$ but not on $V$. Replace the factors of $T^s$ by $V$ one at a time. At the first failure of vanishing, fix all blocks except the changed block at a witnessing tuple. The empty-set case uses the polynomial one. Repeat over the remaining closed parameter subsets by Noetherian induction. Only finitely many bounds are needed. $\square$

**Corollary 7.** Assuming BL, for fixed $m,D$ there is a uniform bound on the number of rational points on any irreducible complex affine curve in $\mathbb A^m$ of degree at most $D$ and geometric genus at least two.

**Proof.** First consider geometrically integral plane curves over $\mathbb Q$. They are parametrized in each degree by their projective equations. Geometric integrality is constructible. On an integral parameter piece one can resolve the generic curve and spread its normalization over an open, with constant geometric genus there. Stratification by induction gives constructible loci for the genera. Apply Lemma 6 on the genus-at-least-two strata and use Bézout with the resulting equation.

For a complex plane curve with no defining equation over $\mathbb Q$ up to scalar, more than $D^2$ rational points would force every conjugate under $\operatorname{Aut}(\mathbb C/\mathbb Q)$ to coincide with it, by Bézout. Normalizing one nonzero coefficient to one would then give rational coefficients. For curves in higher-dimensional space apply a generic rational linear projection to a plane, birational on the curve and separating any specified finite subset of its rational points. To see generic birationality, for each distinct pair of points equality of the two linear outputs imposes two independent conditions on the projection. The pair space has dimension two, so the general projection identifies at most finitely many pairs. We can avoid identifications in the specified subset by finitely many additional open conditions. Rational matrices are Zariski dense. The degree does not increase, and geometric genus is birationally invariant. Bounding every finite subset proves the assertion. $\square$

## 6. Irrational landmarks and the proof of Theorem 2

Fix the eight landmarks and let $T$ be any finite subset of $L(P)$. Order the landmarks with the first three noncollinear. Write $d_i(z)=|z-p_i|$ and use the real affine coordinates

$$
                   u=d_1^2-d_2^2,\qquad v=d_1^2-d_3^2.
$$

The linear parts are twice the independent vectors $p_2-p_1,p_3-p_1$. This is an invertible affine change of coordinates. Write $F_i(u,v)=d_i^2$ in the new coordinates. The polynomials $F_i$ are quadratic over $\mathbb R$, and at points of $T$ both coordinates and all eight distances are rational. We identify $T$ with its image in the new coordinates.

We claim there exist rational polynomials $G_i$ of degree at most two agreeing with $F_i$ on $T$ and a nonzero polynomial $P_0(u,v)$ of absolutely bounded degree vanishing on $T$. There are two cases.

**Independent evaluations.** Suppose the evaluation map on polynomials of degree at most two is injective on $T$. Six independent evaluations determine every $F_i$ over $\mathbb Q$, by solving rational linear equations. Take $G_i=F_i$. The variety

$$
             W_G:\quad w_i^2=G_i(u,v)\quad(1\le i\le8)
$$

belongs to a fixed constructible family. Over the complex numbers the family consists of the equations in Section 3 after arbitrary invertible affine changes of the two base coordinates, with the two lists of finite marks separately distinct. Its coefficient locus is constructible by elimination of the marks and affine change. Each geometric fiber is integral and of general type by Lemma 4, and the same proof works at a geometric generic point. We apply Lemma 6 to the **coefficients** of the $G_i$. They are rational, even if the change of coordinates and the individual marks are transcendental.

Let $R$ be the bounded-degree polynomial given there. Multiply its $2^8$ sign changes in the $w_i$ and replace every $w_i^2$ by $G_i$. The result is a polynomial $P_0$ in $u,v$ of degree at most $2^8\deg R$. It is nonzero by integrality and the independent sign automorphisms. Every point of $T$ has a rational lift, so $P_0$ vanishes there.

**Dependent evaluations.** A nonzero rational polynomial $P_0$ of degree at most two already vanishes on $T$. For each $i$ the linear equations requiring a quadratic to agree with the known values $d_i^2$ on $T$ have rational coefficients and right sides. They have the real solution $F_i$, hence a rational solution $G_i$. These replacement polynomials need only agree on $T$.

**Passing to curves.** Let $D\ge2$ bound $\deg P_0$ in both cases. Decompose its zero locus into at most $D$ irreducible curves over $\mathbb C$. A component $C$ with at most $2\deg C$ points of $T$ costs only that many exceptions. On every other component all differences $F_i-G_i$ vanish identically by Bézout. This recovers the genuine distance functions on $C$ in the second case.

The inverse image of $C$ in $W_G$ is defined by the equation of $C$ and eight quadratics. Its irreducible components have sum of degrees at most $2^8\deg C$, by the affine Bézout inequality. The map to $C$ is finite. Point components, if any, cost at most the same degree bound. On curve components of geometric genus at least two, Corollary 7 uniformly bounds the rational lifts. Each remaining curve is a curve on the original complex distance surface after the inverse affine change, because $F_i=G_i$ on $C$. By Theorem 5 its real projection lies on an admissible generalized circle, or has at most one point if a coordinate is constant.

These bounds are independent of $T$ and the landmarks. For instance, putting $E=256D$ and writing $U$ for the bound in Corollary 7 with $(m,D)=(10,E)$, one may take

$$
                         M=2D+E(U+1).
$$

Every admissible line contains at least four finite landmarks, and every admissible ordinary circle at least five. Each is determined by some triple of finite landmarks, giving the bound 56. Apply the bound to arbitrary finite subsets of $L(P)$ outside the union of these circles. This proves Theorem 2. $\square$

**Corollary 8 (fixed algebraic locus, unconditional).** Fix eight noncollinear landmarks as in Theorem 2 and a proper algebraic subset $V$ of the real plane. Outside the admissible circles, $V\cap L(P)$ is finite.

**Proof.** Work with the entire intersection in place of $T$. The given locus supplies $P_0$ in the affine coordinates, with real coefficients allowed. The rational interpolation systems have a finite basis of rows and a real solution, hence a rational solution even for an infinite set of evaluations. The rest of the passage to curves works as above. A curve with infinitely many rational points is defined over $\mathbb Q$ by invariance of its Zariski-dense rational subset under field automorphisms. Use Faltings on its smooth projective normalization if its genus is at least two, discarding finitely many singular points. Theorem 5 handles the remaining curves. This needs no uniformity and no non-density theorem for surfaces. $\square$

## 7. From eight landmarks to two large sets

For an explicit choice in terms of the uniform bounds, let $U_0$ be the bound in Corollary 7 for curves in $\mathbb A^{6}$ of degree at most $32$. Choose an integer

$$
                N>\max\{10,\ M+56(M+112),\ 2U_0\}.
$$

Suppose first that $A$ contains a noncollinear triple. Pick any eight points of $A$ including that triple. By Theorem 2 some admissible generalized circle $\Gamma$ contains more than $M+112$ points of $B$.

If $A\cup\{\infty\}$ meets three distinct two-element orbits of $\iota_\Gamma$, select representatives from the finite points of $A$ for each of those orbits other than the one already represented by $\infty$. Include a noncollinear triple and fill out to eight distinct points of $A$. The new eight landmarks exclude $\Gamma$ from their admissible circles. Each of at most 56 other generalized circles meets $\Gamma$ in at most two points. Theorem 2 now gives $|B\cap\Gamma|\le M+112$, a contradiction. Thus the asserted orbit bound holds for $A$, and $|A\cap\Gamma|\ge N-4>M+112$.

If $B$ contains a noncollinear triple, apply the same exclusion argument with the roles reversed, keeping this very same $\Gamma$. If $B$ is collinear, its line must coincide with $\Gamma$ because they have more than two common points. This proves the assertion whenever at least one set is noncollinear.

### Two collinear sets

Suppose $A$ and $B$ are contained in distinct lines. Parametrize the line of $B$ by signed Euclidean length $s$. The squared distance to $a\in A$ is

$$
                     (s-c_a)^2+h_a^2
$$

where $c_a$ is its projected coordinate and $h_a$ its distance to the line. At most one $a$ has $h_a=0$.

If two $c_a$ differ, use the difference of the corresponding squared distances as an affine parameter $t$. It is rational on $B$. Every squared distance is a quadratic in $t$ with rational coefficients, by interpolation at three distinct points of $B$. Choose three points of $A$ off the line having distinct pairs $(c_a,h_a)$. This is possible because a pair has at most two preimages. Their quadratics have disjoint pairs of nonreal roots. Adjoining the three square roots gives a geometrically integral curve over $\mathbb Q$ with six branch values. Its genus exceeds one by Riemann–Hurwitz. It embeds affinely using $t$ and three roots and has degree at most eight. Every point of $B$ gives a distinct rational lift, contradicting the bound $U_0$ after padding with zero coordinates.

If all $c_a$ coincide, take $t$ equal to one squared distance. Each other squared distance equals $t$ plus a rational constant, by evaluation at any point of $B$. There are at least five distinct constants, since each occurs at most twice. Adjoin the square roots of five distinct translates of $t$. The five finite roots and infinity are six branch values, and again the cover is geometrically integral of genus greater than one. Its affine degree is at most 32. Each $t$ corresponds to at most two points on the line, giving $|B|\le2U_0$, again impossible.

In both covers independence follows from a simple zero private to each radicand. The branch computation is the one in (1). If the two lines coincide there are no exceptions. This finishes Theorem 1. $\square$

## 8. Why four and three cannot be reduced

The following explicit example works even with all within-set distances rational. On

$$
                    E:\quad Y^2=X(X+81)(X+25)
$$

take $P=(144,2340)$. The cubic has distinct roots. The duplication formula gives

$$
        X(2P)=\left(\frac{144^2-81\cdot25}{2\cdot2340}\right)^2
             =\left(\frac{2079}{520}\right)^2.
$$

This is nonintegral. Indeed translate $X$ by writing $U=X+106/3$ and then scale to $U'=9U$, $Y'=27Y$. This gives an integral short Weierstrass equation, and $U'(2P)=9X(2P)+318$ is still nonintegral. The Nagell–Lutz theorem shows $P$ has infinite order.

For every positive $n$, each of $X(2nP)$, $X(2nP)+81$ and $X(2nP)+25$ is a rational square. For a root $e$ of the cubic, translate that root to zero. The formula for the curve $y^2=x(x+a)(x+b)$ is

$$
                        x(2Q)=\left(\frac{x(Q)^2-ab}{2y(Q)}\right)^2.
$$

Consequently the positive square roots $t_n=\sqrt{X(2nP)}$ form an infinite set of distinct rational numbers. Equality of two $X$-coordinates would identify the corresponding multiples up to sign. All points of

$$
           S=\{t_n:n\ge1\}\ \cup\ \{9i,-9i,5i,-5i\}
$$

have pairwise rational distances. The four imaginary points lie off the real line. Every other generalized circle meets that line in at most two points.

For the circle example invert about $5i$ with radius one, omit the old center and adjoin $5i$ as the image of infinity. Inversion divides the distance between two points by the product of their distances to the center. Distances from the adjoined point are reciprocals of the original distances to the center. All are rational. The completed real line maps to a circle with exactly three points of the new set off it. Taking $A=B$ in each example proves both sharpness assertions.

## 9. Effectivity of the uniform argument

This section concerns only the last assertion of Theorem 1. Instead of assuming an algorithm for a minimal exceptional locus, we use the prescribed-constant clause of [Theorem A][OAI-A]. Here are details of a terminating procedure.

1. **Effective non-density for a given smooth projective target.** For the big canonical bundle $K_X$, search for $m>0$ and a nonzero section $\sigma$ of $mK_X$. Choose an ample twist $H$ so $H$ and $K_X+H$ are globally generated and the latter gives a projectively normal embedding. One can fix a sufficiently high power of a very ample bundle as $K_X+H$ and test the required section multiplications. Present $h_{K_X}$ by the difference of the two projective heights. Off $\{\sigma=0\}$ there is a computable lower bound $h_{K_X}\ge -c$. Indeed, multiply $\sigma$ by all degree-$m$ products of generators of $H$ and express the results as homogeneous degree-$m$ polynomials in the embedding coordinates. Their image height equals $m h_H$ wherever $\sigma$ does not vanish, and the polynomial height upper bound is effective. Take the empty boundary, degree bound one, $A=K_X$ with the same presentation, and $\epsilon=1/2$ in Theorem A. Prescribe an integer constant less than $-c/2-d(K)$. The computed exceptional set together with $\{\sigma=0\}$ contains every $K$-point and is proper.
2. **Finding the map in Lemma 6.** Over the algebraic numbers, enumerate fiber exponents, finite coefficient fields, smooth geometrically integral projective targets of positive dimension, rational maps and pluricanonical sections on the targets. Test the equations and dominance of each map by elimination. Require the ratios of the supplied sections of a common pluricanonical power to give a map with image of full dimension. This finite test certifies general type. The fibered power theorem guarantees success for the search on the dominating component. The search uses the existence theorem only for termination.
3. **Working over the base.** The coefficient loci are obtained by polynomial elimination. For plane curves one may compute the geometric genus over the generic point by normalization, spread out the smooth projective model and the birational maps, and restrict to the open where the model is smooth with integral fibers and the birational identities hold on fiberwise dense opens. These conditions are constructible. On this open the genus is constant after making the model flat. Recurse on the complement. In Lemma 6 the pullback of the computed exceptional set, the degree of an equation for it, and the locus where that equation vanishes identically on a fiber are also accessible by elimination. Splitting into finitely many pieces of strictly smaller dimension terminates.
4. **Taking bounds.** Maximize the resulting equation degrees on the finitely many pieces. Use the sign product of Section 6 and the Bézout bounds in Corollary 7 and Sections 6–7. The number fields used for the search are fixed separately for those pieces, never chosen from the coordinates of an individual real landmark set.

This procedure makes no claim about feasible running time. For the qualitative conclusions it suffices to use BL and omit this entire section.

## References and credits

- D. Abramovich, [*A high fibered power of a family of varieties of general type dominates a variety of general type*][Abr], Invent. Math. **128** (1997), 481–494.
- K. Ascher, L. Braune and A. Turchet, [*The Erdős–Ulam problem, Lang’s conjecture, and uniformity*][ABT], Bull. London Math. Soc. **52** (2020), Theorem 1.1 and Proposition 5.1.
- P. Corvaja, A. Turchet and U. Zannier, [*Rational distances from given rational points in the plane*][CTZ], Geom. Dedicata (2025).
- G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. **73** (1983), 349–366.
- OpenAI, [*Vojta’s conjecture and strong Bombieri–Lang*][OAI], preprint, December 11, 2026, [Theorem A][OAI-A] and [Theorem C][OAI-C].
- J. Shaffaf, [*A solution of the Erdős–Ulam problem on rational distance sets assuming the Bombieri–Lang conjecture*][Sh], Discrete Comput. Geom. **60** (2018), 283–293.
- J. Solymosi and F. de Zeeuw, [*On a question of Erdős and Ulam*][SdZ], Discrete Comput. Geom. **43** (2010), 393–401.
- T. Tao, [*The Erdős–Ulam problem, varieties of general type, and the Bombieri–Lang conjecture*][Tao], December 20, 2014.
- Dugongue, [*Points at rational distance from four centres are uniformly few, or fill a rational or elliptic family*][Four], online manuscript, December 2026.

Wentao Li proposed the research task. ChatGPT (OpenAI) developed the arguments and prepared this draft and the [finite checks](check.js). The OpenAI preprint cited as arithmetic input is a separate work.

[Abr]: https://arxiv.org/abs/alg-geom/9604024
[ABT]: https://arxiv.org/abs/1901.02616
[CTZ]: https://doi.org/10.1007/s10711-025-01019-0
[OAI]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf
[OAI-A]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L266
[OAI-C]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L437-L453
[Sh]: https://arxiv.org/abs/1501.00159
[SdZ]: https://arxiv.org/abs/0806.3095
[Tao]: https://terrytao.wordpress.com/2014/12/20/the-erdos-ulam-problem-varieties-of-general-type-and-the-bombieri-lang-conjecture/
[Four]: https://github.com/Dugongue/MathProofs/tree/aea3df26edb9c8a17f415912b9a7c287ae31f4c4/RationalDistancePointsFromFourCentresAreUniformlyFewOrFillACurveFamily
