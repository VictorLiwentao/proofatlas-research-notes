# Conjugacy of shifts of finite type: changing the edges between two components

Research notes for Wentao Li · December 8, 2026 · Partial result

**Question.** Given two finite square nonnegative integer matrices, can an algorithm always decide whether their two-sided edge shifts are topologically conjugate? An elementary strong shift equivalence over the nonnegative integers is a pair of factorizations \(A=RS, B=SR\) with rectangular nonnegative integer matrices. Williams's theorem identifies conjugacy with the existence of a finite chain of these moves, with no prescribed bound on intermediate matrix sizes. Bilich, Dor-On and Ruiz explicitly identify the decision problem as open in their 2026 introduction. [ProofAtlas #407](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-conjugacy-of-shifts-of-finite-type) · [Williams (1973)](https://doi.org/10.2307/1970908) · [Bilich, Dor-On and Ruiz (2026)](https://doi.org/10.1007/s00208-026-03544-z)

## A constructive sufficient condition

Fix primitive nonnegative integer matrices \(P,Q\) of sizes \(m,n\). Primitive means that some positive power has strictly positive entries. For a nonzero nonnegative integer matrix \(X\) of size \(m\times n\), set
\[
 M(X)=\begin{pmatrix}P&X\\0&Q\end{pmatrix},\qquad
 D(Z)=PZ-ZQ,\quad Z\in\mathbb Z^{m\times n}.
\]
The graph has two mixing components. Only the edges from the first component to the second vary.

**Proposition.** If \(Y-X=D(Z)\) for an integral matrix \(Z\), and \(X,Y\) are nonzero and nonnegative, then \(M(X)\) and \(M(Y)\) are strong shift equivalent over the nonnegative integers. The proof constructs a chain of square factorizations, all of size \(m+n\). Solvability of the displayed integer equation can be tested by Smith normal form.

**Consequence.** When the characteristic polynomials have nonzero resultant \(r\), these couplings give at most \(|r|\) conjugacy classes. In particular, if \(|r|=1\), every nonzero coupling gives the same two-sided shift up to conjugacy. Indeed, over the complex numbers the eigenvalues of the linear map \(D\) are all differences \(\lambda_i(P)-\lambda_j(Q)\), with multiplicity. This follows by triangularizing the two factors in the Kronecker representation of \(D\). Its integer determinant is the resultant, up to sign. A nonsingular integer linear map has image of index equal to the absolute determinant. The proposition puts each represented coset in a single conjugacy class. Distinct cosets can still give conjugate shifts.

### Proof of the proposition

**1. Enlarge both couplings.** Write \(U_E=\left(\begin{smallmatrix}I&E\\0&I\end{smallmatrix}\right)\). Multiplying \(\operatorname{diag}(P,I)\) and \(\left(\begin{smallmatrix}I&X\\0&Q\end{smallmatrix}\right)\) in opposite orders gives \(M(PX)\) and \(M(X)\). The factors \(\operatorname{diag}(I,Q)\) and \(\left(\begin{smallmatrix}P&X\\0&I\end{smallmatrix}\right)\) likewise give \(M(X)\) and \(M(XQ)\). Thus we may replace \(X,Y,Z\) by \(P^h X Q^h,P^h Y Q^h,P^h ZQ^h\). The equation is preserved because \(D(P^hZQ^h)=P^hD(Z)Q^h\).

Let \(C\) be the largest row sum of \(P\) plus the largest column sum of \(Q\). Choose \(h\) so that every entry of both enlarged couplings is at least \(2C\). To justify termination, take a common power making both blocks strictly positive. For a positive integer matrix of size \(d>1\), the minimum entry of its \(j\)-th power is at least \(d^{j-1}\). A positive scalar greater than one grows under powers as well. Since each coupling has a positive entry, such a common power can be iterated until it suffices. The one exception is \(P=Q=[1]\), when \(D=0\) and the hypothesis already gives \(X=Y\).

**2. Realize a signed change using nonnegative factors.** For a matrix unit \(E\) and any nonnegative \(T\), the factors \(U_E\) and \(M(T)\) give
\[
 U_E M(T)=M(T+EQ),\qquad M(T)U_E=M(T+PE).
\]
This realizes a change by \(+D(E)\) whenever the current coupling dominates \(EQ\), and a change by \(-D(E)\) whenever it dominates \(PE\).

**3. Order the changes so that each one is legal.** Use \(X',Y',Z'\) for the enlarged matrices. For each nonzero coordinate \(z\) of \(Z'\), schedule unit increments of its sign at times \(1/|z|,\ldots,|z|/|z|\). Sort all events by time, breaking ties in any order. Immediately before or after any event at time \(t\), the cumulative integer matrix \(W\) differs from \(tZ'\) in each entry by at most one, including during a tie. Hence every entry of \(D(W-tZ')\) has absolute value at most \(C\), by the row- and column-sum bounds. The current coupling is
\[
 X'+D(W)=(1-t)X'+tY'+D(W-tZ').
\]
Its entries are at least \(C\). Each entry of \(EQ\) and \(PE\) is at most \(C\), so the next move has nonnegative factors. The last cumulative matrix is \(Z'\), giving exactly \(Y'\). Reverse the enlargements of \(Y\) to finish. If \(Z'=0\) the middle chain is empty.

## What the test can and cannot distinguish

**A concrete positive certificate.** Let \(P=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)\) and \(Q=[2]\). Here \(\det(P-2I)=1\), so every nonzero column of edge counts gives the same conjugacy class. For example \((1,0)^t\) goes to \((1,1)^t\) by left multiplication by \(P\), then to \((0,3)^t\) by the reverse shear for the second matrix unit. Both steps are elementary strong shift equivalences.

**An exact arithmetic test when the components are full shifts on one vertex each.** Write \(P=[a],Q=[b]\) with \(a,b\ge1\), and let \(c,e>0\) be the two coupling counts. Put \(d=|a-b|\). Allow multiplication of either count by primes dividing \(ab\). Then \(M(c)\) and \(M(e)\) are conjugate precisely when some resulting pair is congruent modulo \(d\). For \(d=0\), interpret congruence as equality.

*Necessity.* Composing an elementary chain gives shift-equivalence matrices \(R,S\ge0\) with \(M(c)R=R M(e)\), \(M(e)S=S M(c)\), and \(RS=M(c)^k\) for some \(k\). Indeed one takes the forward factors in order and the reverse factors in reverse order and uses the intertwining identity at each step. The top-left entries of the two intertwining equations force \(R_{21}=S_{21}=0\) since \(c,e>0\). Put \(u=R_{11}, v=R_{22}\). The diagonal of \(RS\) shows that \(u\) divides \(a^k\) and \(v\) divides \(b^k\), with both positive. The top-right entry gives \(ue-vc=(a-b)R_{12}\).

*Sufficiency.* A prime \(p\mid a\) yields the factors \(\operatorname{diag}(p,1)\) and \(\left(\begin{smallmatrix}a/p&c\\0&b\end{smallmatrix}\right)\), whose products have couplings \(pc,c\). For \(p\mid b\), use \(\operatorname{diag}(1,p)\) and \(\left(\begin{smallmatrix}a&c\\0&b/p\end{smallmatrix}\right)\). After the prime multiplications the two counts differ by an integral multiple of \(a-b\), so the proposition applies. For \(d>0\), reachability under prime multiplication is a finite search in \(\mathbb Z/d\mathbb Z\); test whether the two reachable sets intersect. For \(d=0\), remove all prime factors of \(ab\) from each count and compare. This also covers \(a=b=1\).

For \(a=2,b=7\), the counts 1 and 3 are conjugate: multiply 1 by 2 three times and use the shear \(8=1+7\leftrightarrow1+2=3\). Counts 1 and 5 are not conjugate: neither 2 nor 7 is zero modulo 5, so products starting at 1 cannot reach 0. All of these matrices have exactly the same traces of all positive powers. This example also shows why different cosets of \(D\) cannot in general certify nonconjugacy.

## Relation to the full problem and prior work

This gives positive certificates for fixed primitive components and a complete test in the single-vertex full-shift component family. It does not bound arbitrary changes of presentation or decide the general conjugacy problem. Kim and Roush's counterexample already has just two irreducible components, so replacing strong shift equivalence by ordinary shift equivalence in this research program would be invalid. A concrete next question is which actions of component self-conjugacies on the connecting data can be realized, beyond the prime multiplications above. One would need to prove necessity as well as give positive factorizations. [Kim and Roush (1992)](https://doi.org/10.1090/S0894-0347-1992-1130528-4)

**Priority.** These are working derivations. Relevant predecessors include Handelman's extension-theoretic treatment of reducible chains and Baker's work on shear adjacency. The precise overlap of their results with the sufficient condition and scalar test above remains unchecked. No novelty or full solution is claimed. [Handelman (1982)](https://doi.org/10.1090/conm/010/658508) · [Baker (1987)](https://doi.org/10.1016/S0024-3795(87)90319-3)

The accompanying [certificate check](check.py) uses exact integer matrices to verify both factor products at each step of the examples and of the constructive argument on explicit inputs.
