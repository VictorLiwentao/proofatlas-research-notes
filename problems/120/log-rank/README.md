# Log-rank and cancellations in signed rectangle decompositions

10 December 2026. Private working note. The deterministic log-rank conjecture remains open. The deductions below give a protocol for a restricted class and an obstruction to extending it using a particular choice of generators. I make no claim of priority for either deduction.

## Known results and the target

Let \(M\in\{0,1\}^{X\times Y}\) be a finite, total communication matrix, let \(r=\operatorname{rank}_{\mathbb R}M\), and let \(D(M)\) be the worst-case number of bits in an exact deterministic two-party protocol. Alice holds the row and Bob the column. All logarithms below are base two. Lovász–Saks asks whether absolute constants \(C,c\) give \(D(M)\le C\log^c(2+r)\) for every such matrix. A protocol's accepting leaves partition the ones into rank-one rectangles, so \(r\le2^{D(M)}\) under the convention that leaves have public output. Passing to the sign matrix changes rank by at most one. [Lovett](https://arxiv.org/abs/1306.1877)

Sudakov and Tomon prove \(D(M)=O(\sqrt r)\), improving Lovett's \(O(\sqrt r\log r)\). They obtain a monochromatic rectangle containing at least a \(2^{-O(\sqrt r)}\) fraction on each side. Near-quadratic separations in \(\log r\) are known on the lower side. An August 2026 preprint by Song states the explicit bound \(D(M)=\Omega((\log r)^2/\log\log r)\). This note uses only the general upper bound and the signed-decomposition theorem below. [Sudakov–Tomon](https://arxiv.org/abs/2311.18524) · [Song](https://arxiv.org/abs/2608.01812)

Hambardzumyan, Lovett and Shirley, Theorem 1.2, show that \(M\) is the sum of \(s=O(r\log(2+r))\) signed rectangle indicators. Their generators can be taken from a maximal set of actual columns with distinct subset sums. Each target column has a linear expansion over the generators with coefficients in \(\{-1,0,1\}\). Each generator and each sign yield a rectangle. Their theorem controls the number of rectangles. The number that meet at one input is the parameter studied here. [Hambardzumyan–Lovett–Shirley, v3](https://arxiv.org/abs/2510.02583v3)

## A direct protocol from a rectangle decision list

Rectangle decision lists were introduced as *rectangle overlays* by Papakonstantinou, Scheder and Song. Impagliazzo and Williams's product method gives a monochromatic rectangle of inverse-polynomial fractional size for a length-\(L\) list. A restriction to any submatrix preserves the list-length upper bound. Combined with the Nisan–Wigderson reduction from hereditary monochromatic rectangles to deterministic communication, this already yields the quasipolynomial equivalence below. The strip proof gives an explicit direct simulation. [Papakonstantinou–Scheder–Song](https://eccc.weizmann.ac.il/report/2013/189/) · [Impagliazzo–Williams](https://doi.org/10.1109/CCC.2010.32) · [Application to decision lists, Proposition 5 and Theorem 7](https://arxiv.org/abs/2104.02563) · [Nisan–Wigderson reduction, Theorem 1.4 and its proof](https://arxiv.org/abs/1306.1877)

An ordered list of \(L\) rectangles with bit labels computes the label of the first rectangle containing the input, with an agreed default bit if none does. Let \(r\ge1\). If such a list computes \(M\), then

\[
D(M)\le 2\lceil\log(L+1)\rceil\lceil\log r\rceil+2.
\]

To prove this, start a round on the current rectangle \(X'\times Y'\), of rank \(k>1\). Construct a public sequence of smaller domains as follows. Examine the rectangles in order. Discard any rectangle with empty intersection with the remaining domain. Every earlier list entry has an empty intersection with that domain. Thus the current list rectangle \(A\times B\), restricted to the remaining domain, is monochromatic.

Write \(N\) for the matrix on the remaining domain. The sum of the ranks of the row strip \(N[A,:]\) and the column strip \(N[:,B]\) is at most \(\operatorname{rank}N+\operatorname{rank}N[A,B]\le k+1\). Indeed the columns with indices in \(B\) span a subspace of \(\operatorname{im}N\), and coordinate projection onto \(A\) sends that subspace onto the column space of \(N[A,B]\). Rank-nullity proves the inequality. Choose a strip of rank at most \(\lfloor(k+1)/2\rfloor\), breaking ties publicly, record the strip, and delete its rows or its columns from the remaining domain. This exhausts the current list rectangle.

Each party inspects this public construction and sends the list index at which their input coordinate was deleted, with index \(L+1\) for a surviving coordinate. If both survive, the default is correct. Otherwise the smaller index identifies a public strip containing the input. The players recurse on this strip. If both indices are transmitted, the additional information can be ignored in the recursion. The next rank satisfies \(k'-1\le\lfloor(k-1)/2\rfloor\). At most \(\lceil\log r\rceil\) rounds reach rank at most one. A rank-one Boolean matrix has rectangular support, which both parties can test in two bits. An all-zero matrix is constant. This proves the bound.

A deterministic protocol of cost \(d\) gives a list of at most \(2^d\) disjoint monochromatic leaves. In particular, proving that every rank-\(r\) matrix has a rectangle decision list of length \(2^{\operatorname{polylog}(2+r)}\) would suffice for the full conjecture, and the conjecture implies this list bound. A cover of the ones by \(L\) all-one rectangles is itself a decision list with default 0, whether or not the rectangles overlap. Hence universal quasipolynomial bounds on one-sided covers and on one-sided partitions are also equivalent to log-rank. The protocol-to-partition direction uses the accepting leaves. The one-sided partition formulation is classical. [Hambardzumyan–Lovett–Shirley, Introduction](https://arxiv.org/abs/2510.02583v3)

## The effect of bounded cancellation

Write \(M=P-Q\) pointwise, where \(P,Q\) count covering rectangles with positive and negative signs in a fixed decomposition with \(s\ge1\) terms. Suppose \(\max Q=t\). Then

\[
D(M)=O\!\left((t+1)\log(2s)\log(2+r)\right).
\]

For \(j=t,t-1,\dots,0\), first list intersections of all \((j+1)\)-subsets of positive rectangles, each labeled 1. Then, when \(j\ge1\), list intersections of all \(j\)-subsets of negative rectangles, each labeled 0. Use default 0. Each intersection is a rectangle. On input reaching stage \(j\), \(Q\le j\). Hitting a positive intersection implies \(P\ge j+1\), hence \(M=1\) because \(M\in\{0,1\}\). Otherwise \(P\le j\). Hitting a negative intersection now implies \(Q=j=P\), hence \(M=0\). If neither happens and \(j>0\), then \(Q\le j-1\). At the final default, \(P=0\). The list has at most \(2(s+1)^{t+1}\) entries, giving the bound above. More precisely one can count only distinct nonempty intersections within each level.

Thus it would suffice to construct signed decompositions with \(s\) polynomial in \(r\) and \(t\) polylogarithmic in \(r\). The next example rules out one way to prove this sufficient condition.

## Proved obstruction — either choice of a one-sided generator dictionary can have large overlap

For even \(k\ge 4\), let \(W\) have rows \(i\in[k]\), columns the \(k/2\)-subsets \(S\subseteq[k]\), and entries \(1[i\in S]\). Take \(M_k=\operatorname{diag}(W,W^{\mathsf T})\). The columns of \(W\) span all coordinate differences by swapping one element of a half-set. They also contain a vector with nonzero coordinate sum. Thus \(\operatorname{rank}W=k\) and \(r(M_k)=2k\). The matrix has a partition into \(2k\) positive rectangles by using row stars of \(W\) and column stars of \(W^{\mathsf T}\). A protocol exchanges the block labels and sends the index from the side with only \(k\) possibilities. Hence \(D(M_k)\le\lceil\log k\rceil+3\), including a public output bit.

For any fixed constant \(C\), consider **any** dictionary of at most \(Ck\log k\) actual columns of \(M_k\) with ternary coefficients representing every column. Project generators and targets onto the first \(k\) rows. Generators from the other block vanish. The surviving generators all have weight \(k/2\) and must generate all \(\binom{k}{k/2}\) half-set indicators. If at most \(h\) such generators appear in each representation, a dictionary of size \(u\) gives at most \(\sum_{i=0}^h 2^i\binom ui\) possible vectors. For \(1\le h\le u\), this is at most \((2eu/h)^h\), by applying the binomial theorem with parameter \(h/(2u)\). By contrast \(\binom{k}{k/2}\ge 2^k/(k+1)\). With \(u\le Ck\log k\) and \(h=\lfloor c k/\log\log k\rfloor\), the logarithm of the upper bound is \((c+o(1))k\). Taking any fixed \(0<c<1\) and sufficiently large \(k\) yields a contradiction. If \(u<h\), all ternary sums already number at most \(3^h=2^{o(k)}\). Therefore some target requires \(\Omega(k/\log\log k)\) nonzero first-block coefficients.

Let \(p,q\) count those positive and negative coefficients for that target. Summing its coordinates gives \((p-q)k/2=k/2\), so \(p-q=1\). Its negative generators cover a total of \(qk/2\) incidences over the first \(k\) rows. Some cell of that target column consequently has negative multiplicity at least \(q/2=(p+q-1)/4=\Omega(k/\log\log k)\). Switching to a dictionary of rows faces the identical obstruction in the transposed block. This applies to every generator choice and every ternary expansion in this one-sided construction, including the construction used for the general signed-decomposition theorem.

The unrestricted positive decomposition on the same example has \(t=0\). It uses both orientations. The example separates the proven signed length guarantee from the overlap guarantee needed by this approach.

## Remaining gap

The decision-list conversion spends up to \(\log\binom{s}{j}\) bits to describe an intersection witness at level \(j\). Dense cancellations can force \(j\) to be large in both one-sided generator constructions. The example permits short descriptions after choosing the two orientations on different blocks. I have no proof that arbitrary low-rank matrices admit such a decomposition, or that their high-overlap layers have a short alternative decision list. The bounds in this note give no improvement on the general \(O(\sqrt r)\) upper bound.

## Finite checks

Run `python check.py` with SymPy installed. Among all \(3^9\) signed selections of the nine nonempty rectangles on a \(2\times2\) grid, 1,033 have Boolean sums. The script checks the ordered cancellation witnesses and the strip protocol on all of them. It independently checks all 12,350 labeled rectangle lists of lengths zero through three on that grid, counting both defaults, and three rank-five matrices. All checks passed. The asymptotic claims use the proofs above.
