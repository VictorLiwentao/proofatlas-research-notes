# When permuting a block guarantees a simultaneous Frankl certificate

Let a finite union-closed family \(F\) have a nonempty member. Fix a nonempty block \(X\) of \(a\) ground elements. Suppose every permutation of \(X\), fixing the complement pointwise, preserves \(F\). The uniform distribution on \(X\) is a simultaneous half-frequency certificate if either of these conditions holds.

1. Some nonempty member of \(F\) lies in \(X\).
2. Every nonempty member of \(F\) meets \(X\).

A certificate here means that for **each** nonempty inclusion-upset \(U\) of \(F\), a uniform member \(B\) of \(U\) satisfies \(\mathbb E|B\cap X|\ge a/2\). The upset may have arbitrary symmetry.

**Proof.** Fix the part \(E\) outside \(X\), and write \(F_E=\{D\subseteq X:E\cup D\in F\}\) and \(U_E=\{D\subseteq X:E\cup D\in U\}\). If a nonempty \(k\)-set belongs to \(F_E\), all \(k\)-sets do. For \(1\le k<a\), every \((k+1)\)-set is the union of two of its \(k\)-subsets. Induction gives the whole tail of sizes \(k,\dots,a\).

Give each \(D\subseteq X\) signed weight \(2|D|-a\). If the empty set is absent from \(U_E\), this slice is increasing in the full Boolean lattice on \(X\), since each superset of a positive member belongs to \(F_E\). Its total signed weight is nonnegative. For any coordinate \(x\), adjoining \(x\) injects the members omitting \(x\) into those containing it. Sum over \(x\).

If the empty set is in \(U_E\), the entire slice \(F_E\) is in \(U_E\). Whenever the slice contains a positive member, its positive part is precisely a tail starting at some \(k\ge1\). Its signed weight is

\[
\sum_{i=k}^a (2i-a)\binom ai=a\binom{a-1}{k-1}\ge a.
\]

The identity telescopes by writing each summand as \(a[\binom{a-1}{i-1}-\binom{a-1}{i}]\). Thus the empty set's weight \(-a\) is covered. The only potentially negative slice consists of the empty set alone.

Under condition 1, union with a nonempty member contained in \(X\) supplies a positive member in every slice that contains the empty set. Under condition 2, a negative slice could only occur for \(E=\varnothing\). In that case \(\varnothing\in U\), so \(U=F\). Some other slice contains a positive member because \(F\) has one. This other slice omits the empty set by condition 2, and its positive cardinality tail contributes at least \(a\) by the same identity. Summing the slices in either case proves the claim.

**Consequence for search.** Suppose the ground set partitions into two nonempty blocks and \(F\) is invariant under independent full permutations within both blocks. Some single block always supplies a uniform simultaneous certificate. If a nonempty member lies entirely in one block, use condition 1. Otherwise every nonempty member meets both blocks and either block works by condition 2. Looking for an infeasible simultaneous half-frequency certificate within this symmetry class cannot disprove Frankl. Other actions, such as vertex relabeling on the edges of a complete graph, permit different families.

This is a search reduction for the [simultaneous formulation](note.md). No publication-priority claim is made.

The [finite checker](check_block_symmetry.py) independently enumerates every family on four labelled elements and checks each applicable block against all upset traces. For one fixed block of size 1, 2, 3 or 4, respectively, it found 1,586, 302, 42 and 8 eligible families and no failed inequality.
