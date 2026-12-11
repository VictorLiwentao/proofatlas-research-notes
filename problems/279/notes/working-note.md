---
title: "Pythagorean triples under a quadratic refinement of a multiplicative coloring"
date: "Research note, December 8, 2026"
geometry: margin=0.95in
fontsize: 11pt
colorlinks: true
---

Erdős and Graham’s question, ProofAtlas #279, asks whether every finite coloring of the positive integers admits positive $x,y,z$ of the same color with $x^2+y^2=z^2$. This note proves a restricted theorem and records the quantifier that prevents the argument from settling the question. The argument uses the published finite-image multiplicative result of Frantzikinakis, Klurman and Moreira. It is also implied as an input by Azevedo and Moreira’s Theorem 1.2. No claim of priority for the refinement is made.

# A finite transfer theorem

Let $V=\bigoplus_{p\ {\rm prime}}\mathbb F_2 e_p$ and $v(n)=\sum_p (v_p(n)\bmod 2)e_p$, where $v_p(n)$ is the exponent of $p$ in $n$. Let $G$ be a finite abelian group and let $\chi:\mathbb N\to G$ be completely multiplicative. Let $Q:V\to\mathbb F_2$ have $Q(0)=0$ and bilinear polar form
$$
B(u,v)=Q(u+v)+Q(u)+Q(v).
$$
Both finite- and infinite-rank forms are allowed. Let $F$ be any function from $G\times\mathbb F_2$ to a set of colors.

**Theorem.** There is a monochromatic Pythagorean triple for the coloring $n\mapsto F(\chi(n),Q(v(n)))$. More quantitatively, suppose $B_0$ has the following property: every completely multiplicative map to $G\times\mathbb F_2$ takes a common value on some positive Pythagorean triple in $[1,B_0]$. Then $B_0^3$ suffices for the refined coloring, uniformly over $Q,\chi,F$. The construction multiplies the small triple by a product of at most two primes.

**Existence of the input bound.** Frantzikinakis, Klurman and Moreira prove recurrence in the identity level of a finite-valued completely multiplicative function. To obtain the simultaneous finite-group statement one may use Azevedo and Moreira, Theorem 1.2, on finitely many circle characters separating points of $G\times\mathbb F_2$, with a neighborhood of $1$ excluding every other character value. Their conclusion is a triple in the identity level of the whole group. The compact space of prime-label assignments $(G\times\mathbb F_2)^{\{p\}}$ parametrizes all such homomorphisms. For each triple, equality of its three values is an open condition on this space because it tests finitely many primes. These conditions cover the space. A finite subcover gives $B_0$ depending only on the target group.

**Proof of the transfer.** Work in the subspace $V_0$ spanned by primes at most $B_0$. For the restriction of $B$ to $V_0$ let
$$
R=\{r\in V_0:B(r,u)=0\ \text{for all }u\in V_0\}.
$$
On $R$ the function $Q$ is linear. Extend its restriction to a linear functional $\lambda$ on $V_0$, then to $V$ by assigning zero on the remaining basis vectors. The function $Q'=Q+\lambda$ on $V_0$ vanishes on $R$ and is unchanged by adding an element of $R$. It descends to a quadratic function on $V_0/R$ with nondegenerate polar form.

Apply the input bound to $(\chi,\lambda\circ v)$. Write $a,b,c\in V_0$ for the exponent vectors of the resulting triple. Its $\chi$ values coincide and $\lambda(a)=\lambda(b)=\lambda(c)$. Seek $t\in V_0$ making $Q'(t+a)=Q'(t+b)=Q'(t+c)$. In the quotient the two equations are
$$
 B(t,a+c)=Q'(a)+Q'(c),\qquad
 B(t,b+c)=Q'(b)+Q'(c).
$$
If the three quotient points are distinct, then the two differences are linearly independent: over $\mathbb F_2$ two distinct nonzero vectors are independent. Nondegeneracy makes the corresponding linear functionals independent, so both equations can be satisfied. If some quotient points coincide, the corresponding equations agree or are identities, because $Q'$ descends to the quotient. The remaining nonzero functional, if present, takes either prescribed value.

In the prime-coordinate basis this consistent system has rank at most two. A basis of its column space uses at most two columns, so a solution $t$ can be chosen with at most two nonzero coordinates. Multiply the three integers by the product of those primes, with empty product one. Their $\chi$ values remain equal. The translated $\lambda$ values still coincide, so the translated $Q$ values coincide as well. Scaling preserves the Pythagorean equation and yields hypotenuse at most $B_0^3$. $\square$

For example, enumerate the primes as $p_1,p_2,\ldots$ and take $Q(v(n))=\sum_{j\geq1}v_{p_{2j-1}}(n)v_{p_{2j}}(n)\pmod2$. This tests interactions between arbitrarily late pairs of primes. With an additional independent two-valued multiplicative label it gives a four-color test. On a given integer the sum is finite. The accompanying script checks the translation step by exact bit arithmetic for all 1,024 quadratic functions with zero constant term on $\mathbb F_2^4$, including degenerate forms. The proof covers all ranks.

# Why arbitrary finite colorings remain out of reach

A bound uniform in the *displayed number of colors*, independent of the size of the multiplicative group used to generate the coloring, would settle #279. In fact, even without $Q$, this bound is equivalent to the full question.

To see the difficult direction, suppose $M(r)$ worked for every coloring of the form $F\circ\chi$ with at most $r$ displayed colors, over all finite abelian groups. Given any $r$-coloring on $[1,M(r)]$, choose a prime $\ell>M(r)$. The map
$$
\chi(n)=n/\ell^{v_\ell(n)}\pmod\ell
$$
is completely multiplicative into $\mathbb F_\ell^\times$ and is injective on that interval. Choose $F$ to reproduce the given coloring there. The claimed bound would give a monochromatic triple for the arbitrary coloring. Conversely, a positive answer to #279 gives a finite bound for all $r$-colorings by compactness of $[r]^{\mathbb N}$. The theorem above has a bound for each *fixed input group*; it supplies no such group-independent bound.

# Two other ProofAtlas entries examined

**#419, minimal transversals.** Kobayashi, Kurita and Wasa reduce 3-SAT to hypergraph duality. Their conditional lower bound assumes ETH, which [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf) refutes with a deterministic subexponential algorithm for fixed-width SAT. The reduction supplies no output-polynomial enumeration algorithm. Separately, $P=NP$ would give a polynomial-delay enumerator: at each node of the binary membership tree on the vertices, decide whether that prefix extends to a minimal hitting set. A guessed extension is checked in polynomial time by testing every edge and, for each chosen vertex, a private edge containing no other chosen vertex. A depth-first traversal discards empty subtrees. Between leaves it visits only $O(n)$ nodes, including failed children. Thus an unconditional impossibility proof for the unrestricted problem would give $P\ne NP$. The conditional lower bound belongs to the cited authors. [October 2026 preprint](https://arxiv.org/abs/2610.11473)

**#421, Kazhdan–Lusztig polynomials.** I tested a direct rule that selects subexpressions of a reduced word just by endpoint and defect. In type $A_3$, take the reduced word $s_1s_2s_3s_2s_1$ for $4231$. Exactly two masks ending at the identity have defect $3$, namely $01010$ and $10001$. But the normalized Kazhdan–Lusztig coefficient at the identity is $v^5+v^3$, so exactly one of those masks must be retained by any formula using their defects. An endpoint-and-defect test alone cannot distinguish them. This does not exclude criteria using the internal pattern of the masks. The verification script for this example uses the standard Hecke basis recurrence. [Brenti, Problem 1.10](https://www.samuelfhopkins.com/OPAC/files/proceedings/brenti.pdf) · [Libedinsky and Williamson](https://arxiv.org/abs/2004.00045)

# Pythagorean sources

- Nikos Frantzikinakis, *Partition regularity of homogeneous quadratics: current trends and challenges*. [Survey](https://arxiv.org/abs/2411.17523)
- Nikos Frantzikinakis, Oleksiy Klurman and Joel Moreira, *Partition regularity of Pythagorean pairs*, Theorem 1.5. [Primary source](https://arxiv.org/abs/2309.10636)
- Guilherme Azevedo and Joel Moreira, *Pythagorean triples in level sets of completely multiplicative functions*, Conjecture 1.1 and Theorem 1.2. [Primary source](https://arxiv.org/abs/2607.04903)
