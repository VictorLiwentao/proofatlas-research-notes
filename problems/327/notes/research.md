---
title: "A slice criterion for Part I of Martin's conjecture"
subtitle: "Research notes on ProofAtlas 327 and 450"
date: "December 11, 2026"
geometry: margin=1in
fontsize: 11pt
---

# Question and assumptions

Part I of Martin's conjecture asks whether every Turing-invariant function on the reals is constant in degree on a cone or lies above the identity on a cone. Part II asks for a prewellordering of the above-identity functions in which the Turing jump gives the successor operation. We use the precise formulation in Lutz and Siskind [1]. ProofAtlas groups these questions under entry 327. The arguments below treat a subclass of Part I. They make no claim of priority.

Work in $\mathsf{ZF}+\mathsf{AD}+\mathsf{DC}_{\mathbb R}$. Write $x\equiv_T y$ for mutual Turing computability, $x\oplus y$ for the interleaved join and $\lambda$ for fair-coin measure on Cantor space. A cone consists of all reals computing a fixed real. A set is cofinal if it meets every cone. Fix a function $f:2^\omega\to2^\omega$ preserving $\equiv_T$, and put $F_b(z)=f(b\oplus z)$. The function need not be Borel. Countability of a fiber below refers to a fiber over an actual real. Since each Turing degree is countable, countable fibers over reals also imply countable fibers over degrees.

Two external inputs matter. Steifer's December 8 preprint [2, Lemma 3.1] asserts that every countable-to-one Borel homomorphism $h$ from Turing equivalence to itself satisfies
$$\lambda\{z:b\le_T h(b\oplus z)\}>7/8$$
for every $b$. We use this lemma as an input. Its stated proof uses Borel constructions and countable choices of reals, available here. Lutz and Siskind [1, Theorem 3.7] prove that if the inverse image under $f$ of each cone contains a cone, then $x\le_T f(x)$ on a cone. Martin's cone theorem under determinacy says that each invariant set contains a cone or its complement does. In particular, an invariant cofinal set contains a cone.

# A local-to-global criterion

Write $C(b)$ if some Borel set $K$ of positive $\lambda$-measure has $F_b|K$ countable-to-one.

**Lemma.** If $C(b)$ holds, then $b\le_T F_b(z)$ for almost every $z$.

**Proof.** By determinacy every set of reals is Lebesgue measurable. Each output bit of $F_b$ has a Borel approximation modulo a null set. Taking the union of Borel null covers for the countably many exceptional sets gives a Borel version of $F_b$ agreeing with it off a single Borel null set. Remove this set from $K$.

The interleaving map $z\mapsto b\oplus z$ is a homeomorphism onto a closed set. Its image $P$ of $K$ is Borel, and $f|P$ is Borel and countable-to-one. Its Turing saturation $S$ is Borel. Indeed, for a point $x$ to be in $S$, one of the countably many oracle programs with oracle $x$ must compute a total real in $P$ which in turn computes $x$. Each individual test is Borel. Taking the output of the first successful program defines a Borel map $r:S\to P$ with $r(x)\equiv_T x$.

Put $h(x)=f(r(x))$ on $S$ and $h(x)=x$ elsewhere. This is a Borel homomorphism because $S$ is saturated and $f$ preserves degrees. For each $y$, points of $S$ mapping to $y$ belong to the union of the degrees of the countably many points of $P$ mapping to $y$. Off $S$ there is at most one more preimage. Hence $h$ satisfies Steifer's hypotheses. The event $b\le_T h(b\oplus z)$ is invariant under finite bit changes of $z$. Its positive measure therefore equals one by the zero-one law.

The finite-bit-change saturation of $K$ also has measure one by the same law. For every $z$ in this saturation, $b\oplus z\in S$, and $f(b\oplus z)\equiv_T h(b\oplus z)$. Intersecting the two sets of measure one proves the lemma.

**Theorem.** The following are equivalent.

1. $x\le_T f(x)$ on a cone.
2. $C(b)$ holds for cofinally many $b$.
3. For every $b$ on a cone, $F_b$ is countable-to-one on its whole domain.

**Proof.** If (1) holds with base $d$ and $b\ge_T d$, then each $z$ is computable from $F_b(z)$. This gives (3), which implies (2). Suppose (2) holds. Given reals $a,c$, take $b\ge_T a\oplus c$ with $C(b)$. By the lemma some $x=b\oplus z$ computes $c$ and satisfies $f(x)\ge_T b\ge_T a$. Thus the inverse image of the cone above $a$ is invariant and cofinal. Apply Martin's cone theorem, then [1, Theorem 3.7], to get (1).

# A consequence for repeated equality relations

Let $R_b$ denote the literal equality relation on slice outputs, so $z\,R_b\,w$ means $F_b(z)=F_b(w)$. This relation can depend on the choice of representatives for the output degrees.

**Proposition.** If one relation $R$ occurs as $R_b$ for cofinally many $b$, then $f$ satisfies Part I. The same conclusion holds if a countable family of relations accounts for the slices on a cofinal set. No definability assumption on the relations is needed.

**Proof.** If all $R$-classes are countable, the theorem applies with $K=2^\omega$ on the recurrent slices. If $R$ has at most countably many classes, fix one recurrent slice. Its outputs represent at most countably many degrees. Every input $x\ge_T b$ is equivalent to $b\oplus x$, so those output degrees cover the outputs on the cone above $b$ up to equivalence. If no single invariant degree fiber contained a cone, each would miss a cone by determinacy. Taking the join of the countably many cone bases together with $b$ contradicts the covering. Thus $f$ is constant in degree on a cone.

It remains to exclude an uncountable class together with uncountably many classes. Determinacy gives a perfect set $P$ in the uncountable class. Fix any $b_0$ with $R_{b_0}=R$. The range of $F_{b_0}$ is uncountable, so the unfolded perfect-set game gives a perfect set $Q$ on which $F_{b_0}$ is injective [1, Theorem 4.12 and the stated extension under determinacy]. Consequently $Q$ meets each $R$-class at most once. Both $P$ and $Q$ are homeomorphic to Cantor space. A real $d$ coding their perfect trees computes the usual splitting homeomorphism $h:P\to Q$ and its inverse relative to their inputs. Choose $b\ge_T d$ with $R_b=R$. For every $p\in P$,
$$ b\oplus p\equiv_T b\oplus h(p),\qquad F_b(p)\equiv_T F_b(h(p)).$$
As $p$ varies, all left-hand outputs $F_b(p)$ are one real, whereas the right-hand outputs $F_b(h(p))$ are pairwise distinct. A single Turing degree cannot contain these uncountably many reals.

For the countable-family assertion, if none of the relations recurred cofinally, there would be a cone missing each one's set of bases. The join of the countably many bases would yield a cone missing all of them, contrary to the hypothesis.

# What a counterexample would have to do

Suppose $f$ satisfies neither alternative of Part I. Then above some base, on every slice, every positive-measure Borel restriction has an uncountable fiber. Nevertheless, on *each* slice the range must be uncountable by the countable-cover argument in the proposition. Each sufficiently high slice therefore has a perfect subset on which it is constant and another on which it is injective. The proof shows exactly where a diagonal argument fails. A homeomorphism between these sets can have a code that the current base does not compute. Moving to a larger base then changes the equality relation; the argument supplies no reason for either perfect set to retain its defining property. No unqualified contradiction or example of such an $f$ follows.

**Why one slice cannot suffice to diagnose a counterexample.** Fix any real $d$ and take $a$ to be its Turing jump. Define $f(x)=x$ if $x$ computes $a$, and $f(x)=0^\omega$ otherwise. This is a Borel degree-preserving function in the sense that it respects $\equiv_T$. It equals the identity on the cone above $a$. Nevertheless, for every $b\le_T d$, the function $F_b$ is constant almost everywhere, and hence has no positive-measure countable-to-one restriction. In particular this failure can occur simultaneously for any prescribed countable list of test bases, by taking their join as $d$.

Here is the measure argument. If a positive-measure set of $z$ satisfied $a\le_T b\oplus z$, some fixed oracle program would compute $a$ on a positive-measure set. By the density theorem choose a cylinder on which the success probability exceeds one half. With the cylinder and program hard-coded, oracle $b$ could compute each bit of $a$ by enumerating finite computations until one of the two answers appeared on more than half the cylinder. The correct bit must pass that test, and the other bit cannot. This would give $a\le_T b\le_T d$, contrary to the jump theorem. Thus $F_b(z)$ is zero almost everywhere as claimed.

There is also a consequence for entry 450. Under the determinacy assumptions above and Steifer's lemma, even an arbitrary reduction of two disjoint copies of Turing equivalence to one is impossible. Each component of a proposed reduction is a homomorphism with countable fibers because inputs with equal outputs must be Turing equivalent. The theorem puts each component above the identity on a cone. Its range saturation is therefore invariant and cofinal, hence contains a cone. The two cones intersect, while the reduction requires the two saturations to be disjoint. Entry 450 itself asks about *Borel* reductions; Steifer's preprint already claims the negative answer under weaker axioms.

# Sources

1. Patrick Lutz and Benjamin Siskind. *Part 1 of Martin's Conjecture for order-preserving and measure-preserving functions.* Particularly Theorems 3.7 and 4.12. [arXiv:2305.19646](https://arxiv.org/abs/2305.19646).
2. Tomasz Steifer. *On the nonuniversality of Turing equivalence.* Version 1, December 8, 2026. Particularly Lemma 3.1 and the Main Theorem. [arXiv:2612.13960v1](https://arxiv.org/abs/2612.13960v1).
3. ProofAtlas. *Top 500 open problems*, December 5, 2026 edition, entries 327 and 450. [Problem list](https://www.proofatlas.ai/open-problems/).
