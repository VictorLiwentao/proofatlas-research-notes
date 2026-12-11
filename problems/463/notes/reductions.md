---
title: "Prime quotients in the pure-state Stone–Weierstrass problem"
subtitle: "Research notes on ProofAtlas 463"
date: "December 11, 2026"
geometry: margin=1in
fontsize: 11pt
---

# The question

Let $B$ be a norm-closed self-adjoint subalgebra of a complex $C^*$-algebra $A$. Suppose restrictions to $B$ distinguish all the pure states of $A$ from each other and from zero. Must $B=A$? No separability assumption is part of the question. Hida states it as Problem 2.1 and reviews the affirmative result for GCR algebras. These notes give a structural reduction and test a proposed source of counterexamples. They do not settle the general question or establish priority for the reductions. [Hida (2024)](https://www.refaad.com/Files/GLM/GLM-14-1-1.pdf) · [Peterson, problem O.12 and references](https://math.vanderbilt.edu/peters10/problems.html)

**Reduction.** Suppose $a\in A$ has positive distance $d$ from $B$. There is a proper closed two-sided ideal $I$ such that:

1. $A/I$ is prime, and the image of $a$ is still at distance exactly $d$ from the image of $B$.
2. The images satisfy the same pure-state separation hypothesis.
3. $A/I$ has no nonzero GCR ideal. If $A$ is separable, $A/I$ is primitive and the image of any faithful irreducible representation of $A/I$ contains no nonzero compact operator.

Here prime means that any two nonzero closed two-sided ideals intersect nontrivially. Primitive means there is a faithful irreducible representation. The ideal $I$ can be zero.

# Restrictions, quotients and support projections

We give the details because replacing agreement on pure states by agreement on arbitrary states would already assume the desired conclusion.

If $A$ is unital, $B$ contains its unit. Otherwise the character of $B+\mathbb C1$ annihilating $B$ has a pure-state extension to $A$, contrary to separation from zero. If $A$ is nonunital, use its unitization and $B+\mathbb C1$. The original separation from zero gives separation from the added character. For the distance assertion in this last case, one can preserve the original norm distance by working without a unit, as explained below. Alternatively, a proper inclusion stays proper under unitization, which suffices to obtain a unital counterexample.

In an irreducible representation $\pi$ of $A$, the restriction to $B$ is nondegenerate. A unit vector orthogonal to $\overline{\pi(B)H}$ would give a pure state vanishing on $B$. Moreover $\pi|B$ is irreducible. If it had a proper reducing subspace, take orthogonal unit vectors $u,v$ on opposite sides. The vector states of $(u+v)/\sqrt2$ and $(u-v)/\sqrt2$ agree on $B$ but differ on $A$, since $\pi(A)$ is weak-operator dense in $\mathcal B(H)$. Thus every pure state of $A$ restricts to a pure state of $B$. Each pure state of $B$ has a pure extension, unique by separation. A pure extension can be obtained by taking an extreme point of the face of state extensions in the unitized state space.

Let $J$ be a closed ideal of $A$ and $K=B\cap J$. The image of $B$ in $A/J$ is canonically $B/K$. Pure states of $A/J$ lift to pure states of $A$, so the quotient pair inherits separation, including from zero.

**Support identity.** Write $z_J$ for the central unit of $J^{**}$ in $A^{**}$. The inclusion $B^{**}\hookrightarrow A^{**}$ sends $z_K$ to $z_J$.

To see this, consider a pure state $\varphi$ of $A$ vanishing on $K$. Its pure restriction to $B$ factors through $B/K$ and has a pure extension to $A/J$. The pullback agrees with $\varphi$ on $B$, hence is $\varphi$. It follows that $\varphi$ vanishes on $J$. The same conclusion holds for all positive functionals annihilating $K$. In the unitized state space, those annihilating $K$ form a weak-star compact face. Its extreme points are pure, and the added character, if present, vanishes on $J$. Apply Krein–Milman. Now the weak-star limit $p$ of a positive contractive approximate identity of $K$ in $A^{**}$ is the image of $z_K$ and satisfies $p\le z_J$. If $z_J-p$ were nonzero, a normal state of $A^{**}$ supported on this difference would vanish on $K$ and have norm one on $J$. This proves the identity.

The same approximate identity $(e_i)$ converges strongly to the identity in every nondegenerate representation of $J$. The inclusion $K\subset J$ inherits separation. Extend two pure states of $J$ by their canonical pure extensions to $A$. If their values agree on $K$, their extensions agree on $B$ by testing $e_i b e_i\in K$ and passing to the limit in their vector states. No pure state of $J$ vanishes on $K$, since its values on $e_i$ converge to one.

# Distance and the prime quotient

For an ideal $J$ put $d_J=\mathrm{dist}(a,B+J)$, equivalently the quotient distance. If $J,L$ are disjoint ideals, then
$$ d_0=\max(d_J,d_L). $$

For the nontrivial inequality choose a norm-one Hahn–Banach functional $\ell$ annihilating $B$ with $\ell(a)=d_0>0$. Split its normal extension to $A^{**}$ using the central projection $z_J$ and its complement. The resulting functionals have norms summing to one. Each still annihilates $B$, because $z_J$ lies in the image of $B^{**}$ and $\ell$ vanishes on that image. The part on $z_J$ kills $L$ since $JL=0$, and the other part kills $J$. Applying the two quotient norm bounds to $a$ gives the assertion. This argument works directly for nonunital inclusions.

Ideals $I$ satisfying $d_I=d_0$ are closed under increasing chain suprema: take the norm closure of the union and approximate in norm. Choose a maximal such $I$ by Zorn's lemma. It is proper. In $A/I$, passage to any further nonzero ideal quotient strictly decreases the distance. The disjoint-ideal identity there now shows that no two nonzero ideals can have zero intersection. This proves primeness without separability. This construction can be applied directly to the original algebra and preserves the original $d$ even in the nonunital case.

Write $D=A/I$ and $C$ for the image of $B$. If $J\subset D$ were a nonzero GCR ideal, $C\cap J$ would separate the pure states and zero of $J$ by the support argument. The GCR Stone–Weierstrass theorem would give $J=C\cap J\subset C$. Quotienting by $J$ would leave the distance unchanged, contradicting maximality. Finally, a separable prime $C^*$-algebra is primitive. If the image of a faithful irreducible representation contained a nonzero compact, it would contain all the compact operators, giving a nonzero GCR ideal. This proves the reduction.

# A concrete construction tested

A $C^*$-algebra $A$ with a single irreducible representation class offers a direct way to search for a counterexample. Fix its faithful irreducible representation $\pi$. For a unital $B\subset A$, separation of pure states is equivalent to irreducibility of $\pi|B$. Indeed, all pure states of $A$ are vector states in $\pi$, and an irreducible restriction is weak-operator dense and separates different vector states. The converse is the reducing-subspace argument above. What one needs is a *proper* subalgebra which still acts irreducibly in this representation.

Tanaka's 2026 preprint describes a candidate ambient algebra with one irreducible class, containing a canonical CAR subalgebra. Its faithful separable tracial representation and its nonseparable irreducible representation play different roles. In the paper's actual irreducible model the CAR algebra acts as the direct sum of its inequivalent irreducible representations (Section 3.2). Thus the canonical CAR inclusion itself fails separation: choose unit vectors in two different summands and take their normalized sum and difference. More generally, a separable subalgebra cannot act irreducibly on this nonseparable Hilbert space, since every nonzero vector of an irreducible representation is cyclic. These tests use the construction as described in the preprint; no conclusion about its main theorem is required for the quotient reduction. [Tanaka, Sections 3.2 and 4](https://arxiv.org/abs/2609.26930v1)

The remaining obstruction is already present for a simple non-type-I algebra. It has no nontrivial ideal along which the distance argument can split. Neither the prime quotient reduction nor the single-representation test produces a proper separating subalgebra in that case.

# Status of the first target checked

The ProofAtlas entry for the Coven–Meyerowitz condition (426) asks for unrestricted necessity of (T2) for genuine finite integer tiles. Two September 2026 preprints explicitly claim precisely that statement. We did not count it as an original result or independently certify either proof. [Li et al., Theorem 1.1](https://arxiv.org/abs/2609.14026v1) · [Prajapati, Theorem 1](https://arxiv.org/abs/2609.22280v1)
