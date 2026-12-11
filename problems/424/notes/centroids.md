---
title: "Gaussian plurality at small correlation under a centroid condition"
subtitle: "Research note on ProofAtlas 424"
date: "December 11, 2026"
geometry: margin=1in
fontsize: 11pt
---

# Result

Let $X,Y$ be standard Gaussian vectors in the same Euclidean space, with $Y=\rho X+\sqrt{1-\rho^2}Z$ for an independent standard Gaussian $Z$. The stability of a measurable labeling $f$ is $S_\rho(f)=\Pr[f(X)=f(Y)]$. Write $S_{q,\rho}$ for the agreement probability of the labels of the largest coordinates of two such vectors in $\mathbb R^q$. This is the Gaussian simplex benchmark, also the limiting stability of discrete plurality by the multivariate central limit theorem.

**Theorem.** For every fixed $q\ge 2$ there exists $\rho_q>0$ with the following property, independent of ambient dimension. Suppose each of the $q$ labels has Gaussian probability $1/q$. Write $z_j=\mathbb E[X\mathbf1_{f(X)=j}]$. Suppose the $z_j$ have a common norm and all distinct pairs have a common inner product, allowing the all-zero case. Then for $0<\rho<\rho_q$,
$$S_\rho(f)\le S_{q,\rho}.$$
Equality requires a regular simplex partition up to a Gaussian null set (in its span, extended along orthogonal directions).

In particular the hypothesis holds whenever a group of orthogonal transformations preserves the partition up to permutation of labels and acts doubly transitively on them. This includes rules on several blocks of independent candidate scores that are equivariant under simultaneous permutation of the candidates. Balance alone does not impose the centroid hypothesis. The note proves a restricted Gaussian theorem; ProofAtlas asks about all low-influence balanced discrete rules at all positive correlations. For the classical Gaussian/discrete connection and the three-label small-correlation result see [Isaksson and Mossel](https://doi.org/10.1007/s11856-011-0181-7) and [Heilman](https://arxiv.org/abs/2306.03312). No priority claim is made for this restriction.

# Aligning the comparison partition

Identify labels with standard unit vectors when taking function norms. Let $P_k$ be orthogonal projection onto Gaussian Hermite degree $k$, acting componentwise. The Gaussian noise operator $T_\rho$ has eigenvalue $\rho^k$ on that degree. In particular, for $W=\sum_j\|z_j\|^2$,
$$ S_\rho(f)=1/q+\rho W+\sum_{k\ge2}\rho^k\|P_k f\|_2^2.$$
The tail is between zero and $\rho^2$ for $0<\rho<1$.

Set $\mu=\mathbb E\max_{j\le q}G_j$ for independent standard normals $G_j$. When $W>0$, put $a=\sqrt{W/(q-1)}$ and $t_j=z_j/a$. Since $\sum z_j=0$, the Gram matrix of the $t_j$ is $I-\mathbf1\mathbf1^t/q$. Thus $s_j=\langle X,t_j\rangle$ have the law of $G_j-\bar G$. Let $g(X)=\arg\max_j s_j$ (ties are null). Its centroids are $a_* t_j$ with $a_*=\mu/(q-1)$: permutation symmetry forces this form in the score span, the orthogonal complement has mean zero, and summing the winning scores gives $\mu$. Write $W_*=(q-1)a_*^2$. For the gap of the label actually chosen set
$$ L=s_{g(X)}-s_{f(X)}\ge0,\qquad D=\mathbb E L=\mu-(q-1)a. $$
Consequently $W\le W_*$ and for $h=f-g$ we have the exact identity $\|P_1 h\|_2^2=D^2/(q-1)$.

If $D\to0$ in a sequence of such problems at fixed $q$, then $\Pr(h\ne0)\to0$. Indeed on disagreement $L$ bounds the gap between the largest and second largest score from below. The probability of that latter gap being at most $t$ is at most $\binom q2 t/\sqrt\pi$, by a union bound on normal differences. Set $w=\mathbb E\min(L,1)$. Cauchy–Schwarz gives
$$ D^2\le w\,\mathbb E[(L+L^2)\mathbf1_{h\ne0}]. $$
The expectation on the right tends to zero as disagreement tends to zero, uniformly in dimension, since the score range is bounded in law by $2\max_j|G_j|$. Thus $D^2=o(w)$ along such sequences with $w>0$.

# A bound near a decision hyperplane

**Lemma.** Fix $0<s<1$. For any measurable set $A$ and any unit vector $v$, in every Gaussian dimension,
$$ \langle\mathbf1_A,T_s\mathbf1_A\rangle\le C_s\,\mathbb E[\min(|\langle v,X\rangle|,1)\mathbf1_A(X)]. $$

**Proof.** Split off the scalar coordinates $t,t'$ in direction $v$ from the correlated pair. Their joint density relative to two independent standard normals is bounded by
$$ (1-s^2)^{-1/2}\exp\{\beta(t^2+t'^2)/2\},\qquad \beta=s/(1+s)<1/2. $$
This follows by completing the square; the omitted exponential factor is at most one. For each orthogonal coordinate vector $u$ let $A_u$ be the section and put $m(u)=\int_{A_u}e^{\beta t^2/2}\,d\gamma_1(t)$. The sectionwise bound followed by Cauchy–Schwarz for the correlated pair $u,u'$ bounds the left side by $(1-s^2)^{-1/2}\mathbb E m(u)^2$.

For any section $B$ of Gaussian mass $b$ inside $[-1,1]$, the bounded normal density gives $\int_B |t|\,d\gamma_1\ge c b^2$: the interval $[-c' b,c' b]$ contains at most $b/2$ mass for a fixed sufficiently small $c'>0$. On that inner range the exponential weight is bounded. On $|t|>1$, Cauchy–Schwarz bounds the squared weighted integral on a set by its Gaussian mass times $\int e^{\beta t^2}d\gamma_1<\infty$. Adding the two estimates proves the lemma.

Apply this with $s=1/2$ to each event $A_{ij}=\{g=i,f=j\}$ with $i\ne j$ and normal $(t_i-t_j)/\sqrt2$. On this event the absolute normal coordinate is $L/\sqrt2$. Since $h=\sum_{i\ne j}(e_j-e_i)\mathbf1_{A_{ij}}$, Cauchy–Schwarz in the positive semidefinite form of $T_s$ yields $\langle h,T_s h\rangle\le C_q w$. By Hermite expansion, for $0<\rho\le s$ we obtain
$$ \sum_{k\ge2}\rho^k\|P_kh\|_2^2 \le (\rho/s)^2\langle h,T_s h\rangle\le C'_q\rho^2 w. $$

# Loss from changing the winning label

Conditional on $X$, the noisy winning label of $g$ has the law of the maximum of independent unit normals with means $m_j=\rho s_j/\sqrt{1-\rho^2}$. Fix $i=g(X)$ and $j\ne i$, translate the means to $m_i=0$, and write $m_j=-\Delta$. Then $m_k\le0$ and $\Delta\ge0$. Write $p_i,p_j$ for their winning probabilities. With standard normal density $\phi$ and distribution $\Phi$,
$$ p_i-p_j=\int\prod_{k\ne i,j}\Phi(t-m_k)
 [\phi(t)\Phi(t+\Delta)-\phi(t+\Delta)\Phi(t)]\,dt. $$
The bracket is nonnegative since $\phi/\Phi$ decreases (equivalently, $\Phi$ is log-concave). On $1\le t\le2$ the second density is at most $e^{-\Delta}\phi(t)$ and the product is at least $\Phi(1)^{q-2}$. Hence $p_i-p_j\ge c_q\min(\Delta,1)$. For the label $j=f(X)$, $\Delta=\rho L/\sqrt{1-\rho^2}$. Integrating, and including the zero contribution from agreement, gives
$$ \langle h,T_\rho g\rangle\le -c_q\rho w. $$

# Proof of the theorem

If the assertion including its equality case failed arbitrarily close to zero, choose non-simplex partitions with $\rho\downarrow0$ and $S_\rho(f)\ge S_{q,\rho}$. The degree expansion gives $W\ge W_*-\rho$, so $W>0$ eventually and $D\to0$. Use the aligned $g$ above. If $w=0$ the partition already agrees with $g$ almost surely. Otherwise balance gives $P_0h=0$, and expansion around $g$ yields
$$ S_\rho(f)-S_\rho(g)
 =2\langle h,T_\rho g\rangle+\langle h,T_\rho h\rangle
 \le -2c_q\rho w+\rho D^2/(q-1)+C'_q\rho^2 w. $$
Since $D^2=o(w)$, this is strictly negative eventually, a contradiction. The constants and the uniform integrability step depend only on $q$, giving the dimension-independent assertion.

For general balanced partitions the centroid Gram matrix need not be a scalar multiple of the centered identity. Then the classifier maximizing the centroid scores need not be a simplex partition, and its centroid error need not obey the identity for $P_1h$. The argument supplies no replacement for these steps.

# Transfer to neutral voting rules

The proof also applies to a simplex-valued Gaussian function $f$, with $z_j=\mathbb E[X f_j(X)]$ and $S_\rho(f)=\mathbb E\langle f(X),f(Y)\rangle$. In the gap calculation sample a label $J$ with conditional law $f(X)$ and use $L=s_g-s_J$. Then $D$, $w$, and the probability of disagreement use this additional sampling. The identity for $P_1h$ continues to use $h=f-g$ itself. Replace $\mathbf1_{A_{ij}}$ by $u_{ij}=\mathbf1_{g=i} f_j$ for $i\ne j$. The hyperplane lemma holds with any measurable weight between zero and one: its inner-interval argument uses only bounded density and total mass, and the tail Cauchy–Schwarz uses $u_{ij}^2\le u_{ij}$. The pairwise gap estimate is linear in these weights. Finally $\|f\|_2^2\le1$, which is all that the initial Hermite tail bound uses. This proves the fractional version.

**Discrete corollary.** For fixed $q$ and $0<\rho<\rho_q$, the inequality in ProofAtlas 424 holds for all low-influence rules that commute with simultaneous relabeling of candidates by a doubly transitive permutation group. Here the influence threshold is allowed to depend on $q,\rho,\varepsilon$, as in the original question.

To justify preservation of symmetry, use the explicit Gaussian replacement in the proof of Isaksson–Mossel, Theorem 7.1, through their equation (33). Express the discrete rule by its unique multilinear expansion in blocks of the $q-1$ centered orthonormal single-vote coordinates. Relabeling acts orthogonally on those coordinates. Uniqueness of coefficients makes the multilinear polynomial equivariant under the induced action on all blocks, including for real inputs: the constant and linear coordinate functions on the discrete alphabet form a basis, and their tensor products determine all coefficients. Degree smoothing preserves this identity. Gaussian block substitution followed by closest-point projection onto the probability simplex also preserves it, as Euclidean projection commutes with permutations. The resulting fractional Gaussian rule is balanced by transitivity and has the required centroid Gram matrix by double transitivity. The low-influence approximation through equation (33) controls its stability error to within the prescribed tolerance. The later adjustment of the means in their proof is unnecessary here. Full influence bounds control the low-degree influences used for the approximation. Applying the fractional Gaussian theorem finishes the corollary. [Isaksson and Mossel, Section 7](https://arxiv.org/abs/0903.3362)
