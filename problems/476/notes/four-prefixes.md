---
title: "Four advance arrangements for a repeated-basis instance of Rota's conjecture"
subtitle: "Matroid theory · research note on ProofAtlas 476"
date: "December 11, 2026"
geometry: margin=1in
fontsize: 11pt
---

# Statement and scope

Rota's basis conjecture asks whether $n$ disjoint bases of a rank-$n$ matroid can be arranged in $n$ rows so that every column is a basis. Distinct labelled copies of the same element may be modeled by parallel elements. All arguments below are over a finite ground set, as suffices for a given instance; the same proofs work for finite-rank matroids with larger ground sets.

**Theorem.** Suppose the first $n-2$ rows are copies of a basis $E$ and the next row is a basis $X$, where $n\ge 2$. Before seeing the last basis $Y$, one can prepare at most **four** arrangements of these first $n-1$ rows. For every $Y$, at least one arrangement can be completed by permuting $Y$. For even $n$ a single arrangement suffices. Four is the best bound uniform over all ranks and all matroids. The lower bound holds in a finite projective plane.

Schubr already proves ordinary completion for these inputs and gives the block reduction used here. His linear argument also identifies six distinct kernel lines in an exceptional rank-three case, and gives a single advance arrangement over fields in ranks at least four. Bollen and Draisma use the omitted-coordinate graph and a Fourier matrix in their obstruction to fully online placement. Here $E$ and $X$ are known jointly before any placement; only $Y$ is unknown. The four-arrangement statement combines ideas from those sources with a field-free test and a matching lower bound. Priority for this formulation has not been established. [Schubr, Sections 2–5](https://doi.org/10.5281/zenodo.24767320) · [Bollen and Draisma, Section 4](https://arxiv.org/abs/1312.5953)

# When one missing coordinate suffices

For a nonloop $v$, let $D(v)\subseteq E$ be its fundamental support, the unique smallest subset of $E$ spanning $v$. In particular, $D(v)=\{v\}$ if $v\in E$. Write $\operatorname{cl}$ and $r$ for matroid closure and rank.

**Lemma.** If $D(x)\ne E$ for some $x\in X$, one arrangement accepts every last basis.

**Proof.** Match each member $x_i$ of $X$ to a distinct $e_i\in D(x_i)$. Hall's condition holds because the union of the supports of any subset of the independent set $X$ spans that subset. Choose an $n$-cycle $\pi$ with $e_{\pi(i)}\notin D(x_i)$ for at least one $i$, by prescribing the successor of that $i$. In column $i$ place $x_i$ and copies of the $n-2$ coordinates other than $e_i,e_{\pi(i)}$. The prescribed coordinate placements are realizable by row permutations: the bipartite incidence graph of coordinates and columns is $(n-2)$-regular and decomposes into perfect matchings.

The resulting independent column spans a hyperplane $H_i$. It excludes $e_{\pi(i)}$, since deleting $e_i$ from $E$ and adding $x_i$ gives a basis. For the chosen exceptional index $i_0$, $H_{i_0}=\operatorname{cl}(E\setminus\{e_{\pi(i_0)}\})$, since all its generators lie in that hyperplane. In particular it contains $e_{i_0}$.

Order the columns starting with $i_0$ and following $\pi$. Each hyperplane excludes its successor coordinate, which belongs to every earlier hyperplane. For the last column this uses $e_{i_0}\in H_{i_0}$. Thus any subsequence of $k$ hyperplanes cuts rank at least $k$ from the ground flat: at every step a point present until then is excluded, and a strict containment of flats decreases rank. At most $n-k$ members of any last basis $Y$ can lie in their intersection. At least $k$ candidates in $Y$ can therefore be added to at least one of those $k$ columns. Hall's theorem matches all columns to $Y$.

# The rank-three choice

In rank three the first two rows $E,X$ play symmetric roles. If either has an element in the span of two members of the other, the lemma (possibly interchanging row roles) supplies a universal choice. Otherwise their six points in the simplification are distinct, with no three on a line.

Write $E=(e_1,e_2,e_3)$. Each bijection $\sigma$ from the coordinate row to the $X$ row gives three distinct lines $L_i=\operatorname{cl}(e_i,x_{\sigma(i)})$. For a last basis $Y$ a single line excludes at least one candidate, and the intersection of two distinct lines contains at most one member of $Y$. Thus Hall's only possible obstruction is a member of $Y$ common to all three lines. If the three have a common nonloop, its parallel class is uniquely determined. Call this the exceptional point of the arrangement. An arrangement without one accepts every $Y$.

Distinct arrangements have distinct exceptional points when these exist. If they shared one, choose an index where their assignments differ. The two distinct lines through $e_i$ would force the common point to equal $e_i$ in the simplification. But $e_i$ belongs to none of the lines joining a different $e_j$ to an $X$ point, since no three of the six are collinear. This is a contradiction. A rank-three basis can contain at most three exceptional points. Hence any four of the six arrangements suffice in this case.

# Passing from rank three to arbitrary rank

Partition $E$ into pairs, with a single triple when $n$ is odd. By the Greene–Magnanti partition exchange theorem, partition $X$ into $X_K$ indexed by the blocks $K$ so that $X_K$ is a basis of $M/(E\setminus K)$ for each $K$. Each such minor also has basis $K$. Fix this partition of $X$ before seeing $Y$. When $Y$ is supplied, apply the same theorem to obtain $Y_K$ in the respective minors. These assertions concern separate contractions; no direct-sum assumption on $M$ is made. [Partition exchange and its proof in Schubr, Lemma 10](https://doi.org/10.5281/zenodo.24767320)

Reserve $|K|$ columns for block $K$ and put all coordinates in $E\setminus K$ in each of these columns. In a pair block fix either ordering of the two $X_K$ points. Any basis $Y_K$ can be matched to them in rank two: each point excludes at most one member of $Y_K$ by parallelism, and no member is parallel to both $X_K$ points. A triple block has one additional coordinate slot in each of its three columns. Apply the rank-three construction to $K,X_K$, preparing at most four possibilities. There is only one triple, so the number of global possibilities is at most four.

For each proposed arrangement, a coordinate of $K$ occurs $n-|K|$ times outside its block and $|K|-2$ times inside. Every column requests $n-2$ distinct coordinates. The corresponding regular bipartite graph again decomposes into perfect matchings, realizing all the original coordinate rows. These matchings are fixed before $Y$ arrives. After its local placement, each completed column is a basis in the block contraction with the contracted coordinates added back, hence a basis of $M$.

# Why three arrangements can fail

Work in rank three over $\mathbb F_7$. Let $E$ be the coordinate basis and $X$ have columns $v_t=(1,\omega^t,\omega^{2t})$ for $t=0,1,2$, with $\omega=2$ of order three. Take as ground matroid the finite projective plane, adjoining labelled copies when necessary. The Vandermonde determinant gives a basis, and its entries and all its $2$-by-$2$ minors are nonzero, so the six input points have no collinear triple.

Up to a common column permutation, each prefix is a permutation $(a,b,c)$ of $(0,1,2)$ assigning $v_a,v_b,v_c$ to $e_1,e_2,e_3$. The three joining lines have common point
$$ z_{abc}=(1,\omega^c,\omega^{2b}). $$
Indeed, the first line requires the ratio of the third coordinate to the second to equal $\omega^a$, which follows from $a+c=2b\pmod 3$. The other two line equations follow directly from the coordinates. These six points are distinct.

Every triple of distinct exceptional points is independent. Three permutations of the same parity are obtained from one by adding $t=0,1,2$ to all three labels modulo three. Their three points form a diagonal rescaling of the Fourier basis. In a mixed-parity triple, an opposite-parity pair of permutations agrees in exactly one slot $i$. Their two points determine the line through $e_i$ and the common assigned $X$ point. The third permutation uses a different $X$ point in that slot, since only two permutations have the prescribed assignment. Its exceptional point cannot lie on the first line: the two lines meet at $e_i$, which is not an exceptional point. This proves independence.

Given any three distinct prefixes, choose their three exceptional points as $Y$. Each prefix then fails Hall's condition. Fewer distinct prefixes also fail, by extending their independent exceptional points to a basis. This proves optimality. The accompanying integer-arithmetic script separately checks all 26,068 unordered projective bases over $\mathbb F_7$, testing actual matchings for every one of the six prefixes. The proof above does not rely on this enumeration.

# The remaining problem

The block assembly consumes copies of the same coordinates to fill every column outside its designated block. With arbitrary input rows those coordinate elements may be absent, and regular bipartite matching cannot manufacture them. The argument therefore gives no bound for the number of advance arrangements in the unrestricted case and does not settle ProofAtlas 476. [ProofAtlas list](https://www.proofatlas.ai/open-problems/) · [Montgomery and Sauermann on asymptotic packing and covering](https://arxiv.org/abs/2508.05601)
