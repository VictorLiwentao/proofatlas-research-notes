---
title: "Path ends in repeated constructions for Chvátal's toughness conjecture"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

Chvátal asked whether some absolute $t_0$ makes every $t_0$-tough graph on at least three vertices Hamiltonian [1]. A noncomplete connected graph has toughness $\tau(G)=\min |S|/c(G-S)$ over deletions leaving at least two components. The question is about **all finite simple graphs**. Bauer, Broersma and Veldman used repeated marked graphs to construct tough non-Hamiltonian graphs [2]. Here we ask whether copying and nesting such graphs can make their toughness unbounded. We derive an exact asymptotic test for one replication step and a bound for repeated steps. This work does not settle the unrestricted conjecture or establish priority for the bounds.

## Path ends and the number of added vertices

Take a connected graph $H$ and a nonempty set $P$ of marked vertices. A spanning linear forest is a collection of vertex-disjoint paths covering $H$. A one-vertex path has two coincident ends. Define $b=b(H,P)$ as the least number of ends outside $P$, counted with multiplicity, among such forests. Below $|P|\ge2$ and $H$ has at least three vertices.

Form $J(m,a)$ from $m\ge2$ disjoint copies of $H$ by making **all** copies of marked vertices a single clique, then adding $a$ universal vertices. For a Hamilton cycle, every nonmarked path end in a copy needs an incidence at a universal vertex. More precisely, retain from a Hamilton cycle just the internal edges originally present in each $H$. These form a spanning linear forest in each copy, since a full cycle cannot be confined to one copy. Every missing incidence at a nonmarked vertex goes to a universal vertex. Thus Hamiltonicity requires $2a\ge mb$.

Conversely $a\ge\lfloor mb/2\rfloor+1$ suffices. Use optimal forests in the copies, and encode each path as an undirected edge on two labels, marked and unmarked, according to its two ends. Loops are allowed. An Euler circuit orders and orients the paths so consecutive end labels agree. Join consecutive marked ends directly and consecutive unmarked ends via one fresh universal vertex. If both degrees are odd, use an Euler trail and close its one mixed junction with a universal vertex. In this case exactly $(mb+1)/2$ universal vertices suffice. If the two labels are in separate nonempty components, the paths each have two equal labels. Concatenate their two Euler circuits, replacing one junction of each type by two mixed junctions. This costs $mb/2+1$ universal vertices. With just one active label the single circuit suffices. The copies supply at least two disjoint paths and at least six vertices, so cyclic concatenation visits distinct vertices in a simple cycle. Any unused universal vertices can be inserted consecutively on an edge. In particular the asymptotic threshold in universal vertices per copy is exactly $b/2$.

## Toughness at that threshold

For $X\subseteq V(H)$, let $d(X)$ count components of $H-X$ containing no surviving marked vertex. Suppose $b>0$. There is an unmarked vertex, so deleting everything else yields $d(X)>0$ for some $X$. Define
$$R(H,P)=\min_{d(X)>0}\frac{|X|+b/2}{d(X)}.$$
Take $a=\lceil mb/2\rceil-1$. Then every $J(m,a)$ is non-Hamiltonian and
$$\lim_{m\to\infty}\tau(J(m,a))=R(H,P).$$

Indeed any separating cut deletes all universal vertices. If it deletes $X_i$ in copy $i$, the component count is exactly $D+\epsilon$, where $D=\sum_i d(X_i)$ and $\epsilon$ equals one if any mark survives, zero otherwise. The cut size is at least $R(H,P)D-1$ by the definition of $R$ (also valid copywise when $d=0$). For cuts with $D\to\infty$ this gives the desired lower limit. For bounded $D$ the cut ratio tends to infinity since $a$ grows linearly. For the upper bound use the same minimizing $X$ in all copies, where $D=m d(X)$. This argument also works at any positive limiting density $a/m\to\lambda$ with $\lambda$ in place of $b/2$ in the ratio.

Thus a family of marked graphs with $R(H,P)\to\infty$ and $b>0$ would disprove the full conjecture. The criterion does not supply such graphs. It also shows why two proposed sources of them encounter difficulties.

## Forests and a certificate from vertex degrees

If $H$ is a tree and $b>0$, then $R(H,P)\le3/2$. The same upper bound applies to the finite non-Hamiltonian constructions above at $a<mb/2$.

Write $I=V(H)\setminus P$. For a forest, minimizing unmarked ends is equivalent to choosing edges of maximum total weight, with degree at most two, where the weight of $uv$ is $1_I(u)+1_I(v)$. A chosen edge set has no cycles automatically. The following dual formula gives $b$:
$$
 b=\max_{S\subseteq V(H)}
 \left[\sum_{v\in I\setminus S}(2-\deg_{H-S}(v))_+-2|S|\right].
$$
For completeness, the optimization has constraints $0\le x_e\le1$ and $\sum_{e\ni v}x_e\le2$. The vertex-edge incidence matrix of a bipartite graph is totally unimodular by signing one side to obtain an oriented incidence matrix. Adding identity rows preserves the property, so primal and dual optima can be taken integral. In the dual let $y_v\ge0$ price vertex capacities and eliminate the upper-bound price of $uv$ as $(1_I(u)+1_I(v)-y_u-y_v)_+$. Subtract the minimized dual cost from $2|I|$ and put $s_v=1_I(v)-y_v$. The resulting maximum is $2\sum s_v-\sum_{uv}(s_u+s_v)_+$. Values less than $-1$ can be raised to $-1$ profitably. The negative vertices form $S$. For fixed $S$, choosing $s_v=1$ on an unmarked vertex contributes $2-\deg_{H-S}(v)$; each edge between two positive vertices is charged twice. Taking positive contributions gives the formula.

Use a maximizing $S$. In $H-S$ let $z$ count isolated unmarked vertices, $e$ count isolated edges with both ends unmarked, and $l$ count all other unmarked leaves. The formula gives $b/2=z+e+l/2-|S|$. Delete, in addition to $S$, each neighbor of one of the $l$ leaves. None of these added deletions is one of the counted vertices: adjacent leaves would already have formed an isolated edge, and marked vertices are uncounted. With the resulting $X$, we have $d(X)\ge z+e+l$ and $|X|\le |S|+l$. Consequently
$$ |X|+b/2\le z+e+3l/2\le (3/2)d(X). $$
The denominator is positive since $b>0$. Using this cut in every copy proves the finite assertion as well. The constant is sharp for one level: take a three-vertex path whose middle vertex and one end are marked. Here $b=1$, and deleting the middle vertex isolates the unmarked end. Any cut producing such a component must delete that middle vertex, so $R=3/2$. The same dual argument works on any bipartite $H$ if an optimum degree-at-most-two edge set can be chosen acyclic. Retaining cycles without that hypothesis undercounts the ends required by Hamiltonicity.

## A bound for arbitrarily many levels

Start from one fixed $(H_0,P_0)$ with $b_0>0$. At level $j$ form $H_j=J(m_j,a_j)$ from the previous marked graph, with $m_j\ge2$. Designate as $P_j$ any set of at least two vertices drawn from the new universal vertices and inherited marks. Assume that each level retains the obstruction $b_j=b(H_j,P_j)>0$. For every $j\ge1$ and every initial $X_0$ with $d_0=d(X_0)>0$,
$$
 \tau(H_j)\le\frac{|X_0|+b_0/2+3/2}{d_0}.
$$
The bound is independent of the number of levels, copy counts, and numbers of universal vertices.

For one step put $h=\lfloor mb/2\rfloor+1$. With $h$ universal vertices there is a Hamilton cycle by the path argument. Adding one universal vertex to a Hamiltonian graph makes it Hamilton-connected: for two old prescribed ends, cut the outgoing edge from each on an oriented Hamilton cycle and connect their successors through the new vertex. For a prescribed new end, break the old cycle at the other end and extend there from the opposite end of the resulting path. Further universal vertices preserve this property. Hence $b'>0$ for at least two new marks forces $a\le h$. If $a<h$, temporarily add $h-a$ universal vertices, build the cycle, then delete them again. The remaining spanning paths have at most $2(h-a)$ ends. If $a=h$, break a cycle edge incident to any new mark, giving at most one unmarked end. In either case
$$a+b'/2\le mb/2+3/2.$$

Carry $X$ to the next level as $X'$ consisting of every new universal vertex and the copy of $X$ in every gadget. Then $|X'|=a+m|X|$ and $d'(X')\ge md(X)$: the counted components contain neither inherited nor new marks, and no new edge connects them. Thus
$$ |X'|+b'/2\le m(|X|+b/2)+3/2.$$
After division by $m_1\cdots m_j$, the cumulative error is at most $(3/2)\sum_{i\ge1}2^{-i}=3/2$. The carried cut has at least $m_1\cdots m_j d_0\ge2$ components and proves the bound. For a tree seed this yields the uniform bound $3/2+3/(2d_0)\le3$ using the certificate above.

## Allowing fresh marks inside a copy

There is also a bound when the new marked set $Q$, of size at least two, has arbitrary locations. For copy $i$, let $Q_i$ be its vertices in $Q$, and put $b_i=b(H,P\cup Q_i)$. Write $B=\sum_i b_i$. If $b'=b(J,Q)>0$, then
$$a+b'/2\le B/2+7/2.$$

To see this, temporarily make the ordinary vertices of $Q$ a second clique. Use a local forest attaining $b_i$ in each copy. Give each end one of three labels: inherited mark, fresh mark, or neither, resolving overlap in favor of either mark. Encode paths as edges on these three labels. Each nonempty connected component has at most two odd degrees, hence has an Euler trail. Put its paths in trail order, then concatenate the at most three lists cyclically. Inside the lists, equal marked labels can be joined directly. At most $\lfloor B/2\rfloor$ internal joins have two unmarked ends. Use one universal vertex at each such join and allow one at each seam. Thus $h=\lfloor B/2\rfloor+3$ universal vertices suffice for a Hamilton cycle in the augmented graph.

If $a\ge h+1$, the augmented graph is Hamilton-connected by the preceding argument. Take a spanning path between two members of $Q$, then delete every edge it uses from the second clique that is absent in $J$. The resulting paths have all ends in $Q$, contradicting $b'>0$. If $a\le h$, use $h-a$ temporary universal vertices to build the cycle and remove those vertices and the extra clique edges. The number of unmarked ends is at most $2(h-a)$, unless nothing was removed, in which case break one edge at a mark. In either case $a+b'/2\le h+1/2$. This proves the bound.

In a hierarchy with fresh marks, one can now pass a cut through copies carrying positive local deficit. At a node with marked set $Q$, give its children the enlarged marks $P\cup Q_i$. For each positive-deficit child choose a cut $X_i$ with $d_i>0$ components avoiding its enlarged marks. In the other children delete nothing. Delete all universal vertices at the node. The new cut has at least $\sum d_i$ components disjoint from $Q$, and its size plus $b'/2$ is at most $\sum (|X_i|+b_i/2)+7/2$ over the positive children. Each counted component avoids the inherited clique edges.

In particular, suppose that on performing this recursion **every positive-deficit internal node has at least two positive-deficit children**, down to a fixed finite seed. At each positive leaf choose a cut achieving $R$ with its enlarged marks. There are fewer internal nodes than leaves, so summing the inequalities gives a root cut with ratio at most the largest leaf $R$ plus $7/2$. Indeed the root cut has at least the sum of the leaf component counts, each at least one, and that sum is at least two for a nontrivial recursion. This extension allows freshly marked interior vertices. It leaves open branches on which just one child, or none, carries the deficit. Neither of the replication bounds deals with arbitrary graphs or unrestricted seed families.

## Sources

1. V. Chvátal, *Tough graphs and Hamiltonian circuits*, Discrete Mathematics 5 (1973), 215–228. [Article](https://doi.org/10.1016/0012-365X(73)90138-6).
2. D. Bauer, H. J. Broersma and H. J. Veldman, *Not every 2-tough graph is Hamiltonian*, Discrete Applied Mathematics 99 (2000), 317–321. [Article](https://doi.org/10.1016/S0166-218X(99)00141-9).
3. *Chvátal's Toughness Conjecture for Dense Almost Regular Graphs* (2026) proves a threshold of four for sufficiently large graphs of linear minimum degree with a prescribed small degree spread. Its hypotheses do not cover arbitrary graphs. [Preprint](https://arxiv.org/abs/2611.12519).
