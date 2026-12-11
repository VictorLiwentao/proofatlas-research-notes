---
title: "Prime induced subgraphs of Ramsey graphs"
subtitle: "Research note on the diagonal Ramsey growth question"
date: "December 11, 2026"
geometry: margin=1in
---

The diagonal Ramsey growth question asks whether $R(k,k)^{1/k}$ converges. The argument below restricts the question to graphs that cannot be decomposed by substitution. It leaves convergence open. Priority of the auxiliary result has not been established.

Write $h(G)=\max(\omega(G),\alpha(G))$. Color edges red and nonedges blue. A module is a set of vertices that every outside vertex sees in just one color. A graph is prime if it has no module of size strictly between one and its order. We allow the two graphs of order two as prime templates.

**Proposition.** For each $c>0$ there exists $d>0$ such that every graph $G$ of order $n\ge 2^{ck}$ with $h(G)\le k$ has a prime induced subgraph of order at least $dn$.

**Decomposition.** A graph is a substitution into a prime template, recursively. Indeed, if it has a proper nonsingleton module, contract that module to one vertex, recursively decompose both smaller graphs and graft the tree for the module at the contracted vertex. Leaves are individual vertices. Children of each node are nonempty blocks, and their mutual colors are those of its template. Representatives of the children induce that template. Incomparable nodes see each other in a single color. The tree height is at most $2k$. From a child to its parent, a vertex in another child extends either a largest red clique or a largest blue clique of the child, so $\omega+\alpha$ increases at least once per edge.

**Large nodes.** Put $T=2^{ck/3}$ and $f(x)=(1+x)\log_2(1+x)-x\log_2x$. Choose $\gamma>0$ with $f(\gamma)<c/4$. For large $k$ every vertex set of size at least $T$ has cliques of *both* colors of size at least $\gamma k$. In fact the binomial bound for $R(\lceil\gamma k\rceil,k+1)$ is $2^{(f(\gamma)+o(1))k}<T$, and there is no clique of either color of size $k+1$. Call nodes of size at least $T$ large. They form a rooted subtree. An antichain of large nodes has bounded size. With $q=\lfloor1/\gamma\rfloor+1$, among $R(q,q)$ such nodes there would be $q$ with the same mutual color, whose internal cliques of that color combine to exceed $k$. Write $A=R(q,q)$. There are at most $A$ nodes per depth and hence $O_c(k)$ large nodes. There are at most $A$ leaves and $A-1$ branching nodes in the large subtree. After suppressing nodes with one large child, the number of maximal chains of such unary nodes is also bounded in terms of $A$.

**Exits.** The nonlarge children of large nodes partition the vertices. Choose a fixed integer $D$ with $f(1/D)<c/4$ and put $M=R(D,D)$. Each exit of order at least $M$ contains a $D$-clique of some color. Assign it one such color. Between the red-assigned exits, the graph on representatives has no red clique of order $\lfloor k/D\rfloor+1$ and no blue clique of order $k+1$. The same binomial bound gives at most $2^{(f(1/D)+o(1))k}$ red-assigned exits, and the same estimate holds for blue. Their orders are less than $T$, so these exits jointly contain $o(n)$ vertices.

**Concentration along chains.** For a node $u$ with unique large child, let $U_r(u)$ consist of the vertices in its exits joined in red to that child, and define $U_b(u)$ similarly. On any one unary chain the sets $U_r(u)$ are pairwise red-complete across different levels, since all later sets lie in the earlier large child. Hence at most $\lfloor1/\gamma\rfloor$ of these sets have order at least $T$. Otherwise their red cliques would combine to exceed $k$. The blue sets satisfy the identical bound. There are only $O_c(1)$ exceptional nodes when these levels, the leaves and the branching nodes are collected over the large subtree. All other large nodes together own fewer than $O_c(k)\,2T=o(n)$ exit vertices. In particular no factor is lost at each successive level.

It follows that $n-o(n)$ vertices are in exits of size less than $M$ owned by $O_c(1)$ nodes. If the largest prime template has order $p$, each owner has at most $p$ children. Thus $n-o(n)\le O_c(1)Mp$. Representatives at a node attaining $p$ give the required induced subgraph. For the finitely many small $k$ decrease $d$, using $n<R(k+1,k+1)$. This proves the proposition.

**Consequence for the growth question.** Let $P(k)$ be the largest order of a prime graph with $h<k$. The random coloring lower bound $R(k,k)-1\ge 2^{ck}$ holds for any fixed $0<c<1/2$ and large $k$ (the expected number of monochromatic $k$-sets is at most $2\binom{n}{k}2^{-\binom{k}{2}}$). Applying the proposition to an extremal coloring gives
$$
d(R(k,k)-1)\le P(k)\le R(k,k)-1.
$$
The two sequences of normalized logarithms differ by $O(1/k)$. Thus convergence for prime graphs is equivalent to the original question. The proposition selects a large subgraph at a single scale. It supplies no relation between extremizers at different clique thresholds.

**Why adjacent scales alone are insufficient.** Even an increasing integer sequence can have exponentially bounded growth, asymptotically equal adjacent roots, and distinct lower and upper exponential growth rates. For example take $s_n=\lfloor 2^{n(1+\sin(\log n)/4)}\rfloor$, with natural logarithm inside the sine. The derivative of the exponent is bounded below by $1-\sqrt{2}/4$. The roots are $2^{1+\sin(\log n)/4}+o(1)$ and approach different limits along integers nearest to $\exp(2\pi j\pm\pi/2)$. Their adjacent differences tend to zero. Any adjacent-root approach must supply additional uniform control over distant indices.

**Sources.** [Erdős Problems, problem 77](https://www.erdosproblems.com/77) records the growth question and Erdős's references. [ProofAtlas](https://www.proofatlas.ai/open-problems/) lists it as entry 364 in the consulted ranking. Erdős and Szekeres, “A combinatorial problem in geometry” (1935), provides the classical binomial Ramsey bound. Erdős, “Some remarks on the theory of graphs” (1947), gives the probabilistic lower-bound method.
