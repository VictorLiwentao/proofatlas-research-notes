# How much of a digraph must an out-neighborhood certificate use?

The Caccetta–Häggkvist conjecture remains unresolved here. The result below gives an exact obstruction to one way of proving it. For each integer \(g\ge3\), an explicit digraph with \(g^2\) vertices, minimum outdegree \(g+1\), and directed girth \(g\) requires **at least \(g^2-g+1\) vertices** in any fractional out-neighborhood packing that certifies the conjectured bound. That minimum is attained. The argument is symbolic for all \(g\). No claim of priority is made.

## The target and its status

Let \(D\) be a finite simple loopless digraph on \(n\) vertices, with minimum outdegree \(r\ge1\) and directed girth \(g\). Opposite arcs give a cycle of length two. Caccetta and Häggkvist conjectured \(g\le\lceil n/r\rceil\), equivalently \(n>(g-1)r\). The original reference is L. Caccetta and R. Häggkvist, “On minimal digraphs with given girth,” *Congressus Numerantium* **21** (1978), 181–187. Nathanson reproduces the formulation and the original bibliographic entry. [Nathanson, survey](https://arxiv.org/abs/math/0603469)

Shen proved \(g\le\lceil n/r\rceil+73\) and the exact bound for \(n\ge2r^2-3r+1\). Hladký, Král’ and Norin proved that an oriented graph of minimum outdegree at least \(0.3465n\) contains a directed triangle. The conjectured threshold in that case is \(n/3\). A November 2026 paper of Grzesik, Jaworska and Kuc continues to identify the full conjecture as open and solves a related exact-cycle-length question. [Shen](https://doi.org/10.1016/S0012-365X%2899%2900323-4) · [Hladký, Král’ and Norin](https://arxiv.org/abs/0908.2791) · [Grzesik, Jaworska and Kuc](https://arxiv.org/abs/2611.22909)

## A linear program equivalent to the full conjecture

Write \(A_{uv}=1\) when \(u\to v\) is an arc and zero otherwise. Let
\[
 T(D)=\min\{\mathbf1^{\mathsf T}x: x\ge0,\ Ax\ge\mathbf1\}
     =\max\{\mathbf1^{\mathsf T}y: y\ge0,\ A^{\mathsf T}y\le\mathbf1\}.
\]
The second equality is finite linear programming duality. A feasible \(y\) assigns weights to vertices, with total weight at most one among the vertices pointing to each given head. We call \(y\) a certificate when \(\sum y>g-1\). Summing the head capacities gives \(r\sum y\le n\), so such a certificate proves the integer bound for \(D\).

The assertion that **every** digraph of positive minimum outdegree has such a certificate is equivalent to the full conjecture. To see the converse implication, take a rational optimal primal solution with \(T(D)\le g-1\). Delete its zero coordinates and their vertices. Each surviving row still sees weight at least one. Replace vertex \(v\) by \(q x_v\) independent copies for a common denominator \(q\), and replace each arc with all corresponding arcs between copies. The resulting graph has at most \(q(g-1)\) vertices and minimum outdegree at least \(q\). A directed cycle projects to a closed directed walk in \(D\), which contains a directed cycle of no greater length. Its girth is therefore at least \(g\). This would disprove the conjecture. In the other direction, an ordinary counterexample admits the constant primal vector \(x_v=1/r\) of cost at most \(g-1\).

This equivalence motivates the proposed proof strategy of finding certificates on a small part of each graph. The following sharp example tests it.

## Full support on the classical sharp circulant

In fact the classical sharp example forces *every* coordinate of a strict certificate to be positive. For integers \(g\ge3\), \(r\ge1\), let \(n=(g-1)r+1\) and on \(\mathbb Z/n\mathbb Z\) join \(v\) to \(v+1,\ldots,v+r\). Every directed cycle must advance at least \(n\), while \(g-1\) steps can advance only \(n-1\). Taking \(g-1\) steps of size \(r\) and a final step of size one gives a length-\(g\) cycle. For *each* \(z\), deleting \(z\) leaves \(g-1\) disjoint intervals of length \(r\), and each interval is exactly the in-neighborhood of the vertex immediately after it. Their dual constraints sum to \(\sum_{v\ne z}y_v\le g-1\). Thus if the total is \(g-1+\varepsilon\), then \(y_z\ge\varepsilon\) at every vertex. The uniform vector \(1/r\) attains mass \(g-1+1/r\). This is an elementary consequence of the known construction. [Classical construction, Theorem 2](https://arxiv.org/abs/math/0603469)

More generally, consider any (r)-in-regular and (r)-out-regular graph with (n=(g-1)r+1) and invertible adjacency matrix (A). For a fixed (v), **every strict certificate uses (v)** exactly when the column (A^{-1}e_v) is entrywise at most (1/r). Indeed, maximize the dual packing after fixing (y_v=0). The dual of this restricted problem minimizes (sum x) subject to (xge0) and ((Ax)_uge1) for all (u
e v). If its optimum is at most (g-1), then
[
 n-1lesum_{u
e v}(Ax)_ule rsum xle r(g-1)=n-1.
]
Equality forces (Ax=mathbf1-e_v). Its unique solution is (x=mathbf1/r-A^{-1}e_v). Conversely, if this vector is nonnegative, it covers the remaining rows at cost exactly (g-1). This proves the characterization. In particular, the entire vertex set is compulsory exactly when every entry of (A^{-1}) is at most (1/r).

The next family distinguishes strict certification with a small, exactly determined number of omitted vertices.

## A sharp support theorem

Take \(g\) cyclically ordered layers \(L_i\), each with vertices \((i,j)\), \(j\in\mathbb Z/g\mathbb Z\). Put in the arcs
\[
 (i,j)\longrightarrow(i,j+1),\qquad
 (i,j)\longrightarrow(i+1,h)\quad\text{for every }h.
\]
Both coordinates are read modulo \(g\). Every vertex has indegree and outdegree \(r=g+1\). A closed walk using interlayer arcs takes a positive multiple of \(g\) such arcs, and a closed walk within a layer also has length at least \(g\). The internal layer cycles attain this. Thus \(n=g^2=(g-1)r+1\), the smallest integer the conjecture permits. This graph is a Cayley digraph, so its satisfaction of the conjecture also falls in Hamidoune’s known vertex-transitive case. [Nathanson, Theorem 8](https://arxiv.org/abs/math/0603469)

**Theorem.** The minimum support size of a feasible dual vector \(y\) with \(\sum y>g-1\) on this graph is \(g^2-g+1\).

**Lower bound.** Let \(s_i=\sum_{v\in L_i}y_v\), \(d_i=1-s_i\), and let \(k_i\) be the number of positive coordinates in \(L_i\). Every head in \(L_i\) receives weight \(s_{i-1}\) from the preceding layer and one internal predecessor weight. Consequently \(0\le s_i\le1\) and \(s_i\le k_i d_{i-1}\). The strict mass inequality gives \(\sum_i d_i<1\). All \(d_i>0\), since a zero would force \(s_{i+1}=0\), hence \(d_{i+1}=1\). It follows that
\[
  k_i\ \ge\ \frac{1-d_i}{d_{i-1}}
      \ >\ \sum_{j\ne i}\frac{d_j}{d_{i-1}} .
\]
After summing over \(i\), the right-hand side contains \(g-1\) cyclic ratio sums, one for each offset \(h\ne1\) modulo \(g\). For each offset, \(\sum_p d_{p+h}/d_p\ge g\) by AM–GM, since the product is one. Thus \(\sum_i k_i>g(g-1)\).

**Attainment.** Put \(a=g-1\), \(b=a/g\). In layer zero allow positive weight on all \(g\) vertices. In every other layer allow positive weight on \(a\) vertices. Distribute each layer total equally among its allowed vertices. Start with \(s_i=b\) everywhere. Feasibility in layer \(i\) is precisely \(s_{i-1}+s_i/k_i\le1\). This is tight for \(i\ne0\), while layer zero has slack \(1/g^2\). The starting mass is exactly \(g-1\).

Increase \(s_{g-1}\) by \(\varepsilon=1/(3g^2)\). For \(i=g-1,g-2,\ldots,1\), assign consecutive corrections \(\delta_{i-1}=-\delta_i/a\), with \(\delta_{g-1}=\varepsilon\). The constraints in every nonzero layer stay tight. The change to the left side in layer zero is \(\delta_{g-1}+\delta_0/g\le\varepsilon(1+1/g)<1/g^2\). All perturbed masses are positive. The total increase is
\[
  \varepsilon\sum_{j=0}^{g-1}(-1/a)^j>0
\]
because \(a\ge2\). The resulting strict certificate uses exactly \(g+(g-1)^2=g^2-g+1\) vertices. This proves the theorem.

In particular, no proof that always selects \(o(n)\) positively weighted rows of these out-neighborhood inequalities can work, even for regular vertex-transitive graphs meeting the extremal integer bound. A symmetric proof can still describe a dense vector very concisely. For instance, \(y_v=1/(g+1)\) is an optimal certificate on the entire graph.

## A distance obstruction around *every* shortest cycle

Use \(m=g+1\) layers of size \(g\) with the same arcs, indexing the first coordinate modulo \(m\). Every shortest cycle is an internal layer cycle, because traversing layers takes at least \(g+1\) arcs. Each such cycle has just \(g\) distinct external out-neighbors. The graph has \(n=g(g+1)\), degree \(g+1\), and \(g=\lceil n/r\rceil\).

The forward ball of radius \(t\le g-1\) about any shortest cycle consists of \(t+1\) entire layers. Every feasible vector satisfies \(s_i\le1\). At radius \(g-2\), every certificate supported there consequently has mass at most \(g-1\). At radius \(g-1\), assigning \(1/(g+1)\) to every vertex of the ball and zero elsewhere gives the feasible mass \(g^2/(g+1)>g-1\). Thus \(g-1\) is the exact minimum radius on this family. In the preceding \(g\)-layer construction, cycles meeting every layer can also be shortest, so the distinction in the number of layers matters.

## Structure surviving elimination of vertices

Suppose the conjecture is false. Choose a digraph with as few vertices as possible among all weighted obstructions \(T(D)\le g(D)-1\). It is strongly connected, since restriction to a sink strongly connected component preserves all outgoing primal constraints there and cannot decrease the girth. An optimal extreme primal vector \(x\) must be positive on every vertex by the support-deletion argument. At an extreme point, the active constraints must have full column rank. The only candidates now are the \(n\) rows of \(A\). Hence \(A\) is nonsingular, \(Ax=\mathbf1\), and \(x=A^{-1}\mathbf1>0\).

Take an optimal dual vector \(y\). Complementary slackness and \(x>0\) give \(A^{\mathsf T}y=\mathbf1\). Thus \(y=A^{-\mathsf T}\mathbf1\) is also primal-feasible on the transposed graph, which has the same directed girth. Its mass is the primal optimum. If any \(y_v=0\), deletion on the transposed graph gives a smaller weighted obstruction. Hence \(y>0\). In particular the row supports are pairwise incomparable, since their \(x\)-masses are all one and nonsingularity rules out identical rows. The same holds for column supports using \(y\). A nonzero determinant term supplies a directed cycle cover.

Both layered families satisfy these algebraic restrictions. Indeed \(Az=0\) forces \(z_{i,j+1}=-\sum_h z_{i+1,h}\), independent of \(j\). Thus each layer has a common value \(c_i=-g c_{i+1}\). Periodicity forces all \(c_i=0\). The primal and dual optimizers are the strictly positive constant vectors \(1/(g+1)\).

The unresolved implication can now be stated just for these reduced matrices. Given a strongly connected loopless \(0\)-\(1\) adjacency matrix with directed girth \(g\), nonsingular \(A\), and \(A^{-1}\mathbf1,A^{-\mathsf T}\mathbf1>0\), one still needs to prove \(\mathbf1^{\mathsf T}A^{-1}\mathbf1>g-1\) or to find a violation. No example or bound in this note settles that inequality.

## Verification

The companion Python script constructs the graphs, measures directed girth by breadth-first search, and checks the explicit extremizing certificates against every column with rational arithmetic for \(3\le g\le16\). It also checks the radius statements directly and independently enumerates the vertices of the reduced support-size linear programs at \(g=3\), finding a minimum of seven out of nine vertices. The lower bound on support for arbitrary \(g\) follows from the AM–GM argument above.
