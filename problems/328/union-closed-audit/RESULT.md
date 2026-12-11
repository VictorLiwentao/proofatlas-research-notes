# An exact test on graph properties with up to 28 ground elements

Let \(E=E(K_v)\) and \(m=|E|\). Consider any family \(F\subseteq2^E\) of labeled simple graphs that contains a nonempty graph, is closed under edge union, and is invariant under relabeling the \(v\) vertices. For \(3\le v\le8\), the exact computation below proves that **every nonempty inclusion-upset of every such family has mean edge count at least \(m/2\)**. In particular this search produced no counterexample to Frankl's conjecture. The claim is finite and specific to the induced vertex-permutation action on edges. No priority is claimed.

## Why invariant families suffice

For an arbitrary upset \(U\) of \(F\), average \(1_U\) over the relabeling group to obtain an invariant increasing weight \(w\) on \(F\). Relabeling preserves edge counts. Therefore the weighted sum of \(2|A|-m\) equals its original sum on \(U\). The positive-level sets of \(w\) are invariant upsets of \(F\), and each is a union-closed family, since the union of two members lies in \(F\) and contains each of them. The finite layer-set decomposition of \(w\) shows that a negative original sum would give a negative invariant family on the same edge set. Thus it suffices to certify every relabeling-invariant union-closed family. Transitivity on the edges ensures all ground elements occur equally often in each invariant family.

## The cut certificate

Index the isomorphism classes of graphs by \(i\), with representative \(G_i\) and orbit size \(a_i\). Selecting class \(i\) contributes

\[
w_i=a_i(2|E(G_i)|-m)
\]

to the total surplus. For every checked vertex permutation \(\pi\), if we select class \(i\) then we must also select the class of \(G_i\cup\pi(G_i)\). This is a unary implication obtained by combining isomorphic inputs. Any nontrivial invariant union-closed family contains \(K_v\), since the union of the relabelings of any nonempty member is \(K_v\). Accordingly we add the implication from the empty graph to the complete graph. The empty *family* is allowed by the relaxation and has surplus zero.

Write \(B=\sum_{w_i<0}-w_i\). The source supplies capacity \(-w_i\) to each negative node. Each positive node has capacity \(w_i\) to the sink. Each implication has capacity \(B+1\). The empty selection gives a cut of cost \(B\), so a minimizing cut respects every implication. Its cost is \(B+\sum_{i\text{ selected}}w_i\). A feasible integer flow of value \(B\) therefore rules out negative surplus for all genuine families. No constraints from unions of nonisomorphic graphs are needed in this calculation.

| Vertices | Ground edges | Graph orbits | Network arcs | Flow value \(B\) | Minimum surplus |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 4 | 7 | 6 | 0 |
| 4 | 6 | 11 | 27 | 60 | 0 |
| 5 | 10 | 34 | 198 | 1,260 | 0 |
| 6 | 15 | 156 | 2,844 | 51,480 | 0 |
| 7 | 21 | 1,044 | 89,750 | 3,879,876 | 0 |
| 8 | 28 | 12,346 | 2,509,051 | 561,632,400 | 0 |

For three through seven vertices, the code enumerates the orbits by applying adjacent vertex transpositions, then tests all possible isomorphic unions. At eight vertices it starts from McKay's list of graph representatives and checks every one of the \(8!\) relabelings of each representative. It checks that distinct representatives have disjoint orbits that together cover exactly \(2^{28}\) labeled graphs, and uses the exact orbit sizes as weights. For implications it takes the permutations with zero-indexed lexicographic index divisible by 71, giving 568 selected relabelings. Using a subset of valid implications enlarges the feasible class, which preserves the upper bound on possible deficits. [Eight-vertex graph data](https://users.cecs.anu.edu.au/~bdm/data/graph8.g6)

As a check on the role of the permutations, requiring only unions with images under single vertex transpositions gives a relaxation with minimum surplus \(-24\) already at four vertices. The negative selections are excluded by the additional isomorphic-union implications.

## Reproduction

Run `python graph_check.py` in this directory with a C++17 compiler, NumPy and SciPy. The script compiles its enumerators in a temporary directory. It checks capacity bounds, flow conservation, the residual cut and equality with the reported objective using integers. The bundled `graph8.g6` has SHA-256 `546a249902101c97d3aa590f93e53366854bd0a6f405aa59bdb32d25c57f845a`. No external solver service or download is required to rerun the computation.
