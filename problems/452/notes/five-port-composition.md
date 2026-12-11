---
title: "Which five-port pieces could defeat a six-matching cover?"
date: "December 11, 2026"
geometry: margin=1in
---

Berge and Fulkerson ask whether six perfect matchings of a bridgeless cubic graph can cover every edge twice. In a five-port piece we keep a dangling half-edge at each attachment. A six-cover labels every edge and port by two of six colors; the three labels at every vertex partition the colors. A boundary state records the labels at five ordered ports up to a simultaneous renaming of colors. The signature is the set of states with an extension. Two pieces glue successfully precisely when their signatures intersect in the chosen port order.

### What the two candidates mean

In each color the number of occupied ports is odd, by counting matched vertices. The ten color incidences at the boundary therefore split as $5+1+1+1+1+1$ or $3+3+1+1+1+1$. The former is a single state. In the latter, record the **two ports missed** by each of the two colors of multiplicity three. These two unordered pairs, with repetitions allowed, determine all remaining singleton columns up to color names. There are $1+\binom{11}{2}=56$ states.

Number the ports from 1 to 5, and color the edges of the pentagon $1,4,3,2,5,1$ red in $K_5$. Its complement is a blue pentagon. The 26-state candidate $X$ consists of the five-port single-color state and the 25 ways to choose one missed pair from each pentagon. The 30-state candidate $Y$ consists of the two missed pairs lying in the same pentagon. The checker verifies this description against the two integer masks in the previous note. It suffices for a disproof to realize signatures *contained* in the two masks with a bridgeless gluing.

**Restriction from ordinary three-edge-colorings.** In such a coloring the port multiplicities are $3,1,1$. Record the two singleton ports as an edge of $K_5$. Doubling this coloring produces a six-cover with two identical missed pairs. Thus a piece on the $X$ side must itself have no ordinary three-edge-coloring. On the $Y$ side, combining any two ordinary colorings as two disjoint triples of matching colors gives a six-cover. All their recorded edges must therefore belong to a single red or blue pentagon.

If an edge $ij$ is recorded, use the alternating paths of the majority color and the singleton color at $i$. Their four boundary ends are $i$ and the three majority ports. The path from $i$ ends at one of those three. Switching just that path moves the singleton at $i$ to a different port while fixing $j$. Interchanging the roles of $i$ and $j$ gives the other endpoint condition. Hence every nonisolated vertex of the recorded-edge graph has degree at least two. A nonempty subgraph of a pentagon with this property is the entire pentagon. On a three-edge-colorable $Y$ side the ordinary profiles must realize **exactly five** edges, forming one of these cycles.

In particular neither side can be bipartite. In a bipartite cubic five-port piece the port bipartition must be four to one: the difference is three times the difference of the vertex class sizes. A matching with three occupied ports uses two on the majority side and one on the minority side, by the same degree balance for one matching. Its missed pair lies among four ports, so the recorded edges cannot form a pentagon. An ordinary three-edge-coloring exists by the bipartite edge-coloring theorem, applied after completing each half-edge by a new leaf. These restrictions survive taking arbitrary subsets of the two candidate signatures.

### An infinite family of gluings

Use as starting pieces a pentagon with one port per vertex and the five-poles made by deleting a path on three vertices from the Petersen graph or the flower snark $J_5$. A cut edge leaves its port on the retained endpoint. The checker constructs the seed graphs explicitly. Order the ports arbitrarily. To combine two pieces introduce one cubic vertex $v$. Choose one of the triples
$$ (x,y,z)=(2,1,1),\quad(2,2,0),\quad(1,2,1) $$
or interchange left and right. Join $x$ pairs of ports between the pieces, $y$ remaining left ports to $v$, and $z$ remaining right ports to $v$. All choices use distinct ports; retain the five remaining ports, including any on $v$. Repeat in any binary tree.

**Computer-assisted proposition.** Glue any two pieces of this recursively generated family at all five ports in any order. The closed cubic graph has six perfect matchings covering every edge twice. No piece of the family has signature contained in $X$ or $Y$.

**Proof and certificate procedure.** For each seed and each of the 56 states, enumerate internal perfect matchings after removing precisely the vertices covered by the prescribed ports of each color. Reject repeated occupied ports at the same vertex in that color. Search the six lists for one choice per list covering each internal edge exactly twice. On a pentagon, compare this enumeration with direct propagation around the cycle.

For a join, fix the left boundary labels, enumerate all color renamings on the right, and require equality on each matched port. The labels arriving at $v$ must be disjoint. They determine its remaining port if there is one. Collect the resulting exterior states. This transfer is exact because partial labelings agreeing on the glued edges give a full labeling and every full labeling restricts in this way. The checker also compares the transfers with direct matching searches on three explicitly glued pairs of pentagons.

Keep lower bounds on signatures. Start with the seed signatures in all port orders. Discard a bound that contains another stored bound, and close under the three transfers and port permutations, inserting each uncovered image. Discarding supersets is valid because transfer is monotone in both inputs. Computation terminates with 377 bounds. Every transfer of two final bounds contains a final bound, and every seed contains one. By induction, each piece contains at least one of them. Every two final bounds intersect, the smallest intersection having size one. Thus there is a state at which the two actual pieces glue. Every bound also contains a state outside $X$ and one outside $Y$. All three finite assertions are checked by `python five_port_composition.py` in this directory, using the existing state definitions in `verify.py` and the cap types in `check_caps.py`. The run reconstructs the bounds from scratch.

The family has unbounded cutwidth. In repeated balanced $(2,1,1)$ joins, reserve the exposed port of each new central vertex for attaching it directly to the central vertex of its parent. The closed graphs then contain complete binary trees of arbitrarily large height as subgraphs. Their pathwidth is unbounded and cutwidth bounds pathwidth from above. Thus a single fixed bound on cutwidth would miss some graphs covered by this argument.

### Scope

The finite closure is for the displayed operations and seeds. No decomposition theorem places every bridgeless cubic graph in this family. In particular, signatures outside the family can still be candidates, and no pair of actual incompatible pieces has been found here. For the original hypothesis and a published connectivity reduction see [Máčajová and Mazzuoccolo](https://doi.org/10.1090/proc/15057). Priority for the restricted proposition has not been established.
