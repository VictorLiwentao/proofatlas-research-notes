---
title: "A boundary certificate for six perfect matchings"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

The Berge–Fulkerson conjecture asks whether every finite bridgeless cubic graph has six perfect matchings, with repetitions allowed, whose sum covers every edge twice. We tried to produce incompatible boundary conditions on the two sides of a cut. The resulting finite calculation proves the following restricted statement. The number of vertices is unrestricted.

**Theorem (computer-assisted).** If a finite bridgeless cubic graph admits an ordering of its vertices in which at most six edges cross each prefix cut, it has a Berge–Fulkerson cover.

The proof permits parallel edges. A loop on a vertex of a connected cubic graph forces its third incident edge to be a bridge, so loops do not occur here. It suffices to handle connected graphs: restrict the ordering to each component, and take the unions of the correspondingly numbered matchings. We make no assertion of priority for the theorem.

### Reading a graph from its vertex ordering

Use the numbers $1,\dots,6$ for the matchings. Label each edge by the pair of matchings containing it. The local rule at each vertex says that its three pairs are disjoint and together contain all six numbers. Conversely this rule produces the six required matchings. It permits two numbered matchings to coincide.

At a prefix of the ordering, the crossing edges give numbered boundary ports. Processing the next vertex consumes some $r$ of the $w$ ports, and produces $3-r$ new ports. The width becomes $w+3-2r$. Colors on consumed ports must be disjoint. The remaining colors can be partitioned into ordered pairs on the new ports in every possible way. The other ports keep their colors. For a set of possible boundary assignments this update takes the union of the updates of individual assignments; in particular it is monotone under inclusion.

Each color appears on a number of ports congruent modulo two to the number of processed vertices: each vertex uses that color once and each internal edge of that color contributes twice. At odd prefixes the width is odd. Width one is impossible in a connected bridgeless graph since the crossing edge would be a bridge. Under the width hypothesis only three and five remain. We identify assignments that differ by a permutation of the six colors. This identification is exact because any extension can be relabeled along with the prefix.

* At width three each color occurs once. There is one boundary type.
* At width five there are ten appearances. Either one color occurs five times and the others once, or two colors occur three times and the others once. The first case gives one type. In the second case choose an unordered pair, allowing repetition, of the ten triples of port positions for the two repeated colors. The four singleton incidences fill the remaining slots uniquely up to relabeling. Hence there are $1+\binom{11}{2}=56$ types.

The signature of a prefix is the set of its attainable types. The certificate keeps lower bounds on signatures, represented as subsets of these types. If a smaller set of possibilities suffices for every subsequent move, so does any larger one.

### Tracking which prefixes can still close without bridges

A rejected input graph with a bridge can have an empty signature. To avoid imposing any claim on such graphs, record the partition of the ports by connected component of the prefix. For each internal bridge also record the unordered split of its component's ports induced by deleting that edge. Repeated copies of an identical split need be recorded only once: the update below treats them identically.

Every component of a proper prefix of a connected bridgeless graph has at least two ports. Every side of an internal bridge must carry a port. Without one, that bridge would persist after the rest of the graph was attached. The verifier discards violations of these two necessary conditions.

When a new vertex is added, all components on which it consumes a port merge with it; the other components are unchanged. An old bridge disappears precisely when the new vertex attaches on both sides of its split. If only one side is hit, the other side stays detached upon deletion of the bridge, and the remainder of the merged component lies on the hit side. If neither side is hit the split persists. A new edge to an old component is a bridge precisely when that component received only one attachment. These rules determine every surviving split from the recorded data. At the last vertex require connectedness, deletion of all old bridges by the attachments, and at least two attachments to each old component. Only a three-port state can close.

### Finite induction

The accompanying JSON table groups nonempty signature bounds by width and by the component-and-bridge information above. Ports may be renumbered simultaneously in the geometry and the signature. The checker proves the following by direct enumeration.

1. The one-vertex prefix appears. It has three ports, one component, no internal bridge, and its unique type is attainable.
2. For each listed bound, process **every** choice of two successive vertices that stays within width six, satisfies the necessary structural conditions, and reaches another proper odd prefix. The resulting set of types contains another listed bound after renumbering the ports. This is checked by exact bit-set inclusion. No minimality or exhaustiveness claim about the contents of the supplied table is needed.
3. Every listed bound from which a connected bridgeless closure is possible supplies the unique three-port type, whose disjoint pairs extend over the final vertex.

To apply the induction, number the actual ports so that the listed bound is contained in the attainable signature. Use the next two actual vertices as the enumerated move. All types derived from the bound are attainable for the new prefix. Renumber the actual ports by the same permutation used on this derived set. The next listed bound is now attainable. This argument only needs one numbering of the actual ports at each step. A cubic graph has an even number of vertices, so the final one-vertex closure completes the induction.

### A replacement rule with an unrestricted exterior

Suppose five edges join a prefix to the rest of a bridgeless cubic graph, and the cuts up through this prefix have width at most six. The signature of the prefix contains the *entire* signature of at least one of these pieces, with a suitable identification of ports:

* a single cubic vertex on three ports and a wire joining the other two ports;
* a path on three cubic vertices, with two ports at each endpoint and one at the middle vertex;
* a pentagon, with one port at each vertex.

Indeed these pieces have respectively 10, 15 and 12 labeled signatures under port permutation. The script `check_caps.py` checks that one of these 37 signatures is a subset of each of the 530 stored five-port bounds. It calculates the signatures directly: on a pentagon, for example, guess the two colors on its first internal edge and propagate around the cycle, checking disjointness and closure. Signature inclusion proves the claim for the actual prefix.

Consequently **every six-matching cover after this replacement lifts to a cover before it**, regardless of the size or cutwidth of the exterior. To lift, retain the exterior and its port colors, and extend those colors over the original prefix. If the exterior is connected and internally bridgeless with distinct port vertices, all three kinds of replacements also give bridgeless graphs: each component of a replacement attaches at least twice and every internal bridge of a replacement separates ports on both sides. Thus a prefix with more than five vertices and such an exterior is reducible to a strictly smaller bridgeless graph.

### Reproduction and scope

Run `python verify.py` beside `invariant.json`. The checker uses the Python standard library and verifies 42 terminal geometries, 534 signature bounds and 80,116 distinct successor checks after duplicate transfers are combined. Running `python verify.py --generate` reconstructs the table by closing the initial state under the moves and discarding dominated bounds. Run `python check_bridges.py` for a separate comparison of 3,818 structural updates with explicit edge deletion in the bridge forest. These counts concern boundary data, so the proof covers graphs of every finite order satisfying the width condition.

For five-edge cuts without a width hypothesis, two disjoint abstract signatures, of sizes 26 and 30, both pass all 37 closure tests. They also pass the necessary tests from simultaneous exchanges between disjoint pairs of matchings. For two colors, edges carrying just one of the two form alternating cycles and paths, with boundary incidences as path ends. If there are four ends, the paths choose one of three pairings. Swapping along either path preserves the local rule. For disjoint color pairs, these choices of swaps commute. The script checks that, for every state and every partition of the six colors into pairs, at least one permitted path pairing keeps every resulting state in the same signature. An abstract signature passing these tests need not come from a graph. Neither signature is offered as a counterexample. The unrestricted conjecture remains unresolved here.

### References

* E. Máčajová and G. Mazzuoccolo, *Reduction of the Berge–Fulkerson conjecture to cyclically 5-edge-connected snarks*, Proceedings of the American Mathematical Society (2020). This is the prior reduction for cyclic four-edge cuts. [Article](https://doi.org/10.1090/proc/15057).
* P. Magalhães Júnior and A. K. Silva, *On some perfect matching conjectures in infinite, cubic, bridgeless graphs*, Conjecture 1.1 for the finite target. [Preprint](https://arxiv.org/abs/2607.29511).
