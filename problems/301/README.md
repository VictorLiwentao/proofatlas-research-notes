# 301 · Conforti–Cornuéjols Conjecture: Packing Property Implies Max-Flow Min-Cut

**Partial progress** · Combinatorics & discrete geometry

## Question

For every finite clutter H, prove or disprove that its packing property implies its max-flow min-cut property. Use the following precise linear-programming convention, with M the edge-by-vertex0/1 incidence matrix: the packing property says that min{w^T x:Mx>=1,x>=0}=max{1^T y:M^T y<=w,y>=0} has integral optimal solutions on both sides for every w in {0,1,+infinity}^V for which the optimum is finite. An infinite cost forces that primal coordinate to0 and omits the corresponding dual upper-bound constraint. The MFMC property requires integral optimal solutions on both sides for every finite nonnegative integral w. Equivalently, packing means the covering/edge-packing min-max equality holds for all minors with the usual feasible-case convention. The reverse implication MFMC implies packing is already known.

## Progress

A one-vertex replication test exposes a failure of a proposed matching exchange.

## Research files

- [notes/check.py](notes/check.py)
- [notes/research.md](notes/research.md)
- [notes/research.pdf](notes/research.pdf)

[Source for the question](https://arxiv.org/html/1210.4753)

[Return to the problem index](../../README.md)
