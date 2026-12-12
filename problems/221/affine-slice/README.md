# Cancellation in the affine-slice determinant for exact matching

[Paper](affine-slice.pdf) · [LaTeX source](paper.tex) · [Checker](verify.py) · [Source and scope](verification.md)

A bipartite graph on 12 vertices per side has **48** perfect matchings with exactly two red edges. In Du’s proposed test their signed polynomial is **identically zero**.

The cancellation is the coefficient of degree two in

\[
(2y-1)^2(2y^2-1)^2,
\]

which is \(4-2-2=0\). The graph is 3-extendible, and the same calculation works for arbitrarily high extendibility. This resolves the nonvanishing assertion left undecided in [the earlier brace reduction](https://github.com/VictorLiwentao/proofatlas-research-notes/blob/8bb72b7b19f8f713d8e14b938b554853de9984a5/problems/221/notes/brace-reduction.md). The existence of a deterministic polynomial-time algorithm for all exact bipartite matching instances remains open in this work.

Run `python3 verify.py --matrix` with Python 3.10 or later. Run `sh build.sh` with TeX Live to rebuild the PDF.
