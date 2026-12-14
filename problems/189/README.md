# 189 · Capacity of the binary deletion channel

**Information theory** · Candidate proof · December 12, 2026

[Paper, 12 pages](deletion.pdf) · [Proof audit and prior work](verification.md) · [LaTeX](deletion.tex) · [Recursion](formula.py) · [Finite checks](check.py) · [Results](checks.log)

A channel independently deletes each bit with probability $d$. The receiver sees the remaining bits in order, with no markers for the gaps. How many bits of information can be sent reliably per input bit?

The paper proposes an exact series for every $0<d<1$. It grows a weighted binary tree by one level at a time, using one reweighting per length. The coefficients require no optimization over input distributions. Matching coding and converse bounds control the tail uniformly in $d$.

## Why the input matters

The most consequential claim is that **there is only one stationary input process attaining capacity**. If two optimal processes existed, a transmitter could switch between them at two randomly chosen locations. Their different pattern frequencies would reveal the junctions in the trace. The location information would exceed the maximum possible finite-block overhead.

The argument predicts the same limiting pattern frequencies for every reliable code sequence approaching capacity. It also gives an exponential bound on the probability that decoding succeeds and the input or trace has atypical frequencies.

| Question | Where to look |
|---|---|
| How do the finite expressions determine the rate? | [Theorem 1.1, pp. 1–2](deletion.pdf#page=2) and [the coding bounds, pp. 3–5](deletion.pdf#page=3) |
| Why can the decoder distinguish the two sources? | [Lemmas 3.1–3.2, pp. 5–6](deletion.pdf#page=5) |
| Why do two random switches give a contradiction? | [Theorem 3.3, pp. 6–7](deletion.pdf#page=6) |
| What can be said for arbitrary codes? | [Theorem 1.2 and its proof, p. 7](deletion.pdf#page=7) and [Theorem 4.1, pp. 8–9](deletion.pdf#page=8) |
| How much information is lost at each scale? | [Theorem 6.1, pp. 10–11](deletion.pdf#page=10) |

## Scope

The [listed question](verification.md#target) asks for the exact function. The theorem represents that function by a uniformly and absolutely convergent series with an explicit error bound. Classical results already imply computability through finite optimizations. The distinction here is the specific recursion, its connection to the stationary source and the constraints it imposes on all good codes. The tables grow exponentially. The draft supplies neither an elementary closed form nor a practical improvement to numerical estimates.

Whether this representation resolves the traditional evaluation question depends on what form of answer is required. The finite tests do not certify the infinite arguments. There is no Lean verification or claim of priority or external acceptance.

## Reproduce

Use Python 3.10 or later with the standard library. The PDF build uses pdfLaTeX with AMS packages, Latin Modern, microtype, geometry, mathtools, booktabs, xcolor and hyperref.

```sh
sha256sum -c SHA256SUMS
python3 check.py
python3 formula.py 0.5 --depth 8
./build.sh
```

The example prints the raw bounds from (1.4). A negative lower bound at small depth is uninformative. The displayed numbers use floating point. The [verification notes](verification.md#reproduction) specify the test environment.

[Return to the index](https://github.com/VictorLiwentao/proofatlas-research-notes)
