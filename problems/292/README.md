# A packet rule and a second tableau for Kronecker coefficients

Wentao Li and ChatGPT (OpenAI) · Research draft · December 12, 2026

[Read the paper](kronecker.pdf) · [Source](paper.tex) · [Proof and literature audit](verification.md) · [Run a small example](demo.py)

A Kronecker coefficient counts the multiplicity of one irreducible symmetric-group representation in the tensor product of two others. The paper proposes a rule for arbitrary triples of partitions of the same size. It counts certain three-dimensional tables, each with weight one.

The central construction sends a table to three ordinary semistandard tableaux and one distinguished table. It also gives a second tableau for Harman and Wilson's bitableaux, with equally sized fibers over every pair of output tableaux of given shapes.

**Scope.** Grouping equal marks in sets of prime size implements modular cancellation. The recognition procedure uses other tables with the same margins. It can be extremely expensive, and the paper gives an example requiring factorially many distinct tables in a written witness. The proof does not establish membership in #P. The proposed interpretation of the classical positivity question depends on the standard used for a combinatorial rule.

## Try it

Use a standard Python 3.10+ installation with assertions enabled. No third-party Python dependencies are required. Run in this directory.

```sh
python3 demo.py 2,1 2,1 2,1 --witness
python3 demo.py 3,2,1 3,2,1 3,2,1
```

The inputs are the three margins in the paper's order, μ, ν, λ. The first example counts one board and prints the five multiplicities that certify it. The second lists the five boards on page 10. Adding `--witness` prints their full collections. The examples are small by design.

| Pages | Argument |
|---|---|
| 1–3 | The counting set, the two readings, and the one-axis recording algorithm |
| 4–5 | Collision resolution, the two-row ballot argument and the restrictions on outputs |
| 6–7 | Why every required tableau occurs, and the three-stage bijection |
| 8 | The second reading and the equal-fiber bitableau map |
| 9 | Addition, dual certificates, size, the shortcut and inverse |
| 10 | Five contributing boards, reproducibility and references |

## Reproduce

```sh
sha256sum -c SHA256SUMS
bash replay.sh
ALL_COLORS=1 bash replay.sh
bash build.sh
```

The two replays use the shortcut and the full recoloring, respectively. The second takes longer. Each script checks against saved text output. Run the checksum check before rebuilding, as other TeX installations can produce different PDF bytes. The paper build uses pdfLaTeX, AMS, Latin Modern, microtype, mathtools, booktabs, geometry, xcolor, hyperref and Poppler. The scripts never require network access.

This is a written research draft. Its general statements have no Lean formalization or independent referee report. ChatGPT developed the construction, proofs and code in response to Wentao Li's research request. The byline follows the project convention.
