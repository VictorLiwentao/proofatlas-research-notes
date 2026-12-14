# 241 · The real Grothendieck constant

**Functional analysis** · December 12, 2026

The moment formula gives rational approximations and witnesses converging to the same sharp constant. [Computability was known](https://www.dsteurer.org/paper/grothendieck.pdf). The separate nonattainment argument concerns equality at finite matrix sizes.

## Can a finite matrix attain the constant?

[Nonattainment paper](nonattainment/nonattainment.pdf) · [Proof audit](nonattainment/verification.md) · [Source and checks](nonattainment/)

The new draft argues that for each fixed number of rows there is a strict gap below the universal ratio, even if the number of columns is unrestricted. Both side lengths must therefore diverge in an extremizing sequence. The proof leaves the dimension of the vectors unrestricted.

## A moment series for the constant

**Rational series with matrix witnesses**

[Paper](grothendieck.pdf) · [LaTeX](grothendieck.tex) · [Proof audit and source comparison](verification.md) · [Coefficient rules](formula.py) · [Tests](verify.py) · [Output](checks.log)

How much can a bilinear form gain if each sign is replaced by a unit vector and each sign product by an inner product? The largest possible factor, over all real matrices and vector dimensions, is the real Grothendieck constant.

The manuscript gives a series of rational numbers for that factor. For every dimension it specifies one vector configuration, all signed permutations of a single vector. A polynomial moment calculation produces a matrix whose ratio approaches the universal bound. The proof explains why the same calculation controls every rectangular matrix.

| Finding | Location |
|---|---|
| Universal bounds from two integrals | [Theorem 1.1, p. 2](grothendieck.pdf#page=2) |
| Why one orbit suffices | [Section 2, pp. 2–4](grothendieck.pdf#page=3) |
| Matching matrix and sign representation | [Proposition 3.1, pp. 4–5](grothendieck.pdf#page=4) |
| Rational series, tail bound and explicit matrices | [Theorem 4.1, p. 6](grothendieck.pdf#page=6) |
| Exact finite example | [Proposition 5.1, p. 7](grothendieck.pdf#page=7) |

**Scope.** This is a proposed answer in the sense of an exact convergent formula. Whether it meets the intended standard for an evaluation of the classical constant is a separate judgment. Computability was already known. The construction is too large for practical decimal evaluation. There is no claimed improvement to published numerical bounds or Lean verification.

## Reproduce the series checks

The checks use Python 3.12 and SymPy 1.14.0. The paper uses pdfLaTeX with AMS, Latin Modern and microtype. Check the manifest before rebuilding, as PDF bytes depend on the TeX installation.

```sh
sha256sum -c SHA256SUMS
python verify.py
sh build.sh
```

The audit explains exactly which parts the script exercises. The function `level` in the reference implementation is a literal arithmetic specification and exceeds practical resources at the starting index.
