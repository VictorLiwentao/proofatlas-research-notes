# Nonattainment in the real Grothendieck inequality

**Wentao Li and ChatGPT (OpenAI)** · Research draft · December 12, 2026

[Paper](nonattainment.pdf) · [LaTeX](nonattainment.tex) · [Proof audit](verification.md) · [Checks](check.py) · [Output](checks.log)

The Grothendieck ratio of a nonzero matrix compares its maximum bilinear score on unit vectors with its maximum on signs. Could one finite matrix attain the largest possible ratio?

**Theorem 1.1 gives a negative answer.** The draft gives an argument that, for every fixed number of rows, there is a strict gap below the universal constant, however many columns are allowed. In any sequence approaching the constant both sizes must tend to infinity.

This result concerns **matrix sizes**. It leaves the exact value of the real Grothendieck constant unresolved. It also leaves open whether the dimensions of the vectors have to grow.

## Reading guide

| Pages | Step |
|---|---|
| [1–3](nonattainment.pdf#page=1) | A sharp finite example would force almost-sure equality for an exact Gaussian rounding rule. A finite linear program reduces fixed-row problems to bounded size. |
| [3–4](nonattainment.pdf#page=3) | The choice of two signs at one site is controlled by analytic functions, even with diagonal entries. |
| [4–6](nonattainment.pdf#page=4) | Two crossing boundaries would change a constant score. Avoiding that contradiction forces dependence on one ordinary Gaussian coordinate. |
| [6–8](nonattainment.pdf#page=6) | Scaling that coordinate forces the signs to be halfspaces. Section 6 gives an alternative conclusion using a known one-dimensional sine inequality. |

The argument is written mathematics. It uses an exact rounding theorem from a recent preprint. The finite checks below exercise identities used in the paper. They do not establish the general theorem. No Lean formalization or external assessment is claimed.

## Reproduce

The checks require only the Python standard library. The PDF build uses pdfLaTeX with AMS, Latin Modern, microtype and geometry. The recorded build used Python 3.12 and TeX Live. Check the manifest before rebuilding because a different TeX installation can produce different bytes.

```sh
sha256sum -c SHA256SUMS
python check.py
sh build.sh
```
