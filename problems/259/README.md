# A spectral criterion for prescribed Gauss curvature on the two-sphere

**Wentao Li and ChatGPT (OpenAI)** · Research draft · December 12, 2026

[Paper](nirenberg.pdf) · [Lean project](https://github.com/VictorLiwentao/nirenberg-problem) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000033&version=1) · [Main theorem in Lean](https://github.com/VictorLiwentao/nirenberg-problem/blob/main/ProofAtlas/Nirenberg/Original.lean#L33) · [LaTeX](paper.tex) · [Verification and source comparison](verification.md) · [Exact checks](verify.py) · [Output](checks.log)

The Nirenberg problem asks which smooth functions on the unit sphere are Gauss curvatures after multiplying the round metric by a smooth positive function. The coordinates of the sphere are fixed.

Theorem 1.1 proposes an answer in terms of the spherical harmonic coefficients of the prescribed function. At each level the rule constructs a finite symmetric matrix and shifts its largest eigenvalue by an explicit scalar. The positive part converges. A positive limit means that a metric exists. Its reciprocal gives the least possible maximum length dilation.

Theorem 1.2 explains a difficulty in using truncated data. Even a strictly negative constant can be matched in any fixed number of harmonic degrees by a smooth metric. If a prescribed bound on length dilation rules out exact realization, the least possible curvature norm in these interpolation problems grows linearly in the cutoff.

## Reading guide

| Pages | Argument |
|---|---|
| 1–2 | The input coefficients, matrix entries and full characterization |
| 3–4 | Compactness from a bound on maximum dilation |
| 4–6 | Upper estimate and construction of the matching polynomial densities |
| 7 | Finite obstructions at a specified dilation bound |
| 7–9 | Sharp interpolation cost and the Sobolev threshold |
| 9–10 | Exact small-matrix and positive Rayleigh checks |

The [paper-to-Lean guide](https://github.com/VictorLiwentao/nirenberg-problem/blob/main/docs/259.md) connects the spectral criterion and the geometric conclusion to the formal proof. The spectral sequence is very large. No finite decision procedure for arbitrary smooth input is claimed.

The draft and check script were developed by ChatGPT in response to Wentao Li’s research request. The byline follows the convention used in the project. External assessment and any determination of priority are separate from the derivation here.

## Reproduce

Use Python 3.12 with SymPy 1.14.0, Bash, pdfLaTeX with AMS and Latin Modern packages, and Poppler. Run the manifest before rebuilding, as another TeX installation may yield different PDF bytes.

```sh
sha256sum -c SHA256SUMS
python -m pip install -r requirements.txt
python verify.py > replay.log
diff -u checks.log replay.log
bash build.sh
```
