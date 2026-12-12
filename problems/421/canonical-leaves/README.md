# Selecting canonical light leaves by descent coordinates

**Wentao Li and ChatGPT (OpenAI)** · Research draft · December 2026

[Read the proof](paper.pdf) · [Source](paper.tex) · [Verification notes](verification.md) · [Original question, pp. 2–3](https://arxiv.org/pdf/2004.00045v1#page=2)

For a fixed reduced word, Libedinsky and Williamson ask for a distinguished subset of subexpressions whose canonical light leaves form a basis after a particular projection. Once all the leaf maps are available, Gaussian elimination can always select a basis. The point of this draft is to select those very same indices from the word and Coxeter numbers without constructing the individual maps.

The key step is Lemma 4. In the right order, leaf values on descent monomials form a lower triangular matrix with ones on the diagonal. This preserves the ranks of all initial row segments after restriction. Section 7 shows that it can change which individual rows vanish.

The argument is written for arbitrary Coxeter systems in the standard real realization. It uses Soergel theory and a global linear test. The draft has no Lean formalization. The earlier [matching rule](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/kazhdan-lusztig-polynomials) and its Lean development concern a different selection. The two December 8 drafts by Adam Henriksson are prior work on the broader counting question.

The new argument, manuscript and tests were developed by ChatGPT in response to Wentao Li’s research request, building on the earlier joint project. This local draft makes no claim of independent review or priority.

## Reproduce

Use Python 3.12 and SymPy 1.14.0. Run with assertions enabled. The PDF uses pdfLaTeX with Latin Modern and standard AMS and LaTeX packages.

```sh
python -m pip install -r requirements.txt
python verify.py -v
python verify.py --s4
python direct_leaves.py
bash build.sh
```

The three saved logs are [tests.log](tests.log), [s4.log](s4.log) and [direct.log](direct.log). Run `sha256sum -c SHA256SUMS` on the extracted bundle before rebuilding. PDF bytes may vary with the TeX installation.
