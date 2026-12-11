# 421 · Nonrecursive combinatorial interpretation of Kazhdan–Lusztig polynomials

**Candidate proof** · Algebra, representation & category theory · December 11, 2026

[Read the paper (PDF)](notes/masks.pdf) · [Proof audit and test results](notes/verification.md) · [LaTeX source](notes/masks.tex) · [Brenti’s Problem 1.10](https://www.samuelfhopkins.com/OPAC/files/proceedings/brenti.pdf#page=5)

## Which subexpressions should count?

For the reduced word `12321` of the permutation `4231`, the masks `01010` and `10001` both reach the identity with one down step. Counting both would give a coefficient of two where the correct coefficient is one. The proposed rule selects `10001`. Together with `00000`, it gives $P_{e,4231}(q)=1+q$.

[**Selecting subexpressions for Kazhdan–Lusztig polynomials by colored matchings**](notes/masks.pdf), by Wentao Li and ChatGPT (OpenAI), proposes a rule for every Coxeter system. For a fixed reduced word $\mathbf{s}$ for $v$, the rule selects a finite set of masks $\mathcal{M}_{\mathbf{s}}(u)$ without computing any smaller Kazhdan–Lusztig polynomials. The proposed identity is

$$
P_{u,v}(q)=\sum_{a\in\mathcal{M}_{\mathbf{s}}(u)} q^{d(a)}.
$$

Here $d(a)$ counts positions where taking the next letter would shorten the partial product, even when the mask skips that letter.

## What the argument establishes

Section 2 defines the rule using two finite graphs. The key step in Section 5 shows how a single projection can realize the selected masks as bases at every endpoint. Section 7 gives an equivalent test using partitions of finite multisets.

**Scope of the claim.** Each selected mask contributes positively. Deciding which masks qualify involves cancellation among matchings and encodes a linear independence test. Whether this meets the intended meaning of a combinatorial interpretation is the main question for review. The draft makes no claim of a local, cancellation-free membership test. There is no Lean formalization of this argument.

## Reproduce the example

From this directory, run the following with Python 3.

```sh
python notes/certificate.py
```

The [standalone checker](notes/certificate.py) reads [two tables](notes/certificate.tsv), certifies the first graph’s rank and enumerates the relevant matchings of the second graph. It uses only the Python standard library. [Expected output](notes/certificate.log)

The [broader comparison](notes/check.py) uses SymPy and a separate Hecke recurrence. It covers all 66 reduced words in $S_4$ and selected examples in finite and infinite groups. The [verification notes](notes/verification.md) give commands, logs, sources and the limits of these tests. The [original experiment](masks.py) remains available for comparison.

[Return to the problem index](../../README.md)
