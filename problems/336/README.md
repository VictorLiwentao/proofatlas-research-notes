# 336 · The site-percolation threshold on the square lattice

**Probability** · Candidate proof · December 13, 2026

[Paper, 10 pages](percolation.pdf) · [Proof audit and prior work](verification.md) · [LaTeX](percolation.tex) · [Series](series.py) · [Bounds](brackets.py) · [Finite checks](check.py)

Color each vertex of the infinite square grid black independently with probability $p$. Two black vertices connect when they share an edge. What is the infimum of the densities at which the origin has a positive chance of belonging to an infinite black cluster?

The paper gives an **absolutely convergent series of rational numbers for $p_c$**. Each term uses two finite tables. Count connected sets containing the origin, sorted by their size and the number of distinct neighboring vertices outside them. The first table uses edge neighbors. The second also allows diagonal neighbors.

## The idea

Let $F$ be the probability of a finite black cluster at the origin and $G$ the probability of a finite white cluster there, with diagonals allowed for white. Count an absent root as finite. By Russo’s matching theorem, below the threshold $F=1$ and $G<1$. Above it $G=1$ and $F<1$. Therefore

$$
\frac{\sqrt{1-G}-\sqrt{1-F}}{\sqrt{1-FG}}
=
\begin{cases}
+1 & p<p_c,\\
-1 & p>p_c.
\end{cases}
$$

Its integral is $2p_c-1$. Expanding the square roots turns the integral into a sum of factorial ratios weighted by the two tables. The difficulty is justifying that expansion arbitrarily close to the jump. The proof bounds the sum of the absolute contributions to $p_c$ by $3/2$ before collecting like terms.

| Question | In the paper |
|---|---|
| What is the series? | [Theorem 1.1 and the two lattices, pp. 1–2](percolation.pdf#page=1) |
| Which inequality singles out the two critical densities? | [Lemma 2.1 and Theorem 2.2, pp. 3–4](percolation.pdf#page=3) |
| Why does the integral give an absolutely convergent sum? | [Section 3, pp. 4–5](percolation.pdf#page=4) |
| How large can the omitted terms be? | [Theorem 4.2, pp. 6–7](percolation.pdf#page=6) |
| Can the tables themselves certify an error? | [Theorems 5.1 and 5.2, pp. 7–8](percolation.pdf#page=7) |

## What this answers

The [listed question](verification.md#target) asks for an exact value. The paper derives a rational series with a bound on the absolute tail, including before opposite signs are combined. Every coefficient is computed from finite sets without using $p_c$, an estimated exponent or a numerical root. The paper also gives nested rational intervals converging to the same value.

The interpretation matters. Classical methods already permit approximation in principle. The paper gives no elementary closed form or improved numerical estimate. At degree 26 the [partial sum](coefficients.txt) is about $0.541$ and the [certified interval](brackets.txt) is still very wide. The familiar estimate near $0.592746$ comes from earlier numerical work. The catalogue label records a proposed answer under the series interpretation. No claim of priority, formal verification or acceptance by ProofAtlas is made.

## Reproduce

Use Python 3.10 or later with its standard library. The PDF build uses pdfLaTeX with the AMS packages, Latin Modern, microtype, mathtools, geometry, booktabs, TikZ, xcolor and hyperref.

```sh
sha256sum -c SHA256SUMS
python3 check.py
python3 series.py --degree 26
python3 brackets.py --degree 26
./build.sh
```

The [test log](checks.log) records the exact arithmetic checks. They cover finite examples. The arguments for the infinite lattice are in the paper.
