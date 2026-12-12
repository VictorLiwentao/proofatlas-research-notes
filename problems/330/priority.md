# ProofAtlas 330 — the L4 estimate has a prior proof

Checked December 11, 2026 against the [release 36 listing](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json). This is a source correction, with no new-result claim.

Bingyang Hu, [Sparse domination and an extended Lp range for the trilinear Hilbert transform](https://arxiv.org/pdf/2610.39096), Theorem 1.1, p. 1, takes $2<p_j<\infty$ and $2/3<r<2$ where $1/r=\sum 1/p_j$. Take all three $p_j=4$. Then $r=4/3$. Replacing $t$ by $-t$ only changes the sign of the principal value, so the norm is identical to the one in the question.

There is a shorter route to this particular case from an earlier preprint. OpenAI, [An L3 bound for the trilinear Hilbert transform](https://github.com/openai/math/blob/main/preprints/An-L3-bound-for-the-trilinear-Hilbert-transform-October-5-2026/paper.pdf), October 5, 2026, Theorem 2.2 and the kernel reconstruction in Lemma 2.4, bounds the four-linear form for compactly supported smooth inputs by a constant times
$$\int_{\mathbb R}\prod_{j=0}^3 M_q f_j,\qquad M_q f=(M(|f|^q))^{1/q},\quad 2<q<3.$$
Apply Hölder with four exponents 4 and the Hardy–Littlewood maximal inequality on $L^{4/q}$. This bounds the form by $C\prod_{j=0}^3\|f_j\|_4$. Density and duality in $f_0$ give the result. For Schwartz inputs smooth cutoffs converge in Schwartz space, on which the principal-value pairing is continuous by odd cancellation at zero and rapid decay at infinity. This deduction uses the preprint's uniform estimate and does not attempt a reproof of that estimate.
