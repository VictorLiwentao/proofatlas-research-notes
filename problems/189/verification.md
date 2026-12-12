# Verification notes for the binary deletion channel

Wentao Li and ChatGPT (OpenAI) · December 12, 2026

[Paper](deletion.pdf) · [Tree computation](formula.py) · [Finite tests](check.py) · [Recorded run](checks.log)

## Target

The [December 5, 2026 data](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json) give this statement for `problem.capacity-of-the-binary-deletion-channel`, rank 189.

> Determine the exact average-error Shannon capacity C_del(d), in bits per input bit, of the binary deletion channel for every real d with 0<d<1. Each input bit is independently deleted with probability d; surviving bits retain their order, and neither terminal observes the deletion pattern.

The paper uses base-two logarithms and uniform messages. The target is the supremum of achievable rates with average error tending to zero. The received string includes its length. Neither the individual survivor indicators nor the boundaries between coded blocks are available to the decoder.

**Interpretation.** Equation (1.3) specifies one function by an absolutely and uniformly convergent series. All its coefficients use finite arithmetic, positive powers and logarithms of expressions determined by the channel parameter. Neither the value being sought nor an unknown input law appears on the right. Equation (1.4) gives a truncation error at every depth. The equality with the operational quantity follows from inequalities in both directions for arbitrary real parameters.

There is a substantive question about what counts as determining this capacity. The classical normalized finite-block maxima already have a computable error bound. Consequently the bare existence of a convergent series would add little. The proposed contribution is a specific calculation using a single update at each length, together with a characterization of the optimal source and a converse for atypical words. The paper gives no bounded-size formula, efficient high-precision scheme, or improvement of the best numerical bounds. The catalogue label records that distinction. It does not mean ProofAtlas or an independent reviewer has accepted the claim.

## Proof audit

### Capacity and the recursion

1. **Achievability without markers.** For a fixed block size, the decoder tries splits from a typical set of length vectors. It uses the received string alone. For the true message the actual split passes with high probability. For each wrong message and candidate split the likelihood ratio has expectation one over the independent random codeword, conditional on the observed string. The union bound pays the binomial length entropy per block. A fixed short suffix only multiplies the number of trials by a constant.
2. **Stationary maximizer.** Supplying a split gives the subadditive upper bound. Random-phase concatenations approach the supremum by paying the cost of the phase once and the split entropy per block. The normalized stationary rate is an infimum of continuous functions, so a maximizer exists and satisfies $J_j\ge jC$ at every length. This part requires no uniqueness.
3. **Normalization.** In (1.2) the two possible last bits are both included in $B_j$. The law before reweighting is the preceding normalized level times a fair bit. The factor $2Z_{j-1}$ from its output probability cancels exactly. Dropping that factor in just one place changes the series.
4. **Sign of the divergence terms.** In (2.5), substituting the updated input law gives an output divergence minus an input divergence, which is nonpositive by data processing. Substituting a stationary maximizing prefix instead makes the input divergences cancel across lengths. The extension cost sums to $N-H(X_{1:N})$, with $H(X_{1:N})\ge NC$. This yields both sides of (1.4). Only the dyadic tail bound is needed for absolute convergence.
5. **Individual levels.** A good weighted average of the levels alone would be insufficient for (1.5). A one-step bound obtained by supplying the last survival indicator limits how fast a single level can fall behind. Summing that deficit backwards gives the square bound on p. 5.

### Uniqueness and correctly decoded words

| Potential gap | Argument to check |
|---|---|
| Two distinct processes might produce the same survivor statistics. | Further independent thinning gives equality over an interval of retention probabilities. The geometric-gap power series (3.1) is analytic on the disk centered at 1 of radius 1. Evaluating the identity at 1 recovers every finite input word. |
| The contrast might require two ergodic optimizers. | The rate is affine on finite mixtures since revealing the index costs at most its entropy. Two distinct points in the compact maximizing face give two distinct extreme stationary laws by nested cylinder maximization and minimization. |
| Conditioning on a rare survivor count may destroy the ergodic argument. | Lemma 3.2 conditions only on the raw lengths. Stationarity permits extension backwards from one endpoint and forwards from the other. Almost sure convergence controls all sufficiently long prefixes simultaneously. The random truncation can then be applied without conditioning on a count. |
| Estimating a junction to sublinear error might still lose too many bits. | For every error tolerance there is a fixed distance outside which the estimator lands with probability below that tolerance for sufficiently large lengths. The conditional entropy bound is therefore little-o of log length. No mixing speed is assumed. |
| The random lengths could be counted twice. | Given the complete input, the channel ignores the segmentation. Subtracting the two entropy bounds gives (3.3). Its exact slack is $I(Y;N\mid L)+H(L\mid X,Y,N)$. The two outer count experiments are independent. Each gives at least half a log of length up to a constant, while the entire channel allows only one half-log in overhead. |
| The conclusion could concern only the constructed sequence. | Random-phase concatenation applies to every sequence approaching capacity in normalized mutual information. Conditioning on a deviation event of probability bounded below costs at most one bit in the mixture identity. This gives convergence in probability. |
| The stronger success bound might assume a particular decoder. | Theorem 4.1 groups inputs by fixed-length block type and suffix. The decoder on separated outputs first concatenates them. A smoothed comparison law gives uniformly bounded likelihood increments. Group counts grow polynomially at fixed block size. Under each common comparison law all decoding probabilities sum to at most one. |
| Received patterns have random locations and a random denominator. | Truncate the search for a pattern at a fixed number of raw sites. A binomial tail controls the missing events. A single mask change alters the count by at most twice the pattern length. Concentration for the count and length permits division since the survival probability is positive. |

### Two formulas for the loss

The conditional-entropy formula uses the first survivor **indicator** at raw position one and the raw future. The proof couples an output of fixed survivor count with a trace of fixed raw length. The entropy cost of the coupling is sublinear. In the renewal inequality on p. 9, zero survivors leave a copy of the same unknown term on the right. Moving it to the left gives the positive coefficient $1-d^m$.

At each scale in Section 6 the two traces are independent conditional on the input. Their ordered pair is equivalent to the concatenation plus the first count. The two chain rules leave exactly the dependence and hidden-boundary losses. The bound for the explicit finite mixture controls their **sum**. It does not provide a convergence rate for an individual cylinder probability.

## Sources and priority

- [Dobrushin, 1967](https://www.mathnet.ru/eng/ppi1919) established the synchronization-channel coding theorem. I checked the Math-Net record and abstract. The primary full text was inaccessible in this search. [Cheraghchi and Ribeiro, Theorem 3 and Section 4](https://arxiv.org/pdf/1910.07199v2#page=6) give the classical limit and explain why that characterization leaves an exact-expression problem.
- [Fertonani and Duman, Sections VI and VIII, especially (36)–(38)](https://arxiv.org/pdf/0810.0785) give the length-information bounds. [Kanoria and Montanari, Theorem 2.1, Lemma 2.2 and Proposition 5.6](https://arxiv.org/pdf/1104.5546) address the stationary reduction and ergodic output. The manuscript includes the needed arguments.
- [Pernice, proof of Theorem III.1 and Lemma IV.2](https://arxiv.org/pdf/2202.03633) and [Khodaiemehr and Feng, Proposition 1](https://arxiv.org/pdf/2609.24889v2) establish uniqueness at a fixed block size. That strict concavity argument does not apply directly to the stationary rate, which is affine on finite mixtures. In particular, the fixed-size optimizers need not be compatible marginals.
- [Rubinstein and Con, Section 3](https://arxiv.org/pdf/2305.07156) and [Pinto and Ribeiro, Section 2.3](https://arxiv.org/pdf/2604.05867) discuss finite computations. The single reweighting itself is the standard Blahut–Arimoto update. The growing alphabet and comparison with consistent prefixes are important to (1.4).
- [Papailiopoulos, Lemma 4.2 and Section 14.4](https://arxiv.org/pdf/2609.19412) proves monotonicity of the conditional survivor increments and gives a uniform numerical approximation. The paper explicitly distinguishes this from identifying an exact optimal process. The argument in Section 5 here additionally relates the increments to one mask bit and estimates the truncation error for the maximizing source.
- [Shamai and Verdú](https://doi.org/10.1109/18.568695) and [Polyanskiy and Verdú](https://arxiv.org/pdf/1309.0141) provide context for empirical statistics of good codes on memoryless channels. Here the raw channel loses the boundaries between successive uses and the input process is part of the conclusion.

I did not find the same growing recursion, two-junction uniqueness argument or exponential joint success statement in these sources. I also searched arXiv for combinations of deletion and synchronization channels with stationary inputs, uniqueness, optimal sources and Blahut–Arimoto. Some index searches were rate-limited. This evidence does not establish priority.

## Reproduction

Run `python3 check.py` in this folder. The [log](checks.log) was produced with Python 3.12.14 using only the standard library.

- For each of $d=1/5,1/2,4/5$, enumerate every input and every mask at lengths 1 through 7. This gives 21,844 pairs per parameter. Compare the integer embedding counts and rational channel kernels, then check the first two normalizers, the change of measure, the one-step bounds and the telescoping identity against a biased product source.
- Enumerate 16,384 triples of segmentation, six-bit input and mask per parameter. The outer lengths independently take values 1 and 2. The middle segment fills the remaining positions. Its bit bias is opposite to that of the outer segments. Verify both slack terms in the junction calculation. This toy experiment tests the entropy accounting only.
- Use a stationary random phase of the periodic word 001. Sum geometric waiting times modulo three exactly and check the conditional-entropy increments through eight survivors. This source is a test case with zero information rate.
- Enumerate the stationary mixture through depth four, verify both merge costs at scales one and two, and check the explicit first-scale formulas. Test short-window count bounds and single-mask perturbations for four patterns on every six-bit input.

The tests use exact integer or rational probabilities where indicated. Logarithms and the tree update use binary64 arithmetic with absolute comparison tolerance $10^{-11}$. They cannot test the infinite limits, exhaust real channel parameters, verify the converse for all codes or establish priority. There is no formal proof in Lean.

Run `./build.sh` to rebuild the PDF. The local build used pdfTeX 1.40.26 and a fixed source timestamp. Two successive builds produced identical bytes. The [hash manifest](SHA256SUMS) covers the submitted files. TeX version changes can affect the binary PDF.
