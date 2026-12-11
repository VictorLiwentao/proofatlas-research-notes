---
title: "Comparing runs in monadic one-relation monoids"
date: "11 December 2026"
geometry: margin=1in
fontsize: 11pt
---

ProofAtlas #282 asks for a decision procedure for word equality for arbitrary one-relation monoids, or an example with undecidable word problem. We study a family in the right-cancellative monadic case. The decision procedure below applies to relations with arbitrarily many runs, under a finite condition on their order. It does not settle the unrestricted problem. Priority for this criterion has not been established.

## The comparison in run lengths

Write the relation as
$$
 a=W=a b^{r_1} a b^{r_2}\cdots a b^{r_m} a b^t,
 \qquad m\ge1,\quad r_i\ge0,\quad t\ge1.
$$
Put $R=(r_1,\ldots,r_m)$ and $c=r_m$. A word is a leading string of $b$'s followed by a sequence of tokens $x$, each standing for $a b^x$. The leading string is invariant. After comparing it, all that remains is equality of two token lists. Expansion at a token has the particularly simple form
$$x\ \longrightarrow\ R\,(x+t).$$

Here and below the tops of lists are on the right. If two lists end in $x,y$, compare them as follows. Different residues modulo $t$ mean inequality. Otherwise remove both last tokens, and append $|x-y|/t$ whole copies of $R$ to the side which had the smaller token. Identical last tokens just cancel. Two empty lists agree, and exactly one empty list means inequality. Without further information this procedure can run forever. This is a batched form of the right-to-left Adian–Guba comparison [1, §6.4].

**Why a positive instance terminates.** Two equivalent words have a common expansion. Expansions of the same word are represented by finite ordered forests; two such forests refine to the forest obtained by taking the union of their expanded nodes. This joins any finite zigzag of expansions and contractions. In the descendants of a last token $x$, the final run has length $x+dt$ for a nonnegative integer $d$, since each expansion on the rightmost lineage adds $t$. Thus a common expansion requires matching residues. If $x<y$, its forest on the $x$ side must expand the rightmost lineage at least $(y-x)/t$ times. These expansions can be performed first.

After aligning the final tokens to $y$, the suffix descending from that last token can be identified uniquely in any common expansion. Ignore the final $b^y$ and parse the descendants of one $a$ backwards. An initial $a$ in the backwards reading is a leaf. An initial $b$ requires an internal node: consume $b^t$, parse its $m+1$ children recursively with the prescribed intervening $b$ runs in reverse order, and stop. These two cases have different first letters, so two successful parses starting at the same place finish at the same place, even with more input following. Removing the common suffix gives a common expansion of the remaining lists. Conversely, a common expansion of those lists extends to one of the aligned words. An unequal compatible comparison consumes at least one expansion from any witness chosen in this way. Equal comparisons decrease the list length whenever no witness expansions are consumed. This proves positive termination and justifies using a forced infinite comparison to certify inequality.

## A finite test for collisions between generated blocks

For each $1\le j<m$ compare a whole block $R$ with its nonempty proper prefix $R_{1:j}$ at the tops of two lists, allowing arbitrary older tokens on either side. Cancel their longest common suffix.

* If the prefix is exhausted, record an escape. The older tokens might matter.
* If the newly exposed tokens have different residues modulo $t$, record failure.
* Otherwise the two exposed tokens differ by a positive multiple of $t$. The smaller side gets at least one fresh whole $R$. Look at the portion still left of the block on the **larger** side. It is a proper prefix of $R$ of some length $i$. For $i=0$ record an escape; otherwise draw an arrow $j\to i$.

This is a finite directed graph with at most $m-1$ states, each with one outcome. A state reaching failure, or entering a directed cycle, certifies inequality for **all** older contexts. Each arrow entails at least one forced expansion, so a cycle would consume arbitrarily many expansions from any finite equality witness. The test makes no claim for states reaching an escape.

**Decision theorem.** If no state reaches an escape, the word problem is decidable in linear time in the two input word lengths for each fixed relation. In particular this holds whenever $m\ge2$ and the last entry of $R$ is strictly greater than every earlier entry. For this latter case, each prefix ends in a smaller token than $c$. The comparison fails on residues or leads to state $m-1$. From there it fails or loops.

**Algorithm and running time.** Tag each token as original or as part of a particular generated copy of $R$. Between principal comparisons keep generated tokens on at most one side. A principal comparison therefore consumes at least one original token. If it creates generated tokens on both sides, the side just starting to carry generated tokens holds only freshly pushed whole blocks above its original input. Cancel opposing whole blocks while available. If generated tokens still remain on both sides, a fresh whole block faces a proper prefix of an older block; reject by the test. Otherwise resume principal comparisons.

There are at most as many principal comparisons as original tokens. If $M=\max r_i$, the sum of the absolute differences in them is at most the total number of input $b$'s plus $M$ times the number of original tokens: each consumed original run size is charged once and any opposing generated token has value at most $M$. Thus the total number of tokens ever pushed is linear in ordinary input length for fixed $R,t$. Popping them explicitly, including the whole-block cancellations, has the same bound on a word RAM. The finite test depends only on the presentation.

There is a second simple sufficient criterion: if two entries of $R$ that agree modulo $t$ always agree as integers, then a comparison between two generated tokens either cancels or fails. Each push consumes an original token, and the same linear bound follows without the prefix test. This includes $m=1$.

## Consequence for Guba's right-divisibility question

Guba asked, in the reversed convention, whether there is a monoid $aUb=a$ and a fixed word $w$ which is right divisible by $a^k$ for **every** $k$. Suppose the no-escape condition holds, $m\ge2$, and $c>0$. Then
$$ w=z a^k\quad\Longrightarrow\quad k\le \#_a(w).$$
In particular the strictly largest final entry family above cannot witness such divisibility.

More generally the same bound holds on the number of tokens of any right divisor whose tokens all have value strictly below $c$ and whose leading string of $b$'s is empty. In $w=zv$, mark the original tokens of this divisor $v$ at the top of the target list. Consider the first comparison in which a marked token faces generated material on the $w$ side. At the beginning there is none. While the target has generated material, the invariant requires the $w$ side to have only original tokens at each principal comparison. A push onto the $w$ side against a generated target token therefore adds only whole blocks above original input; if normalization exposes a marked target token and leaves generated material on the $w$ side, its top is a whole block. A push onto the $w$ side against an earlier marked token likewise leaves a whole block on top. All other principal comparisons can only remove a token from the $w$ side or leave generated material on the target side. Consequently the first such exposure faces a whole block on the $w$ side. Its last token $c$ strictly exceeds the marked token. This either fails on residues or puts a fresh whole block against the nonempty prefix of length $m-1$ on the $w$ side, which also fails. Hence every marked token in a successful run consumes a distinct original token from $w$. Taking $v=a^k$ proves the assertion.

For example $R=(6,0,1,0,2,7)$, $t=1$ satisfies the strict-maximum hypothesis despite having a nontrivial overlap: $ab$ is both a prefix and a suffix of $W$. A simple prefix-height bound does not apply here. With $h(a)=17$, $h(b)=-6$ the relation preserves height but the prefix $ab^6$ has negative height. This example illustrates the order condition; it is not a separate resolution of a listed conjecture.

## Where the method stops

Guba's example $aabbaab=a$ has $R=(0,2,0)$ and $t=1$. Its one-token prefix is also a suffix, and the distinct generated values $0$ and $2$ agree modulo $t$. Both decision criteria therefore miss it. This example is covered by earlier relative-length results; what it defeats is this test. The survey gives an explicit infinite comparison for unequal words in it. Escaping a collision can expose older partially consumed blocks. A general solution would have to control such interactions, or supply a different decision method; even the entire monadic case is only part of #282.

### A finite presentation for the remaining comparisons

Let $S$ be the set of entries of $R$ and consider the submonoid generated by the tokens $g_x=a b^x$ for $x\in S$. It has the finite presentation on these generators with relations
$$g_x=R^{(y-x)/t}g_y \qquad (x<y,\ x,y\in S,\ x\equiv y\pmod t),$$
where here $R$ denotes the word in the $g_{r_i}$. Each relation holds by iterated expansion. Conversely for two equal words on these tokens, the comparison terminates successfully and all tokens encountered stay in $S$. Reading the successful steps backwards proves equality in the displayed presentation: append the common canceled token to the equality already proved for the residuals, then use the indicated relation. This proves the presentation without assuming cancellation in a new quotient.

For each residue class $j$ occurring in $S$, take its largest value $M_j$ and put $h_j=g_{M_j}$. Adjoining $D=R$ and eliminating the other generators gives a presentation on $D$ and the $h_j$ with just one relation
$$D=\prod_{i=1}^{m} D^{(M_{j_i}-r_i)/t}h_{j_i},\qquad j_i=r_i\bmod t.$$
Indeed each eliminated generator is a power of $D$ times its representative, and substituting these formulas makes every pair relation redundant. This also applies when all exponents are zero.

An oracle for **right divisibility** in this latter monoid suffices for the original word problem. Do the principal comparisons as before. Whenever both lists contain generated suffixes, ask whether either generated suffix is a right divisor of the other in the submonoid. If they are comparable, the ordinary comparison of these suffixes must expose one older context in finite time: a witness for comparability gives an equality with a left multiplier, whose positive comparison terminates. Simulate until one suffix empties. Conversely any such exit gives a comparability witness on $S$, by reversing the steps and appending the common canceled tokens. If the suffixes are incomparable, the computation must instead fail or run forever before reaching an older context, so reject. Each subsequent principal comparison again consumes an original token. This reasoning uses the special determinism of the run comparison; comparability in an arbitrary submonoid would not suffice.

The transformation need not decrease the presentation. For $aabbaab=a$ the entries $(0,2,0)$ become exponents $(2,0,2)$, giving $D=D^2hhD^2h$, exactly the starting equation after renaming. Thus the transfer gives no general terminating induction. Guba's earlier reduction, formulated for a different membership problem, is described in [1, §6.3].

The method is compatible with older results, including the finite rewriting systems reported for monadic relators of relative length at most six and Watier's condition on an extremal run. A 2026 paper proves undecidability of solving equations with unknowns in certain one-relation monoids; that result does not establish undecidability of equality for two given words.

1. C.-F. Nyberg-Brodda, *The Word Problem for One-relation Monoids: A Survey*, in particular §§4.3, 6.1, 6.4 for earlier algorithms, covered classes, and Guba's question. [Survey](https://arxiv.org/abs/2105.02853).
2. C.-F. Nyberg-Brodda, *On the Dehn functions of a class of monadic one-relation monoids* (see the paper for the exact family and lower bounds). [Preprint](https://arxiv.org/abs/2210.16123).
3. *Undecidability of the Diophantine problem for one-relator groups and one-relation monoids* (2026). [Preprint](https://arxiv.org/abs/2608.01983).
