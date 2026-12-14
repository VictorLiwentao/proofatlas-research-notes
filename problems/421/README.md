# A combinatorial interpretation of Kazhdan–Lusztig polynomials

**Candidate proof** · Algebraic combinatorics

[Research folder](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/kazhdan-lusztig-polynomials) · [Paper (PDF)](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/kazhdan-lusztig-polynomials/masks.pdf) · [Verification notes](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/kazhdan-lusztig-polynomials/verification.md) · [Brenti’s original question](https://www.samuelfhopkins.com/OPAC/files/proceedings/brenti.pdf#page=5)

Francesco Brenti asks for a combinatorial rule that gives the coefficients of Kazhdan–Lusztig polynomials without recursion. The [research draft in Wentao Li’s mathematics repository](https://github.com/VictorLiwentao/math/tree/main/docs/research-notes/kazhdan-lusztig-polynomials) proposes a rule for every Coxeter system. Each selected mask counts once. The selection test uses cancellation among matchings.

## Earlier work and comparison

Adam Henriksson’s [trace-pairing draft](https://doi.org/10.5281/zenodo.24963200) and [colouring rule](https://doi.org/10.5281/zenodo.24988323) appeared on December 8, before our December 11 manuscript. Both give earlier proposals for the general mask question.

In the characteristic-zero comparison, a single application of the generic endomorphism gives the same ranks as the powered test. The two rules select the same masks **when the ordering is the same**. Grouping positions by generator can change which masks are selected. [Corollary 6](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/kazhdan-lusztig-polynomials/masks.pdf#page=8) · [Comparison checks](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/kazhdan-lusztig-polynomials/checks/powers.txt)

## Original experiment

For the reduced word `12321` of the permutation `4231`, two masks reach the identity with one down step. The proposed rule selects `10001` and discards `01010`, giving $P_{e,4231}(q)=1+q$. The [original experiment](masks.py) shows why counting both would overcount. The [standalone checker](https://github.com/VictorLiwentao/math/blob/main/docs/research-notes/kazhdan-lusztig-polynomials/checks/certificate.py) verifies the selection in this example.

[December 11 draft and test files](notes/)

## Further work

[Canonical light leaves](canonical-leaves/) studies a separate basis-selection question of Libedinsky and Williamson. Its [source review](canonical-leaves/verification.md#priority-and-interpretation) records earlier work by Henriksson on the broader counting question. See the [original review](../../reviews/dec11.md) for the mask construction.

[Return to the problem index](../../README.md)
