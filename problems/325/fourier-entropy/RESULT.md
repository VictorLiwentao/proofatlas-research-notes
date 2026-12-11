# How much of a Fourier sample is explained by its first coordinate?

The Friedgut–Kalai conjecture asks whether every Boolean sign on the uniform cube satisfies \(H(\mu)\le C I\), where \(\mu_S=\hat f(S)^2\) and \(I=\sum_S |S|\mu_S\). We bound the entropy of the first coordinate of a randomly ordered spectral sample. We then construct exact dyadic candidate spectra showing why even simultaneous scalar bounds on all the ordinary coordinate derivatives leave a joint obstruction. The candidates do not come from Boolean signs. The full conjecture remains open here.

## The first coordinate costs at most a constant times the total influence

Draw \(S\sim\mu\). If it is empty, output a distinguished symbol. Otherwise output one uniformly random element. Let \(q_i\) be the resulting mass at coordinate \(i\), \(p_i=\Pr(i\in S)\), and \(v=\Pr(S\ne\varnothing)\). Then
\[
 H(\text{output})\le (3+1/e) I/\ln 2 .
\]
To see this, write \(D_i f\) for the half-difference in variable \(i\). Its values belong to \(\{0,1,-1\}\), with nonzero probability \(p_i\). Integrate the ordinary cube noise operator to obtain
\[
 q_i=\sum_{S\ni i}\frac{\mu_S}{|S|}=\int_0^1\|T_{\sqrt t}D_i f\|_2^2\,dt
 \le \int_0^1 p_i^{2/(1+t)}\,dt\le \frac{2p_i}{\ln(1/p_i)}.
\]
The first inequality is Bonami–Beckner hypercontractivity. The second uses \((1-t)/(1+t)\ge(1-t)/2\). Also \(q_i\le p_i\). For nonzero masses,
\[
 q_i\ln(1/q_i)=q_i\ln(1/p_i)+p_i(q_i/p_i)\ln(p_i/q_i)\le (2+1/e)p_i .
\]
The endpoints follow by continuity or directly. The empty symbol contributes at most \(v\le I\) nats. This is a consequence of the classical hypercontractive argument behind Talagrand's variance inequality; no priority is claimed.

## What a recursion would still have to prove

For each set \(A\) of size \(r\), put
\[
 u_A=\sum_{S\supseteq A}\frac{\mu_S}{\binom{|S|}{r}} .
\]
This is the probability that a uniform ordering of the sample reaches size \(r\) with underlying prefix \(A\). The mass stopping there is \(\mu_A\). The mass through the edge from \(A\) to \(A+i\) is \(u_{A+i}/(r+1)\), by exchangeability of the order. Telescoping the logarithm of the ratio from \(u_\varnothing=1\) to the final \(\mu_S\) gives the exact identity
\[
 H(\mu)=\sum_A\mu_A\log_2\frac{u_A}{\mu_A}
 +\sum_A\sum_{i\notin A}\frac{u_{A+i}}{|A|+1}\log_2\frac{u_A}{u_{A+i}} .
\]
Zero-flow terms are omitted. The first sum is at most \(I/\ln2\), since \(\sum_A(u_A-\mu_A)=I\) and \(\ln z\le z-1\). The outgoing term at the empty prefix is bounded by the first-coordinate argument. The remaining terms can have either sign. Bounding their total is the open step in this approach.

## A distribution that passes all the scalar derivative tests below

For nonempty \(A\) of size \(r\), define
\[
 G_A(t)=\sum_{S\supseteq A}\mu_S t^{|S|-r},\qquad \gamma_A=G_A(1).
\]
On every Boolean sign, \(D_Af\) has values on the lattice \(2^{1-r}\mathbb Z\). By hypercontractivity, for \(0\le t\le1\),
\[
 G_A(t)\le \gamma_A\min\{1,(4^{r-1}\gamma_A)^{(1-t)/(1+t)}\}. \tag{1}
\]
Indeed, for \(p=1+t\le2\), \(\mathbb E|D_A f|^p\le(2^{1-r})^{p-2}\gamma_A\). The bound \(G_A(t)\le\gamma_A\) holds separately. We show that (1), imposed simultaneously for every coordinate subset and every noise parameter, still permits unbounded entropy divided by mean weight. The same example passes the scalar affine-coset variance tests in the preceding report.

**Construction.** Take sufficiently large \(n=4^k\) and \(d=8k\). Set \(h=\lfloor\tfrac12\log_2\binom nd\rfloor\), and choose \(L\) of size \(4^h\) inside the weight-\(d\) level. Identify \(L\) with \(\mathbb F_2^{2h}\). Let \(w_{ji}\) for \(1\le j\le k,1\le i\le3\) be distinct nonconstant normalized Walsh characters on \(L\), extended by zero elsewhere. Their nonzero entries have magnitude \(2^{-h}\). Let \(v\) be the unit constant vector on the full frequency cube and form
\[
 z=2^{-k}v+\sum_{j=1}^k2^{-j}\sum_{i=1}^3w_{ji},\qquad \nu_S=z_S^2 .
\]
The displayed vectors are orthonormal, and \(4^{-k}+3\sum_{j=1}^k4^{-j}=1\). Thus \(\nu\) is a probability law. Outside \(L\), \(z_S=b=2^{-k-n/2}\). Inside, the correction to \(b\) is a multiple of \(2^{-h-k}\ge2b\), since \(h=O((\log n)^2)\). Hence \(|z_S|\ge b\) everywhere, and \(\max |z_S|\le 4/\sqrt{|L|}\le 1/(4n)\) for all sufficiently large \(n\). All amplitudes are multiples of the ambient Boolean Fourier grid \(2^{1-n}\). The law has a uniform floor of total mass \(\epsilon=2^n b^2=1/n\); every bit of extra mass is on level \(d\). In particular
\[
 \mathbb E_\nu |S|=d(1-1/n)+1/2,\qquad
 H(\nu)\ge\log_2\binom nd-6\ge d\log_2(n/d)-6 .
\]

**Verification of (1).** All terms in \(\nu\) beyond the floor are nonnegative. For each \(A\) let \(a\) denote the extra mass on its supersets and \(b_A=2^{-r}/n\) the floor mass there. Then
\[
 G_A(t)=a t^{d-r}+b_A((1+t)/2)^{n-r},\qquad \gamma_A=a+b_A .
\]
The first term is omitted if \(r>d\). If \(4^{r-1}\gamma_A\ge1\), (1) is automatic. Otherwise \(r<2+\log_2 n\) and \(J=\ln(1/(4^{r-1}\gamma_A))\le\ln(2n)\). Both \(d-r\) and \((n-r)/2\) exceed \(J\) for large \(n\). The inequalities \(-\ln t\ge1-t\) and \(-\ln((1+t)/2)\ge(1-t)/2\) show that each power in the formula for \(G_A(t)\) is at most \(\exp[-J(1-t)/(1+t)]\), with endpoints by continuity.

**Affine-coset test.** For a coset \(C\ni s\) of codimension \(c\ge1\), a Boolean spectrum must have \(\mu(C)\ge z_s^2+u(\Delta-u)\), where \(\Delta=2^{1-c}\) and \(u=|z_s|\bmod\Delta\). Restricting to a primal affine \(c\)-cube produces a variable on that lattice with mean \(z_s\) after modulation and second moment \(\mu(C)\). The bound is the minimum second moment of a lattice variable with this mean. For our candidates, on nonsingleton cosets the floor outside \(s\) contributes at least \(2^{-c}/(2n)\ge\Delta |z_s|\); for singletons \(u=0\). Thus all these necessary inequalities hold as well.

**Why these spectra cannot be counterexamples.** Kelman, Kindler, Lifshitz, Minzer and Safra, Theorem 1.3, bound Boolean Fourier entropy by a universal multiple of \(I+\sum_S |S|\log_2(|S|+1)\mu_S\). In the sign convention this follows by applying their indicator-function statement to the rarer sign and rescaling the nonconstant coefficients; the empty-term contribution is at most \(I/\ln 2\). For the candidate the right side is \(O(d\log(d+1)+\log n)\), due to its single extra level and uniform floor. This contradicts the lower bound \(\Omega(d\log(n/d))\) for large \(n\). No choice of signs can realize these amplitudes. A proof using coordinate derivatives has to exploit more than the separate inequalities (1) and the stated affine-coset bounds. [Kelman et al., Theorem 1.3](https://arxiv.org/abs/1911.10579) · [Recent FEI framework and references](https://arxiv.org/abs/2606.00246)
