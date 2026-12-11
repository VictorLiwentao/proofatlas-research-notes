---
title: "The leading temporal Fourier cascade for the De Gregorio equation"
subtitle: "Testing a blowup mechanism for ProofAtlas problem 499"
date: "December 11, 2026"
geometry: margin=1in
---

The question asks whether every smooth real periodic initial vorticity for $\omega_t=u_x\omega-u\omega_x$, $u_x=H\omega$, stays smooth for all real time. We choose the zero-mean velocity on the circle of length $2\pi$ and the Hilbert multiplier $-i\operatorname{sgn}(k)$.

**Proposition.** Suppose the real initial vorticity is a trigonometric polynomial containing at least two positive Fourier frequencies. Let $b>c>0$ be its two largest positive frequencies, and write $a_b,a_c$ for their Fourier coefficients. For $j\ge1$ the highest frequency in the $j$th time derivative at time zero is exactly $jb+c$. If $L_j$ is its coefficient and $L_0=a_c$, then
$$
 L_j=i a_b\frac{((j-2)b+c)^2}{b((j-1)b+c)}L_{j-1}.
$$
In particular the $L^2$-valued time Taylor series at zero has radius at most $1/|a_b|$. This bound is finite even for strictly positive initial data with global smooth solutions.

**Proof.** For $p>0$, $\widehat u(p)=-\widehat\omega(p)/p$. Two distinct positive frequencies $p,q$ contribute to the coefficient at $p+q$ of the quadratic right-hand side the product of their coefficients times
$$
 i\big((q-p)/p+(p-q)/q\big)=i(q-p)^2/(pq).
$$
The self-interaction of a single Fourier frequency vanishes.

Repeated differentiation of the quadratic equation expresses each term of the $j$th derivative as a binary tree with $j+1$ initial frequencies at its leaves and frequency addition at each vertex. Any term with only $b$ leaves vanishes at a bottom pair. All others have total frequency at most $jb+c$. Equality requires exactly one $c$ and $j$ copies of $b$. In a nonzero tree contributing there, every subtree containing only $b$ leaves must be a single leaf. Thus for $j\ge2$ the root joins a constant-in-time order-zero factor at frequency $b$ to the derivative of order $j-1$ at frequency $(j-1)b+c$. The two end terms of the Leibniz sum have coefficient one. For $j=1$ the two frequencies are just $b,c$. Combining the two orders gives the displayed recurrence. Its factors are nonzero because $0<c<b$.

The ratio $|L_j/j!|/|L_{j-1}/(j-1)!|$ tends to $|a_b|$. With normalized Lebesgue measure the $L^2$ norm of each derivative is at least the magnitude of any one Fourier coefficient, proving the radius bound by the root test. This argument uses the jets at zero, so no advance assumption of time analyticity is required.

**A global solution with finite Taylor radius.** For example take $\omega_0(x)=3+\cos x+\cos 2x$. The proposition gives radius at most $2$. Yet this solution is smooth for every real time by the fixed-sign global regularity theorem of Lei, Liu and Ren. To see the a priori control, positivity persists along characteristics during smooth existence, the spatial mean stays constant by skew-adjointness of $H$, and
$$
\frac{d}{dt}\int\frac{\omega_x^2}{\omega}\,dx
=2\int\omega_x H\omega_x\,dx=0.
$$
Indeed the material derivative of $\omega_x$ equals $\omega u_{xx}$, and the term from the transported integration measure cancels the derivative of the denominator. This bounds $\sqrt\omega$ in $H^1$, and hence in $L^\infty$. Then $\omega_x$ stays bounded in $L^2$, and $H\omega$ stays bounded in $H^1$ and in $L^\infty$. This is the control used by the continuation criterion. Adding the constant to the data cannot affect the highest jet coefficient, but it places the example within the global theorem. A real singularity therefore cannot be inferred from this cascade alone.

**The open step.** For sign-changing data the same highest-frequency recurrence holds; the positive coercive integral above need no longer be finite. Establishing that some sign-changing data become singular on the real axis, or controlling all such data globally, is the part needed for problem 499.

**Sources.** Lei, Liu and Ren, “On the Constantin–Lax–Majda model with convection,” Communications in Mathematical Physics 375 (2020), establishes the fixed-sign result used here. Jiajie Chen, [On the regularity of the De Gregorio model for the 3D Euler equations](https://arxiv.org/abs/2107.04777), discusses the periodic problem and proves further results under symmetry and sign conditions. The [ProofAtlas list](https://www.proofatlas.ai/open-problems/) gives the all-smooth-data question. Priority of the Fourier-jet observation has not been determined.
