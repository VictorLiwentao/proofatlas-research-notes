"""Finite coefficient rules of the moment series. Uses SymPy for exact polynomials.

The actual levels are too large to expand. The helpers are separated so they can
also be run on smaller examples. No floating point values enter the arithmetic.
"""
from collections import Counter
from itertools import permutations, product
from math import comb, prod
from sympy import Integer, Poly, QQ, Rational as Q, integer_nthroot, symbols


def profile(n):
    """Mean ordered sample (1.1), using rational univariate antiderivatives."""
    t = symbols("t")
    unit = Poly(1, t, domain=QQ)
    cdf = Poly((1-t*t)**n, t, domain=QQ).integrate()
    cdf = cdf.mul_ground(1/cdf.eval(1))
    total = 0
    entries = []
    for j in range(n):
        term = cdf**j * (unit-cdf)**(n-j) * comb(n, j)
        total += term.integrate().eval(1)
        entries.append(total)
    return tuple(entries)


def signed_orbit(w):
    """One-line signed actions (g w)_i = sign(g_i) w_{|g_i|}."""
    n = len(w)
    group = [tuple(i*s for i,s in zip(p, sig))
             for p in permutations(range(1,n+1))
             for sig in product((1,-1), repeat=n)]
    loc = {g:j for j,g in enumerate(group)}
    def apply(g, x):
        return tuple(x[i-1] if i > 0 else -x[-i-1] for i in g)
    mul = [[loc[apply(g,h)] for h in group] for g in group]
    pts = [apply(g,w) for g in group]
    scale = sum(x*x for x in w)
    c = [sum(x*y for x,y in zip(w,v))/scale for v in pts]
    return mul, pts, c


def counts(mul):
    """Distribution of d*b by multiplicity. Independent uniform signs."""
    d = len(mul)
    signs = tuple(product((1,-1), repeat=d))
    cols = tuple(zip(*mul))
    out = Counter()
    for f in signs:
        for h in signs:
            out[tuple(sum(s*h[j] for s,j in zip(f,col))
                      for col in cols)] += 1
    return out


def polynomial(dist, r):
    """Construct (1.3) including the group and sign-pair normalization."""
    d = len(next(iter(dist)))
    z = symbols(f'z0:{d}')
    P = Poly(0,*z,domain=QQ)
    for b,count in dist.items():
        term = Poly(sum(u*x for u,x in zip(b,z)), *z,domain=QQ)
        P += count*(term**r)
    return P.mul_ground(Q(1,sum(dist.values())*d**r))


def sphere(pol):
    """Uniform spherical moment contraction (4.1), including mixed degrees."""
    d = len(pol.gens)
    fac = [1]
    den = [1]
    val = Integer(0)
    for a,coef in pol.terms():
        if any(j % 2 for j in a):
            continue
        k = sum(a)//2
        while len(fac) <= k:
            fac.append(fac[-1]*(2*len(fac)-1))
            den.append(den[-1]*(d+2*(len(den)-1)))
        val += coef * Q(prod(fac[j//2] for j in a),den[k])
    return val


def finite(P, c, length):
    """Return B1, B2 and the rational matrix kernel a* from (4.2)-(4.3)."""
    z, r, d = P.gens, P.total_degree(), len(P.gens)
    assert d == len(c) and r > d and d % 2 == r % 2 == 0 and length >= 1
    one = Poly(1,*z,domain=QQ)
    M = d**(r//2)
    step = one-P.mul_ground(Q(1,M))
    power = one
    W = one
    for _ in range(1,length):
        power *= step
        W += power
    W = W.mul_ground(Q(1,M))
    dot = Poly(sum(x*y for x,y in zip(z,c)),*z,domain=QQ)
    B1 = sphere(dot**(r-d)*W)
    weight = dot**(2*r-d-1)*W**2
    B2 = sphere(dot*weight)
    a = tuple(sphere(Poly(x,*z,domain=QQ)*weight)/B2 for x in z)
    return B1,B2,a


def rounded(n,d,r,B1,B2):
    """Integer root rule for q_n."""
    value = n**r * B2/(2**(2*d)*B1)
    return Q(integer_nthroot(int(value.p//value.q),r)[0],n)


def level(n):
    """Formal finite rule. Even n=2 is far beyond feasible expansion."""
    if n < 16:
        raise ValueError("the series starts at 16")
    table,_,c = signed_orbit(profile(n))
    d = len(table)
    r = 2*n*d
    B1,B2,a = finite(polynomial(counts(table),r),c,n*d**r)
    return rounded(n,d,r,B1,B2),a
