"""Exact checks of the two-dimensional orbit and a toy reciprocal moment calculation."""
from itertools import product
from math import factorial
from sympy import Rational as Q, Poly, Matrix, symbols, diff, sqrt, pi, simplify
from formula import profile, signed_orbit, counts, polynomial, sphere, finite, rounded


def orbit():
    w = profile(2)
    assert w == (Q(355,1848),Q(100,231))
    table,V,c = signed_orbit(w)
    d = len(table)
    assert d == 8
    # Matrix of right quotients and independent Euclidean Gram calculation.
    gram = Matrix(V)*Matrix(V).T/sum(x*x for x in w)
    assert all(gram[g,table[g][k]] == c[k] for g in range(d) for k in range(d))
    dist = counts(table)
    assert sum(dist.values()) == 2**(2*d)
    # Verify the covariance, including off-diagonals and all 65,536 sign pairs.
    for k,l in product(range(d), repeat=2):
        total = sum(x[k]*x[l]*f for x,f in dist.items())
        assert total == (d*2**(2*d) if k==l else 0)
    # A direct CHSH witness on a 2-by-2 submatrix and its translation average.
    a,b = w[1],w[0]
    indices = [V.index(v) for v in [(a,b),(b,-a),(a,-b),(b,a)]]
    cert = [0]*d
    for i,j in product(range(2),repeat=2):
        cert[table[indices[i]].index(indices[j+2])] += 1-2*i*j
    R = Q(43279,30641)
    assert max(abs(sum(x*y for x,y in zip(v,cert))) for v in dist)==2*d
    assert sum(x*y for x,y in zip(c,cert)) == 2*R
    p = (a*a-b*b)/(a*a+b*b)
    q = 2*a*b/(a*a+b*b)
    # An explicit sign mixture for all entries of the matching Gram matrix.
    S = Matrix.zeros(4,4)
    mass = 0
    for i,j,s in product((-1,1),repeat=3):
        for (k,l),weight in [((i,-j),p/R),((j,i),q/R)]:
            prob = weight*(1+s/R)/8
            assert prob >= 0
            mass += prob
            S += prob*Matrix([i,j,s*k,s*l])*Matrix([s*i,s*j,k,l]).T
    assert mass == 1 and S*R == gram.extract(indices,indices)
    print("n=2 profile",w,"| orbit",d,"| sign pairs",sum(dist.values()))
    print("Translation, covariance, sign mixture and sharp orbit value",R,"passed")
    for n in (3,4,5,8,16):
        w = profile(n)
        # Sum of expected order statistics = n times the one-point mean.
        mean = Q(factorial(2*n+1),4**n*factorial(n)**2*2*(n+1))
        assert sum(w) == n*mean and 0<w[0] and w[-1]<1
        assert all(x<y for x,y in zip(w,w[1:]))
    print("Exact rational profiles for n=3,4,5,8,16 passed")


def toy():
    # This is a separate group of order two, not a term of (4.5).
    mul = [[0,1],[1,0]]
    hist = counts(mul)
    r = 4
    P = polynomial(hist,r)
    x,y = P.gens
    assert P == Poly((x**4+6*x**2*y**2+y**4)/2,x,y,domain='QQ')
    assert sphere(Poly((x*x+y*y)**9,x,y))==1
    assert sphere(Poly(x**6*y**2,x,y))==Q(5,128)
    # Independent affine slice computation:
    # integral dy/(y^4+6y^2+b) = pi b^(-3/4)/sqrt(2+6/sqrt(b)).
    b = symbols('b',positive=True)
    f = pi*b**(-Q(3,4))/sqrt(2+6/sqrt(b))
    I = 2*f.subs(b,1)
    J = -4*diff(f,b).subs(b,1)
    assert simplify(J/I)==Q(9,8)
    # Euler boundary factor and normal derivative of P at x=1.
    # int y^2/P^2 = -4 d/da int (y^4+a y^2+1)^(-1) at a=6.
    a = symbols('a',positive=True)
    K = -4*diff(pi/sqrt(2+a),a).subs(a,6)
    assert simplify(2*J + 6*K - 3*I)==0
    for c in [(1,0),(1,Q(3,5))]:
        A,B,v = finite(P,c,32)
        assert A>0 and B>0 and sum(i*j for i,j in zip(c,v))==1
        assert P.eval(dict(zip((x,y),v))) <= A/B
        assert max(abs(sum(i*j for i,j in zip(z,v))/2)**r for z in hist) <= 16*A/B
        t = rounded(128,2,r,A,B)
        assert t**r <= B/(16*A)<(t+Q(1,128))**r
        if c[1]==0:
            assert v == (1,0)
            eps = (1-Q(1,16))**32
            assert (1-eps)**2*Q(9,8) <= B/A <= Q(9,8)/(1-eps)
            assert (1-eps)*I/pi <= A <= I/pi and (1-eps)**2*J/pi <= B <= J/pi
        print("Toy C2 | c =",c,"| degree",r,"| 32 summands | normalization and bounds passed")
    print("Toy reciprocal integrals J/I = 9/8 and boundary factor 3 passed")


if __name__ == "__main__":
    orbit()
    toy()
    print("Component tests only. No full coefficient at n >= 16 was expanded.")
