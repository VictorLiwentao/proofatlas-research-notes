"""Exact checks of the curvature and the full first matrix, with SymPy.
The script also checks an exact negative-constant interpolation example.
"""
import itertools
from functools import cache
import sympy as s
from sympy import S
from collections import defaultdict

xyz = x,y,z = s.symbols("x y z")
vars5 = a,b,c,d,e = s.symbols("a b c d e")
A = [S.One,*vars5]
zero=(0,)*5

@cache
def sphere_monomial(ix):
    if any(k%2 for k in ix): return S.Zero
    return s.prod(s.factorial2(k-1) for k in ix)/s.factorial2(sum(ix)+1)

def integral(poly):
    return s.expand(sum(val*sphere_monomial(idx)
                        for idx,val in s.Poly(poly,*xyz).terms()))

# Orthogonal rational basis by total degree on the sphere, z exponent 0 or 1.
# Orthogonality to all smaller degrees gives the harmonic subspace.
Y,N,L=[],[],[]
for l in range(5):
    for k in range(min(1,l)+1):
        for j in range(l-k+1):
            f=x**(l-j-k)*y**j*z**k
            for g,q in zip(Y,N):
                f=s.expand(f-g*integral(g*f)/q)
            Y.append(f)
            N.append(integral(f*f))
            L.append(l*(l+1))
assert Y[:4]==[1,x,y,z] and len(Y)==25 and all(q>0 for q in N)
assert all(integral(g*f)==0 for i,g in enumerate(Y) for f in Y[:i])

@cache
def triple(i,j,k):
    return integral(Y[i]*Y[j]*Y[k])

def gaunt(i,j,k):
    return triple(*sorted((i,j,k)))

# Values stored as coefficients on the orthogonal basis Y_i (squared norm N_i).
W = [b,c/s.sqrt(3),d/s.sqrt(3),e/s.sqrt(3)]
V = [s.expand((a**2 if i==0 else S.Zero)
     +sum(W[p]*W[q]*gaunt(i,p,q)/N[i] for p,q in itertools.product(range(4),repeat=2)))
     for i in range(9)]
R = [s.expand(sum((1+S(L[i])/2-L[p]-L[q])*V[p]*V[q]*gaunt(i,p,q)/N[i]
                    for p,q in itertools.product(range(9),repeat=2))) for i in range(25)]

# Independent intrinsic derivatives of a^2+(b+Y)^2 for the linear harmonic Y.
lin=(c*x+d*y+e*z)/s.sqrt(3)
grad2=(c*c+d*d+e*e)/3-lin**2
u=b+lin
v=a*a+u*u
F=s.expand(v*v+v*(2*grad2-4*u*lin)-4*u*u*grad2)
assert all(s.expand(integral(F*g)-r*q)==0 for g,r,q in zip(Y,R,N))
print("Gaunt product vs intrinsic derivatives: 25/25 curvature coordinates.")

@cache
def normal(ix):
    if any(k%2 for k in ix): return 0
    return s.prod(s.factorial2(k-1) for k in ix)

def expectation_matrix(f):
    # Gaussian raw moments on the constant and coordinate vectors.
    terms=s.Poly(f,*vars5).terms()
    def entry(i,j):
        return s.expand(sum(coef*normal(tuple(k+(i==h+1)+(j==h+1)
                              for h,k in enumerate(idx))) for idx,coef in terms))
    return s.Matrix(6,6,lambda i,j:entry(int(i),int(j)))

def paths(f):
    # Apply to each column in the normalized Hermite basis. Keep all
    # intermediate indices, including those outside the final compression.
    out=[]
    terms=s.Poly(f,*vars5).terms()
    for i in range(6):
        start=tuple(int(i==j+1) for j in range(5))
        col=defaultdict(lambda:S.Zero)
        for powers,k in terms:
            state={start:k}
            for j,p in enumerate(powers):
                for _ in range(p):
                    nxt=defaultdict(lambda:S.Zero)
                    for idx,value in state.items():
                        for delta in (1,-1):
                            m=idx[j]
                            if m+delta<0:continue
                            key=idx[:j]+(m+delta,)+idx[j+1:]
                            nxt[key]+=s.sqrt(m+(delta>0))*value
                    state=nxt
            for idx,value in state.items(): col[idx]+=value
        out.append(dict(col))
    return out

def compressed(cols):
    return s.Matrix([[s.expand(col.get(tuple(int(i==j+1) for j in range(5)),0))
                      for col in cols] for i in range(6)])

def gram(cols):
    return s.Matrix([[s.expand(sum(v*l.get(key,0) for key,v in r.items()))
                      for r in cols] for l in cols])

I=s.eye(6)
constant=compressed(paths(a*a))
assert constant==expectation_matrix(a*a)
coeff=[]
for i,r in enumerate(R):
    cols=paths(r)
    B=compressed(cols)
    C=gram(cols)
    assert B==expectation_matrix(r)
    assert C==expectation_matrix(r*r)
    weight=N[i]/(1+L[i])
    constant-=weight*C
    coeff.append(2*weight*B)
assert constant==constant.T and all(m==m.T for m in coeff)
print("Hermite paths vs Gaussian moments: 25 linear blocks, 25 squares and reward agree.")
print("First matrix at K = 0, diagonal:",list(constant.diagonal()))
assert constant.is_diagonal() and all(q<0 for q in constant.diagonal())
# Input K = k0 + k1*x + k2*y + k3*z. Fixed scalar shift is computed separately.
for data in [(1,0,0,0),(1,0,0,s.Rational(1,2)),(-1,0,0,0)]:
    shifted=constant.copy()
    for i,k in enumerate(data):
        shifted+=k*coeff[i]-N[i]*k*k*I/(1+L[i])
    assert (-shifted).is_positive_definite
    print("K coordinates",data,"give s_1 = 0.")
# The first test can vanish even for the round sphere. No finite sign inference.
t=s.Symbol("t")
q=2+5/s.sqrt(11)*(3*t*t-1)/2
K=s.expand(q*q+q*((1-t*t)*s.diff(q,t,2)-2*t*s.diff(q,t))
                      -(1-t*t)*s.diff(q,t)**2)
assert q.subs(t,0)>1
assert s.integrate(K,(t,-1,1))/2==-1
assert s.integrate(K*t,(t,-1,1))==0
print("Floor > 1 with mean curvature-function coefficient -1 and no first harmonics.")

# A compressed Rayleigh lower bound at n=64 for the round sphere.
# The three squared bounds refer to the three terms in the paper.
from fractions import Fraction as Fq
n=64
q=Fq(1,n**2)
def moment(j):
    return sum(q*(2*l+1)*(l*(l+1))**j/(1+l*(l+1))**2 for l in range(n+1))
S0,S1,S2=map(moment,range(3))
r0,r1,r2=Fq(63,1000),Fq(36,10000),Fq(2,10000)
assert 16*q+204*q**2+420*q**3+105*q**4 < r0*r0
assert 4*(1+6*q+3*q*q)*(3*S0*S0+4*S0*S1) < r1*r1
# sqrt(105) < 41/4. Isolate the mixed square root before squaring.
rest=r2*4/41-S0**2-2*S0*S1
assert rest>0 and rest**2>4*S0**3*S2
assert 3*10**18*n*Fq(1,2**(n**3)) < Fq(1,10**4)
lower=1+q-n*(r0+r1+r2)**2-Fq(1,10**4)
assert lower>Fq(7,10)
print("Round sphere s_64 lower bound, from a polynomial density, exceeds",lower)
print("All exact checks passed.")
