"""Deterministic finite checks for the five manuscripts. Run with Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError("Run this test suite without -O")

def graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield {(a, b) for i, e in enumerate(pairs) if mask >> i & 1
               for a, b in [e, e[::-1]]}

def distinguish(x, y, edges):
    return x != y and (x, y) not in edges

def delay():
    # Every possible first difference of two independent length-two
    # messages, with all common preceding G words and arbitrary H suffixes.
    words = list(product(range(2), repeat=2))
    triples = list(product(words, repeat=3))
    total = 0
    for G,H,K in product(graphs(2), repeat=3):
        def lex(a,b,c,d):
            return any(distinguish(u,v,G) or
                       (u == v and distinguish(s,t,H))
                       for u,v,s,t in zip(a,b,c,d))
        for (a,c,e),(b,d,f) in combinations(triples,2):
            side = any(distinguish(u,v,K) for u,v in zip(e,f))
            if not (side or any(distinguish(u,v,G) for u,v in zip(a,b)) or
                    any(distinguish(u,v,H) for u,v in zip(c,d))):
                continue
            for l in words:
                for x,y in product(words, repeat=2):
                    assert side or lex(l,l,c,d) or lex(a,b,x,y)
                    total += 1
    # Independent end-to-end check on C5 and its complement.
    code = []
    for w in product(range(5), repeat=4):
        code.append(list(zip((0,)+w, w+(0,))))
    for a,b in combinations(code,2):
        assert any((x-y)%5 in (2,3) or x == y and (u-v)%5 in (1,4)
                   for (x,u),(y,v) in zip(a,b))
    print(f"Delay: {total:,} two-block comparisons and {len(code)} C5 messages passed.")

def mat(n, func):
    return [[func(i,j) for j in range(n)] for i in range(n)]

def mult(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]

def det(A):
    # Fraction-free elimination for integer inputs, including singular minors.
    if not A:
        return 1
    a=[row[:] for row in A]
    n=len(a)
    old,sign=1,1
    for k in range(n-1):
        if a[k][k]==0:
            i=next((i for i in range(k+1,n) if a[i][k]),None)
            if i is None:
                return 0
            a[i],a[k]=a[k],a[i]
            sign=-sign
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                val=pivot*a[i][j]-a[i][k]*a[k][j]
                assert val%old==0
                a[i][j]=val//old
        old=pivot
    return sign*a[-1][-1]

def perturbation():
    count, minors=0,0
    for n in range(3,13):
        for b,l,r,u in [(2,1,1,1),(2,7,1,1),(2,0,1,1),
                        (3,2,1,0),(3,0,0,2),(5,3,7,2)]:
            count+=1
            t,s=l*b**n,u*b**(n-1)
            m=t+s+r
            D=m*(m-r)-r*s
            def base(i,j):
                z=-r if i<j else t if j<i==n-1 else m-r
                assert z*b**j % b**(i+1)==0
                return z*b**j//b**(i+1)
            B=mat(n,base)
            p=det(B)
            assert p*b**n==m**(n-2)*D and p>0 and p*b%m==0
            q=p*b//m
            assert q==m**(n-3)*(l*b*m+u*(t+s))
            if (b,r,u)==(2,1,1):
                # Construct the published perturbation separately by solving
                # the geometric series of C exactly.
                C=mat(n,lambda i,j:Q(i==j+1,2))
                Ct=[row[:] for row in C]
                Ct[-1]=[0]*n
                J=mat(n,lambda i,j:int(i==j))
                for _ in range(n-1):
                    CJ=mult(C,J)
                    J=mat(n,lambda i,j:CJ[i][j]+int(i==j))
                diff=mult(Ct,J)
                def original(i,j):
                    if i<j: return -2**(j-i-1)
                    if i==j: return (m-1)//2
                    return l*2**(n-1-i+j)
                assert mat(n,lambda i,j:original(i,j)+2**(n-2)*diff[i][j])==B
                assert p==l*m**(n-1)+m**(n-2)*((m-1)//2)
            W=mat(n,lambda i,j:-int(i==j+1) if 0<i<n-1 else 0)
            W[0][-2:]=[Q(r*s,D),Q(r*m,D)]
            W[-1][-2:]=[Q(-m*t,D),Q(r*s,D)]
            def shifted(i,j):
                x=Q(q*b**j,b**i)*W[i][j]
                assert x.denominator==1
                return int(x)
            M=mat(n,shifted)
            A=mat(n,lambda i,j:M[i][j]+q*(i==j))
            assert mult(A,B)==mat(n,lambda i,j:p*(i==j))
            assert [a[0] for a in A]==[q,-q//b]+[0]*(n-2)
            for mask in range(1,1<<n):
                S=[i for i in range(n) if mask>>i & 1]
                h=det([[M[i][j] for j in S] for i in S])
                coef=0
                if mask in (1<<(n-1),(1<<(n-1))-1):
                    coef=Q(r*s,D)
                if mask==(1<<n)-1:
                    coef=Q(r*r*s*s+r*m*m*t,D**2)
                assert h==coef*q**len(S) and h>=0
                minors+=1
    print(f"Lattices: {count} matrices, {minors:,} nonempty principal minors passed.")

def graph_limits():
    count=0
    for n in range(2,5):
        for B in graphs(n):
            if not B: continue
            edge=next(iter(B))
            for r in range(2,8):
                z=(r,-1)
                edges={((0,v),(0,w)) for v,w in B}
                edges.update(((i,v),(i+1,w)) for v,w in B for i in range(r-1))
                edges.update(((r-1,v),z) for v in range(n))
                for j in range(r+1):
                    def fold(t):
                        i,v=t
                        return v if i<j else edge[i%2]
                    for x,y in edges:
                        if j not in (x[0],y[0]):
                            assert (fold(x),fold(y)) in B
                    count+=1
    for n in range(2,10):
        counts=Counter()
        for mask in range(1<<n):
            part={(i,j) for i,j in combinations(range(n),2)
                  if (mask>>i)&1 and not (mask>>j)&1}
            assert not ({a for a,b in part}&{b for a,b in part})
            counts.update(part)
        assert len(counts)==comb(n,2) and set(counts.values())=={1<<(n-2)}
    print(f"Graph limits: {count:,} layer-deletion maps passed. Shift covers through N=9 passed.")

def mycielski():
    p=1009
    assert all(p%d for d in range(2,isqrt(p)+1))
    # Exact bounds, without constructing 2^3027 vertices.
    k=(3*p-1)//2
    assert comb(3*p,k)>2**188*sum(comb(3*p,j) for j in range(p))
    assert Q(32,27)**5>2 and 3*p+1<2**12
    assert Q(5,4)**3<2 and Q(501,500)**500>2
    assert Q(4,5)*Q(1,4)==Q(1,5)
    # Full weighted adjacency in units of 1/9, independent of the block derivation.
    E=mat(11,lambda i,j:0)
    for i,j in combinations(range(11),2):
        if j<5: w=8
        elif i<5 and 5<=j<10 and i!=j-5: w=3
        elif 5<=i<10 and j==10: w=3
        else: w=0
        E[i][j]=E[j][i]=w
    shift=mat(11,lambda i,j:E[i][j]+9*(i==j))
    # All principal minors of E+9I >= 0 and determinant zero.
    for m in range(1,1<<11):
        S=[i for i in range(11) if m>>i&1]
        assert det([[shift[i][j] for j in S] for i in S])>=0
    assert det(shift)==0
    assert det(mat(11,lambda i,j:3609*(i==j)-100*E[i][j]))<0
    x=Q(401,100)
    assert (x-Q(32,9))*(x*x-Q(5,9))-16*x/9==Q(-5981519,81000000)
    for p in [3,5,7,11]:
        blocks=['000','011','101','110']
        assert all(sum(i!=j for i,j in zip(a*p,b*p))==2*p
                   for a,b in combinations(blocks,2))
        k=(3*p-1)//2
        assert [j for j in range(k) if (k-j)%p==0]==[k-p]
    print("Mycielski: exact binomial, rational bounds and all 2,047 shifted minors passed.")

def tensor():
    assert 3**6>2**7  # 3/2^(2/3) > sqrt(2)
    for n,m in product(range(1,21),repeat=2):
        bound=sum(comb(m,j)*2**(n*min(j,m-j)) for j in range(m+1))
        assert bound**2 <= 2**(2*m+n*m)
    pairs=[(i,j) for i in range(3,13) for j in range(3,13) if (i-j)%2==0]
    for (i,j),(k,l) in product(pairs,repeat=2):
        assert (i+k-j-l)%2==0 and (i*k-j*l)%2==0
    assert (4,6) in pairs and (5,5) in pairs and (5,6) not in pairs
    print("Universality: 400 slice-rank estimates and parity obstruction passed.")

if __name__=='__main__':
    for test in (delay,perturbation,graph_limits,mycielski,tensor):
        test()
