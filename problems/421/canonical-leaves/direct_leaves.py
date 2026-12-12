"""Direct canonical light-leaf checks in simply laced examples.

All masks are encoded with the FIRST letter in the least significant bit.
Calculations are in the generic split coordinates evaluated at simple roots 1.
See verification.md for the tensor and elementary braid conventions.
"""
from collections import defaultdict, deque, Counter
from functools import cache
from math import prod
import sympy as sy
from verify import favorite, group, bits, typeA, AFFINE, AFFINE_WORDS
stats = Counter()


def experiment(h):
    identity, mul, down, length, _ = group(h)
    @cache
    def detail(w, a):
        x, D, z = identity, 0, []
        for i,s in enumerate(w):
            if down(x,s):
                D |= 1<<i
            z.append((a>>i&1)*sum(x[s]))
            if a>>i&1:
                x = mul(x,s)
        return x,D,z

    @cache
    def data(w):
        N = 1<<len(w)
        F = defaultdict(list)
        V = sy.zeros(N,N)
        for a in range(N):
            x,D,z = detail(w,a)
            F[x].append(a)
            for b in range(N):
                if b & ~a == 0:
                    V[a,b] = prod(z[i] for i in bits(b))
        assert length(detail(w,N-1)[0]) == len(w)
        return F,V

    @cache
    def project(w):
        F,V = data(w)
        P = V * favorite(w,h) * V.inv()
        assert all(detail(w,a)[0]==detail(w,b)[0] for a,b in P.todok())
        assert P*sy.ones(P.cols,1)==sy.ones(P.cols,1)
        return sy.SparseMatrix(P)

    def end_in(w,s):
        q = deque([(w,[])])
        seen = {w}
        while q:
            u, path = q.popleft()
            if u[-1]==s:
                return path
            for i,(a,b) in enumerate(zip(u,u[1:])):
                if h[a][b]==0:
                    n=2
                elif h[a][b]==1 and i+2<len(u) and u[i+2]==a:
                    n=3
                else:
                    continue
                v = u[:i]+(b,a,b)[:n]+u[i+n:]
                if v not in seen:
                    q.append((v,path+[(v,i,n)]))
                    seen.add(v)
        raise AssertionError((w,s))

    @cache
    def change(u,v,i,n):
        # Bottom-normalized local rex map sandwiched between global tops.
        N = 1<<len(u)
        A = sy.zeros(N,N)
        old, new = u[i:i+n], v[i:i+n]
        G,_ = data(old)
        for j in range(N):
            a = j & ((1<<i)-1)
            b = (j>>i) & ((1<<n)-1)
            rest = j ^ (b<<i)
            candidates = G[detail(new,b)[0]]
            if len(candidates)==1:
                A[j,rest+(candidates[0]<<i)]=1
                continue
            assert n==3 and len(candidates)==2
            x = detail(u[:i],a)[0]
            r,t = sum(x[old[0]]),sum(x[old[1]])
            for f in candidates:
                assert not f&2
                A[j,rest+(f<<i)]=sy.Rational(-t if f&1 else r+t,r)
        return sy.SparseMatrix(project(v)*A*project(u))

    @cache
    def transport(u,v,i,n):
        A = change(u,v,i,n)
        B = change(v,u,i,n)
        assert B*A==project(u) and A*B==project(v)
        stats['two-way braid checks']+=1
        return A

    @cache
    def beta(w):
        assert w
        M = 1<<(len(w)-1)
        A = sy.zeros(2*M,4*M)
        for j in range(2*M):
            a = j%M
            k = j//M
            x = detail(w[:-1],a)[0]
            delta = sy.Rational(1,sum(x[w[-1]]))
            A[j,a+k*2*M] = delta
            A[j,a+M+(1-k)*2*M] = -delta
        return sy.SparseMatrix(project(w)*A)

    @cache
    def leaf(w,a):
        if not w:
            return (),sy.SparseMatrix([[1]])
        n = len(w)-1
        s,b = w[-1], a>>n
        u,T = leaf(w[:-1],a% (1<<n))
        x = detail(u,(1<<len(u))-1)[0]
        if down(x,s):
            for v,i,k in end_in(u,s):
                T = transport(u,v,i,k)*T
                u = v
            assert u[-1] == s
            T = beta(u)*sy.diag(T,T)
            if b:
                u = u[:-1]
                T = project(u)*T[:1<<len(u),:]
        elif b:
            u = u+(s,)
            T = project(u)*sy.diag(T,T)
        else:
            T = T.row_join(sy.zeros(T.rows,T.cols))
        assert detail(u,(1<<len(u))-1)[0]==detail(w,a)[0]
        return u,sy.SparseMatrix(T)

    def check(word):
        w = tuple(int(s)-1 for s in word)
        F,V = data(w)
        P = project(w)
        W = P*V
        for x,rows in F.items():
            stats['endpoint groups']+=1
            rows.sort(key=lambda a: detail(w,a)[1])
            D = [detail(w,a)[1] for a in rows]
            C = sy.Matrix.vstack(*(leaf(w,a)[1][-1,:] for a in rows))
            assert all(j in rows for i,j in C.todok())
            L = C*V[:,D]
            T = V.extract(rows,D).inv()*W.extract(rows,D)
            CP = C*W[:,D]
            for d in sorted(set(k.bit_count() for k in D)):
                I = [i for i,k in enumerate(D) if k.bit_count()==d]
                J = [i for i,k in enumerate(D) if k.bit_count()<d]
                assert L.extract(I,J).is_zero_matrix
                U = L.extract(I,I)
                assert U.is_lower and U.diagonal()==sy.ones(1,len(I)), (w,rows,D,U)
                raw = T.extract(I,I)
                actual = CP.extract(I,I)
                assert actual==U*raw
                assert actual.T.rref()[1]==raw.T.rref()[1]
                if actual!=raw:
                    stats['changed projections']+=1
                    if stats['changed projections']==1:
                        print('nontrivial change',word,'identity' if x==identity else 'other endpoint',[format(rows[i],'0%db'%len(w))[::-1] for i in I],
                              U.tolist(),raw.tolist(),actual.tolist(),flush=True)
                stats['graded blocks']+=1
                stats['leaves']+=len(I)
                stats['nonidentity triangles']+=int(U!=sy.eye(U.rows))
                stats['nonzero dependent rows']+=sum(any(actual[i,:]) for i in range(len(I)))-actual.rank()
                if x==identity and (word=='13231' or (word=='12312' and h==AFFINE)) and d==1:
                    print(word,'identity d=1, order',[format(a,'05b')[::-1] for a in rows if detail(w,a)[1].bit_count()==1])
                    print('leaves',U.tolist(),'projector',raw.tolist(),'restricted',actual.tolist(),flush=True)
        stats['words']+=1
    def all_words(x=identity,p=''):
        check(p)
        for s in range(len(h)):
            if not down(x,s):
                all_words(mul(x,s),p+str(s+1))
    return check, all_words


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    experiment(typeA(3))[1]()
    print('Type A3',dict(stats),flush=True)
    stats.clear()
    check,_ = experiment(AFFINE)
    for w in AFFINE_WORDS:
        check(w)
    print('Affine A2',dict(stats),flush=True)
