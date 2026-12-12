"""Certificate and pivot test on fixed words. Python 3.10+ and SymPy.
The support and case enumeration reuse original_check.py from the previous draft.
No Kazhdan-Lusztig values enter projectors or selection.
"""
import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import prod
import sympy as sy
from original_check import bits, tables, group, typeA


AFFINE = ((-2,1,1),(1,-2,1),(1,1,-2))
AFFINE_WORDS = ('12312','123121','123123','121321','123213','123212','121312')


def cycle_sum(a, b):
    # Compute tr(ab) directly on sparse entries.
    return sum(v*b[j,i] for (i,j),v in a.todok().items())


@cache
def favorite(word, h):
    """Evaluate the nested certificate at all root variables equal to one."""
    if not word:
        return sy.SparseMatrix([[1]])
    pre = favorite(word[:-1], h)
    E = sy.SparseMatrix(sy.diag(pre, pre))
    raw, _, _ = tables(word, h)
    out = defaultdict(dict)
    for a, image in raw.items():
        for b, entry in image.items():
            for t,v in entry.items():
                out[t][b,a] = v
    n = E.rows
    X = [sy.SparseMatrix(E * sy.SparseMatrix(n,n,entries) * E)
         for entries in out.values()]
    P = E
    if X:
        # Trace equations propose a solution. Check ALL the matrix equations
        # below, independently of the trace pairing.
        gram = sy.Matrix([[cycle_sum(a,b) for b in X] for a in X])
        rhs = sy.Matrix([a.trace() for a in X])
        coeff = gram.gauss_jordan_solve(rhs, freevar=True)[0]
        coeff = coeff.subs({t:0 for t in coeff.free_symbols})
        for a,c in zip(X,coeff):
            P = P-c*a
        P = sy.SparseMatrix(P)
    assert (E*P-P).is_zero_matrix and (P*E-P).is_zero_matrix
    assert (P*P-P).is_zero_matrix and P[:,0] == E[:,0]
    assert all((a*P).is_zero_matrix and (P*a).is_zero_matrix for a in X)
    return P


def test(word, h, verbose=False):
    w = tuple(int(s)-1 for s in word)
    e, mul, down, length, kl = group(h)
    F = defaultdict(list)
    for a in product((0,1),repeat=len(w)):
        v, D, z = e, 0, []
        for i,(s,b) in enumerate(zip(w,a)):
            if down(v,s):
                D |= 1<<i
            z.append(b*sum(v[s]))
            if b:
                v = mul(v,s)
        F[v].append((''.join(map(str,a)),D,z))
    assert length(v)==len(w)
    P = favorite(w,h)
    counts, kept = Counter(), []
    for x, masks in F.items():
        masks.sort(key=lambda r: r[1])
        assert len(set(m[1] for m in masks))==len(masks)
        V = sy.Matrix([[prod(z[i] for i in bits(a)) for a in range(1<<len(w))]
                       for f,D,z in masks])
        J = [D for f,D,z in masks]
        basis = V[:,J]
        assert basis.det() != 0
        acted = V*P
        expansion = basis.inv()*acted
        T = expansion[:,J]
        assert (T*expansion-expansion).is_zero_matrix
        for i, (_,D,_) in enumerate(masks):
            assert all(expansion[i,j]==0 for j in range(P.cols) if j.bit_count()<D.bit_count())
        for d in sorted({j.bit_count() for j in J}):
            idx = [i for i,t in enumerate(J) if t.bit_count()==d]
            U = T.extract(idx,idx)
            assert U*U==U
            piv = U.T.rref()[1]
            raw_cols = [j for j in range(P.cols) if j.bit_count()==d]
            R = expansion.extract(idx,raw_cols)
            assert piv == R.T.rref()[1]
            if verbose and len(idx)>1 and x==e:
                print('identity, degree',d,'order',[masks[i][0] for i in idx],
                      'matrix',U.tolist(),'leading rows',piv)
            for p in piv:
                counts[x,len(w)-length(x)-2*d]+=1
                if x==e:
                    kept.append((masks[idx[p]][0],d))
    # Only now invoke the separate recurrence.
    assert dict(counts)==kl(v),(word,counts,kl(v))
    assert sum(counts.values())==P.trace()
    print(f'{word or "empty":8} endpoints={len(F):3} masks={2**len(w):3} kept={sum(counts.values()):3} identity={kept}',flush=True)
    return len(F),2**len(w),sum(counts.values())


def tests():
    if '--s4' in sys.argv:
        h = typeA(3)
        e,mul,down,_,_ = group(h)
        def gen(x,p):
            yield p,h
            for s in range(3):
                if not down(x,s):
                    yield from gen(mul(x,s),p+str(s+1))
        yield from gen(e,'')
    else:
        for w in ('','1','12','121','132','1232','2132','12321','21323','13231','121321'):
            yield w,typeA(max(map(int,w),default=0))
        yield '12121',((-2,2),(2,-2))
        for w in AFFINE_WORDS:
            yield w,AFFINE
        for w in ('12321','121321'):
            yield w,((-2,2,2),(2,-2,2),(2,2,-2))
        yield '121321',((-2,2,1),(2,-2,1),(1,1,-2))
        yield '234123',typeA(4)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    tallies = [test(w,h,'-v' in sys.argv) for w,h in tests()]
    print('Passed', len(tallies), 'words. Endpoints, masks, survivors:', *map(sum,zip(*tallies)))
